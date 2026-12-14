import Target

open scoped Function

abbrev Parts := Multiset ℕ
abbrev Mark := Parts × ℕ
abbrev Occ := Parts × ℕ × ℕ

def PosParts (n : ℕ) (p : Parts) := p.sum = n ∧ ∀ a ∈ p, 0 < a
def topPart (p : Parts) := p.toFinset.sup id
def ht (p : Parts) (r : ℕ) := (p.filter (fun s => r ≤ s)).card
def trp (p : Parts) :=
  (Finset.range (topPart p)).val.map (fun i => ht p (i + 1))
def above (p : Parts) (s : ℕ) := (p.filter (fun r => s < r)).card

variable {p q : Parts} {a b n k r s : ℕ}

theorem ht_pos (ha : 0 < a) : 0 < ht p a ↔ a ≤ topPart p := by
  unfold ht topPart
  rw [Finset.le_sup_iff ha, Multiset.card_pos]
  simp

theorem ht_anti (p : Parts) : Antitone (ht p) := by
  intro a b h
  induction p using Multiset.induction_on with
  | empty => simp [ht]
  | cons x p ih =>
    unfold ht at *
    by_cases hb : b ≤ x
    · simp [hb, h.trans hb, ih]
    · by_cases ha : a ≤ x <;> simp [hb, ha] <;> omega

theorem ht_split (p : Parts) (r : ℕ) :
    ht p r = ht p (r + 1) + p.count r := by
  induction p using Multiset.induction_on with
  | empty => simp [ht]
  | cons x p ih =>
    unfold ht at *
    rcases lt_trichotomy r x with h | h | h
    · simp [h.le, h, h.ne, ih, Nat.add_right_comm]
    · subst x
      simp [ih, add_assoc]
    · simp [h.not_ge, h.not_gt, h.ne', ih]

theorem area (p : Parts) (m : ℕ) (hm : ∀ x ∈ p, x ≤ m) :
    ∑ i ∈ Finset.range m, ht p (i+1) = p.sum := by
  induction p using Multiset.induction_on with
  | empty => simp [ht]
  | cons x p ih =>
    have hx := hm x (by simp)
    have h : ∀ i, ht (x ::ₘ p) (i+1) = (if i < x then 1 else 0) + ht p (i+1) := by
      intro i
      by_cases hi : i < x <;> simp [ht, hi, add_comm]
    simp only [h, Finset.sum_add_distrib, ih (fun y hy => hm y (by simp [hy])), Multiset.sum_cons]
    rw [← Finset.sum_filter, show (Finset.range m).filter (fun i => i < x) =
      Finset.range x by ext i; simp; omega]
    simp

theorem mem_top (h : a ∈ p) : a ≤ topPart p :=
  Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr h)

theorem tr_part (h : PosParts n p) : PosParts n (trp p) := by
  constructor
  · simpa [trp, Finset.sum] using (area p (topPart p) fun _ hx => mem_top hx).trans h.1
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact (ht_pos (Nat.succ_pos i)).mpr (Finset.mem_range.mp hi)

theorem tr_iff (hr : 0 < r) (hs : 0 < s) :
    r ≤ ht (trp p) s ↔ s ≤ ht p r := by
  let I := (Finset.range (topPart p)).filter fun i => s ≤ ht p (i+1)
  have e : ht (trp p) s = I.card := by
    unfold ht trp
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  rw [e]
  constructor
  · intro h
    by_contra! hn
    have sub : I ⊆ Finset.range (r-1) := by
      intro i hi
      have b := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_range]
      by_contra! l
      exact hn.not_ge (b.trans (ht_anti p (by omega)))
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    omega
  · intro h
    have l := (ht_pos hr).mp (hs.trans_le h)
    have sub : Finset.range r ⊆ I := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        h.trans (ht_anti p hi)⟩
    simpa using Finset.card_le_card sub

theorem tr_twice (h : PosParts n p) : trp (trp p) = p := by
  have e (a : ℕ) (ha : 0 < a) : ht (trp (trp p)) a = ht p a := by
    have eq (b : ℕ) (hb : 0 < b) : b ≤ ht (trp (trp p)) a ↔ b ≤ ht p a :=
      (tr_iff hb ha).trans (tr_iff ha hb)
    exact le_antisymm (by by_contra! z; exact z.not_ge ((eq _ (by omega)).mp le_rfl))
      (by by_contra! z; exact z.not_ge ((eq _ (by omega)).mpr le_rfl))
  ext a
  by_cases ha : 0 < a
  · have e1 := ht_split (trp (trp p)) a
    rw [e a ha, e (a+1) (by omega)] at e1
    exact Nat.add_left_cancel (e1.symm.trans (ht_split p a))
  · rw [Multiset.count_eq_zero_of_notMem (fun hx => ha ((tr_part (tr_part h)).2 a hx)),
        Multiset.count_eq_zero_of_notMem (fun hx => ha (h.2 a hx))]

def RowOK (n : ℕ) (x : Mark) :=
  PosParts n x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ topPart x.1
def OccOK (n : ℕ) (y : Occ) :=
  PosParts n y.1 ∧ 1 ≤ y.2.2 ∧ y.2.2 ≤ y.1.count y.2.1
def fwd (x : Mark) : Occ :=
  (trp x.1, ht x.1 x.2, x.2 - above (trp x.1) (ht x.1 x.2))
def back (y : Occ) : Mark :=
  (trp y.1, above y.1 y.2.1 + y.2.2)

theorem above_ht (p : Parts) (s : ℕ) : above p s = ht p (s+1) := by
  simp [above, ht]

theorem row_ok {x : Mark} (h : RowOK n x) : OccOK n (fwd x) ∧ back (fwd x) = x := by
  obtain ⟨p,r⟩ := x
  change PosParts n p ∧ 1 ≤ r ∧ r ≤ topPart p at h
  have hs := (ht_pos h.2.1).mpr h.2.2
  have lo : above (trp p) (ht p r) < r := by
    rw [above_ht, ← not_le, tr_iff h.2.1 (by omega)]
    omega
  have hi : r ≤ ht (trp p) (ht p r) := (tr_iff h.2.1 hs).mpr le_rfl
  rw [ht_split, ← above_ht] at hi
  exact ⟨⟨tr_part h.1, show 1 ≤ r - above (trp p) (ht p r) by omega,
    show r - above (trp p) (ht p r) ≤ (trp p).count (ht p r) by omega⟩,
    Prod.ext (tr_twice h.1) (Nat.add_sub_of_le lo.le)⟩

theorem occ_ok {y : Occ} (h : OccOK n y) : RowOK n (back y) ∧ fwd (back y) = y := by
  obtain ⟨p,s,t⟩ := y
  change PosParts n p ∧ 1 ≤ t ∧ t ≤ p.count s at h
  have hs := h.1.2 s (Multiset.count_pos.mp (h.2.1.trans h.2.2))
  have hr : 0 < above p s + t := by omega
  have eq : ht (trp p) (above p s + t) = s := by
    have e := ht_split p s
    rw [← above_ht] at e
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, ← not_le, tr_iff (Nat.succ_pos s) hr, ← above_ht]
      omega
    · rw [tr_iff hs hr]
      omega
  constructor
  · exact ⟨tr_part h.1, hr, (ht_pos hr).mp (eq.symm ▸ hs : 0 < ht (trp p) (above p s + t))⟩
  · simp only [fwd, back, eq, tr_twice h.1, Nat.add_sub_cancel_left]

def swapBox (p : Parts) (a b : ℕ) :=
  p - Multiset.replicate a b + Multiset.replicate b a

theorem swap_ok (h : PosParts n p) (ha : 0 < a) (_hb : 0 < b)
    (hl : a ≤ p.count b) :
    PosParts n (swapBox p a b) ∧ b ≤ (swapBox p a b).count a ∧
    swapBox (swapBox p a b) b a = p := by
  have l : Multiset.replicate a b ≤ p := by
    apply Multiset.le_iff_count.mpr
    intro c
    rw [Multiset.count_replicate]
    split
    · subst c
      exact hl
    · omega
  have e := Multiset.sub_add_cancel l
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have he := congrArg Multiset.sum e
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, h.1] at he
    rw [swapBox, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm b a, he]
  · intro x hx
    rcases Multiset.mem_add.mp hx with z | z
    · apply h.2
      rw [← e]
      exact Multiset.mem_add.mpr (.inl z)
    · have := (Multiset.mem_replicate.mp z).2
      omega
  · simp [swapBox]
  · unfold swapBox
    rw [Multiset.add_sub_cancel_right, e]

def sendBox (k : ℕ) (x : Mark) : Occ := (swapBox x.1 k x.2, k, x.2)
def getBox (k : ℕ) (y : Occ) : Mark := (swapBox y.1 y.2.2 k, y.2.2)

theorem send_ok {x : Mark} (hk : 0 < k) (h : RowOK n x) (l : k ≤ x.1.count x.2) :
    OccOK n (sendBox k x) ∧ getBox k (sendBox k x) = x := by
  obtain ⟨u,v,w⟩ := swap_ok h.1 hk h.2.1 l
  exact ⟨⟨u,h.2.1,v⟩, Prod.ext w rfl⟩

theorem get_ok {y : Occ} (hk : 0 < k) (h : OccOK n y) (l : y.2.1 = k) :
    RowOK n (getBox k y) ∧ k ≤ (getBox k y).1.count (getBox k y).2 ∧
    sendBox k (getBox k y) = y := by
  obtain ⟨p,s,t⟩ := y
  change s = k at l
  subst s
  obtain ⟨u,v,w⟩ := swap_ok h.1 h.2.1 hk h.2.2
  exact ⟨⟨u,h.2.1,mem_top (Multiset.count_pos.mp (hk.trans_le v))⟩,
    v, Prod.ext w rfl⟩

-- A walk that never stops has distinct states, since each move is reversible
-- and the initial state cannot be the result of a move.
theorem walk_limit {X C : Type} [Fintype C] (D P Q : X → Prop)
    (f g : X → X) (code : X → C)
    (hinj : ∀ x y, D x → D y → code x = code y → x = y)
    (move : ∀ x, D x → ¬ Q x → D (f x) ∧ ¬ P (f x) ∧ g (f x) = x)
    (stop : ∀ x, D x → Q x → f x = x)
    (start : ∀ x, D x → P x → g x = x)
    {N : ℕ} (bound : Fintype.card C ≤ N) (x : X) (hx : D x) (hp : P x) :
    D (f^[N] x) ∧ Q (f^[N] x) ∧ g^[N] (f^[N] x) = x := by
  have valid (i : ℕ) : D (f^[i] x) := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : Q (f^[i] x)
      · rwa [stop _ ih h]
      · exact (move _ ih h).1
  have fixed (i : ℕ) (hi : i ≤ N) (h : Q (f^[i] x)) : f^[N] x = f^[i] x := by
    conv => lhs; rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply]
    exact Function.iterate_fixed (stop _ (valid i) h) _
  have hit : Q (f^[N] x) := by
    by_contra miss
    have step (i : ℕ) (hi : i < N) : ¬ P (f^[i+1] x) ∧ g (f^[i+1] x) = f^[i] x := by
      rw [Function.iterate_succ_apply']
      exact (move _ (valid i) (fun h => miss ((fixed i hi.le h).symm ▸ h))).2
    have uniq (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (e : f^[i] x = f^[j] x) : i = j := by
      induction i generalizing j with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact False.elim ((step j hj).1 (e ▸ (show P (f^[0] x) from hp)))
      | succ i ih =>
        cases j with
        | zero => exact False.elim ((step i hi).1 (e.symm ▸ (show P (f^[0] x) from hp)))
        | succ j =>
          apply congrArg Nat.succ
          apply ih j (by omega) (by omega)
          rw [← (step i hi).2, ← (step j hj).2, e]
    obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (N+1) => code (f^[i.val] x)) (by rw [Fintype.card_fin]; omega)
    exact hij (Fin.ext (uniq _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (hinj _ _ (valid _) (valid _) e)))
  refine ⟨valid N, hit, ?_⟩
  have undo (i : ℕ) : g^[i] (f^[i] x) = x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply' f]
      by_cases h : Q (f^[i] x)
      · rw [stop _ (valid i) h, Function.iterate_succ_apply' g, ih, start _ hx hp]
      · rw [Function.iterate_succ_apply g, (move _ (valid i) h).2.2, ih]
  exact undo N

def markCode (n : ℕ) (x : Mark) : Fin (n+1) → Fin (n+1) :=
  fun i => ⟨min (if i.val = 0 then x.2 else x.1.count i.val) n,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem code_inj (x y : Mark) (hx : RowOK n x) (hy : RowOK n y)
    (e : markCode n x = markCode n y) : x = y := by
  have bd (z : Mark) (h : RowOK n z) : z.2 ≤ n ∧ ∀ i, z.1.count i ≤ n := by
    have l : topPart z.1 ≤ n := by
      apply Finset.sup_le
      intro i hi
      exact (Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp hi)).trans_eq h.1.1
    have c : z.1.card ≤ z.1.sum := by
      have pos := h.1.2
      generalize z.1 = p at pos ⊢
      induction p using Multiset.induction_on with
      | empty => simp
      | cons a p ih =>
        have := pos a (by simp)
        have := ih (fun b hb => pos b (by simp [hb]))
        simp only [Multiset.card_cons, Multiset.sum_cons]
        omega
    exact ⟨h.2.2.trans l, fun i => (Multiset.count_le_card i _).trans (c.trans_eq h.1.1)⟩
  have eq (i : Fin (n+1)) := congrArg Fin.val (congrFun e i)
  apply Prod.ext
  · ext i
    by_cases hi : 0 < i ∧ i ≤ n
    · simpa [markCode, hi.1.ne', min_eq_left ((bd x hx).2 i),
        min_eq_left ((bd y hy).2 i)] using eq ⟨i, Nat.lt_succ_of_le hi.2⟩
    · have z (p : Parts) (h : PosParts n p) : p.count i = 0 := by
        apply Multiset.count_eq_zero_of_notMem
        intro m
        exact hi ⟨h.2 i m, (Multiset.le_sum_of_mem m).trans_eq h.1⟩
      rw [z _ hx.1, z _ hy.1]
  · simpa [markCode, min_eq_left (bd x hx).1, min_eq_left (bd y hy).1] using eq 0

def leftFree (k : ℕ) (x : Mark) := x.1.count x.2 < k
def rightFree (k : ℕ) (x : Mark) := (fwd x).2.1 ≠ k
def go (k : ℕ) (x : Mark) := if (fwd x).2.1 = k then getBox k (fwd x) else x
def rev (k : ℕ) (x : Mark) := if k ≤ x.1.count x.2 then back (sendBox k x) else x
def stepOcc (k : ℕ) (y : Occ) :=
  if k ≤ (back y).1.count (back y).2 then sendBox k (back y) else y

theorem go_move (hk : 0 < k) (x : Mark) (h : RowOK n x) (q : ¬ rightFree k x) :
    RowOK n (go k x) ∧ ¬ leftFree k (go k x) ∧ rev k (go k x) = x := by
  have eq := not_not.mp q
  obtain ⟨u,v,w⟩ := get_ok hk (row_ok h).1 eq
  rw [go, ite_eq_left eq]
  exact ⟨u, not_lt.mpr v, by rw [rev, ite_eq_left v, w, (row_ok h).2]⟩

theorem rev_move (hk : 0 < k) (x : Mark) (h : RowOK n x) (q : ¬ leftFree k x) :
    RowOK n (rev k x) ∧ ¬ rightFree k (rev k x) ∧ go k (rev k x) = x := by
  have l := le_of_not_gt q
  obtain ⟨u,v⟩ := send_ok hk h l
  obtain ⟨w,z⟩ := occ_ok u
  rw [rev, ite_eq_left l]
  exact ⟨w, fun bad => bad (by rw [z]; rfl), by rw [go, z, ite_eq_left (show (sendBox k x).2.1 = k from rfl), v]⟩

theorem back_steps (k m : ℕ) (y : Occ) :
    back ((stepOcc k)^[m] y) = (rev k)^[m] (back y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    unfold stepOcc rev
    split <;> rfl

abbrev LeftSet (n k : ℕ) := {x : Mark // PosParts n x.1 ∧
    1 ≤ x.2 ∧ x.2 ≤ topPart x.1 ∧ x.1.count x.2 < k}
abbrev RightSet (n k : ℕ) := {y : Occ // PosParts n y.1 ∧
    1 ≤ y.2.2 ∧ y.2.2 ≤ y.1.count y.2.1 ∧ y.2.1 ≠ k}

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hk
  let N := (n+1)^(n+1)
  have bd : Fintype.card (Fin (n+1) → Fin (n+1)) ≤ N := by
    simp [N]
  have fg (x : Mark) (_ : RowOK n x) (h : rightFree k x) : go k x = x := by
    exact ite_eq_right h
  have bg (x : Mark) (_ : RowOK n x) (h : leftFree k x) : rev k x = x := by
    exact ite_eq_right (not_le.mpr h)
  have forward := walk_limit (RowOK n) (leftFree k) (rightFree k) (go k) (rev k)
    (markCode n) code_inj (go_move hk) fg bg bd
  have reverse := walk_limit (RowOK n) (rightFree k) (leftFree k) (rev k) (go k)
    (markCode n) code_inj (rev_move hk) bg fg bd
  have A (x : LeftSet n k) : RowOK n x.val ∧ leftFree k x.val :=
    ⟨⟨x.property.1, x.property.2.1, x.property.2.2.1⟩, x.property.2.2.2⟩
  have B (y : RightSet n k) : OccOK n y.val :=
    ⟨y.property.1, y.property.2.1, y.property.2.2.1⟩
  have R (y : RightSet n k) := reverse (back y.val) (occ_ok (B y)).1
    (by unfold rightFree; rw [(occ_ok (B y)).2]; exact y.property.2.2.2)
  let F : LeftSet n k → RightSet n k := fun x =>
    ⟨fwd ((go k)^[N] x.val), by
      obtain ⟨h,u,_⟩ := forward _ (A x).1 (A x).2
      have v := (row_ok h).1
      exact ⟨v.1,v.2.1,v.2.2,u⟩⟩
  let G : RightSet n k → LeftSet n k := fun y =>
    ⟨(rev k)^[N] (back y.val), by
      obtain ⟨h,u,_⟩ := R y
      exact ⟨h.1,h.2.1,h.2.2,u⟩⟩
  have la : Function.LeftInverse G F := by
    intro x
    apply Subtype.ext
    change (rev k)^[N] (back (fwd ((go k)^[N] x.val))) = x.val
    obtain ⟨h,_,u⟩ := forward _ (A x).1 (A x).2
    rw [(row_ok h).2, u]
  have lb : Function.RightInverse G F := by
    intro y
    apply Subtype.ext
    change fwd ((go k)^[N] ((rev k)^[N] (back y.val))) = y.val
    rw [(R y).2.2, (occ_ok (B y)).2]
  refine ⟨(⟨F,G,la,lb⟩ : LeftSet n k ≃ RightSet n k), fun _ => rfl, ?_⟩
  intro y
  exact (back_steps k N y.val).symm
