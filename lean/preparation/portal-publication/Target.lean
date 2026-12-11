import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ), 0 < k →
    let Candidate := Multiset ℕ × ℕ
    let Occurrence := Multiset ℕ × ℕ × ℕ
    let isPartition := fun (parts : Multiset ℕ) =>
      parts.sum = n ∧ (∀ r ∈ parts, 0 < r)
    let largest := fun (parts : Multiset ℕ) => parts.toFinset.sup id
    let A := {x : Candidate // isPartition x.1 ∧
      1 ≤ x.2 ∧ x.2 ≤ largest x.1 ∧ x.1.count x.2 < k}
    let B := {y : Occurrence // isPartition y.1 ∧
      1 ≤ y.2.2 ∧ y.2.2 ≤ y.1.count y.2.1 ∧ y.2.1 ≠ k}
    let height := fun (parts : Multiset ℕ) (r : ℕ) =>
      (parts.filter (fun s => r ≤ s)).card
    let conjugate := fun (parts : Multiset ℕ) =>
      (Finset.range (largest parts)).val.map (fun i => height parts (i + 1))
    let greaterCount := fun (parts : Multiset ℕ) (s : ℕ) =>
      (parts.filter (fun r => s < r)).card
    let rowToOccurrence := fun (x : Candidate) =>
      let parts := conjugate x.1
      let size := height x.1 x.2
      (parts, size, x.2 - greaterCount parts size)
    let occurrenceToRow := fun (y : Occurrence) =>
      (conjugate y.1, greaterCount y.1 y.2.1 + y.2.2)
    let replaceWithThreshold := fun (x : Candidate) =>
      (x.1 - Multiset.replicate k x.2 + Multiset.replicate x.2 k, k, x.2)
    let restoreFromThreshold := fun (y : Occurrence) =>
      (y.1 - Multiset.replicate y.2.2 k + Multiset.replicate k y.2.2, y.2.2)
    let stepA := fun (x : Candidate) =>
      let y := rowToOccurrence x
      if y.2.1 = k then restoreFromThreshold y else x
    let stepB := fun (y : Occurrence) =>
      let x := occurrenceToRow y
      if k ≤ x.1.count x.2 then replaceWithThreshold x else y
    let bound := (n + 1) ^ (n + 1)
    ∃ e : A ≃ B,
      (∀ x : A, (e x).val =
        rowToOccurrence (Function.iterate stepA bound x.val)) ∧
      (∀ y : B, (e.symm y).val =
        occurrenceToRow (Function.iterate stepB bound y.val))
