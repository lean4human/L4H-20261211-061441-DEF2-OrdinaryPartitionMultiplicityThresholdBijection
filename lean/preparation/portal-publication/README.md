# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A bijective proof for the partition multiplicity threshold identity

## Original statement

    Give a bijective proof of the ordinary-partition identity of Bhoria, Eyyunni and Santra. For every $n\ge 0$ and $k\ge 1$, construct a bijection between
    $$
    A_{n,k}=\{(\lambda,r):\lambda\text{ partitions }n,\ 1\le r\le L(\lambda),\ m_r(\lambda)<k\}
    $$
    and
    $$
    B_{n,k}=\{(\mu,s,t):\mu\text{ partitions }n,\ s\ne k,\ 1\le t\le m_s(\mu)\}.
    $$
    The first set includes sizes of multiplicity zero. In the second set, $t$ marks one particular occurrence of the part size $s$. Thus the right-hand side counts all occurrences, rather than just distinct sizes.
    
    The Lean target specifies one construction. First allow all marks on each side, by dropping $m_r(\lambda)<k$ and $s\ne k$. The full-set map $F$ transposes the Ferrers diagram and marks row $r$ of the conjugate of $\lambda$. If that row has size $s$, its index among rows of size $s$ is $r$ minus the number of rows of size greater than $s$. The inverse recovers the row index by adding the number of longer rows and then transposes back.
    
    On the excluded pairs, where $m_r(\lambda)\ge k$, the map $G$ removes $k$ copies of $r$ and inserts $r$ copies of $k$. It marks the resulting occurrence of size $k$ with index $r$. The inverse uses the marked index to reverse the exchange. Starting in $A_{n,k}$, apply $F$ and return the result if its marked size is different from $k$. Otherwise apply $G^{-1}$ and repeat. Starting in $B_{n,k}$, reverse the procedure, alternating $F^{-1}$ with $G$ whenever $F^{-1}$ yields an excluded pair. Prove that these operations give mutually inverse maps. The formalization uses $(n+1)^{n+1}$ iterations of each step, with the state unchanged after reaching an allowed output.

## Source or original work

    Bhoria, Eyyunni and Santra, On the number of missing integers in partitions, concluding remarks on page sixteen. See also Remark One on page eleven.

## Definitions and assumptions

    Let $n$ be a nonnegative integer and $k$ a positive integer. A partition is an unrestricted ordinary partition of $n$ into positive parts. Write $m_r(\lambda)$ for the multiplicity of size $r$ and $L(\lambda)$ for the largest part, with $L(\varnothing)=0$.

## Source attribution

Authors: Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra

Location: Section Four, concluding remarks, page sixteen, in the sentence requesting a bijective proof of the equation in Theorem Two dot Nine.

The three authors proved the underlying enumeration identity by generating functions and requested a combinatorial proof in Remark One. In the conclusion they specifically requested a bijective proof. The formal target specifies a pair of constructed maps using Ferrers conjugation and exchanges of equal-weight blocks.

Previous manuscript commit: `ff63f3744940e8f3091c0ef0f0510c7c6679e131`

## 中文题面

对 Bhoria、Eyyunni 和 Santra 的普通分拆恒等式给出双射证明。对每个 $n\ge 0$ 和 $k\ge 1$，构造下列两集合之间的双射：
$$
A_{n,k}=\{(\lambda,r):\lambda\text{ 是 }n\text{ 的分拆},\ 1\le r\le L(\lambda),\ m_r(\lambda)<k\},
$$
$$
B_{n,k}=\{(\mu,s,t):\mu\text{ 是 }n\text{ 的分拆},\ s\ne k,\ 1\le t\le m_s(\mu)\}.
$$
左边计入重数为零的大小。右边用 $t$ 标记大小为 $s$ 的某一次出现，逐次计数。

Lean 目标固定以下一种构造。先去掉 $m_r(\lambda)<k$ 和 $s\ne k$ 两个条件。全集上的映射 $F$ 将 Ferrers 图转置，并标记共轭分拆的第 $r$ 行。若该行的长度为 $s$，则它在长度为 $s$ 的各行中的编号是 $r$ 减去长度大于 $s$ 的行数。逆映射先加回较长行的行数以还原行号，再转置。

对于原来排除的数对，即满足 $m_r(\lambda)\ge k$ 的数对，映射 $G$ 移去 $k$ 个大小为 $r$ 的部件，加入 $r$ 个大小为 $k$ 的部件，并标记结果中大小为 $k$ 的第 $r$ 次出现。逆映射用标记编号逆转这一交换。从 $A_{n,k}$ 出发，先应用 $F$。若所得标记部件大小不同于 $k$，便返回结果。否则先应用 $G^{-1}$，再重复。由 $B_{n,k}$ 出发时反向操作，每当 $F^{-1}$ 给出被排除的数对，就应用 $G$ 并继续。证明这两套操作互为逆映射。形式化将每一方向的步骤迭代 $(n+1)^{n+1}$ 次，到达可返回结果后保持状态不变。
