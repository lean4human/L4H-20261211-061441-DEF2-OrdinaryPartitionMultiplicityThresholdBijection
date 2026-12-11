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
