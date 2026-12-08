import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open scoped BigOperators

/-- The generalized hypergeometric series in equation (1), with real parameters. -/
noncomputable def kalmykovKarpHypergeometric {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ,
    ((∏ i, (ascPochhammer ℂ n).eval (a i : ℂ)) /
      ((∏ j, (ascPochhammer ℂ n).eval (b j : ℂ)) * (n.factorial : ℂ))) * z ^ n

/-- Kalmykov–Karp Conjecture 3. `Fin.castLE` picks the first `p` denominator entries. -/
def wishpool_target_prop : Prop :=
  ∀ (p q : ℕ) (hpq : p < q) (a : Fin p → ℝ) (b : Fin q → ℝ),
    (∀ j, 0 < b j) →
    (∀ i, b (Fin.castLE hpq.le i) < a i) →
    ∀ z : ℂ, kalmykovKarpHypergeometric a b z = 0 → z.im = 0 ∧ z.re < 0
