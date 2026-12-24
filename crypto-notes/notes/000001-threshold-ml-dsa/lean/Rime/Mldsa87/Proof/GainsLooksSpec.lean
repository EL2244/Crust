import Quantum.Statement.HashChainRules
import Rime.Mldsa87.Proof.Gains
/-! # The gains of a quantum adversary, with classical calls counted apart

Gains.quantum of Common.Hops.Gains charges the step to a function of small range by the cube of all calls, and charges
a classical call as a layer in the term for collisions. looks takes a smaller value for these two terms where another
rule gives one. In its rule for collisions and in FactorLooks a classical call costs no layer. The quantum claims of
the masked form, of accept bits first and of the stamped form at ML-DSA-87 put in looks, and MeetsLooks says that each
quantum adversary gains no more. -/
noncomputable section
open Common
namespace Quantum
/-- The rule for the step to a range of M values, in root form, for q quantum calls in d layers, routines of j calls and h
classical calls. J counts two calls and two layers for each call of a routine, and N counts the classical calls. -/
def FactorLooks : Prop := Each Bool fun o p j q d h => ∀ k n M : ℕ, 0 < M → let N := n + k * h; let J := 2 * j * k
  SmallRange.Resists o p k n M ((37 * J * √((J * q + N) * d * q) + 7 * √(J * q * N) + 6 * N) / √M) 0
end Quantum
namespace Rime
/-- More.quantum with the smaller of its value partX and that of FactorLooks at j = 1. -/
def More.looks (q d h : ℕ) : More := { More.quantum q d h with
  partX k n M := let N : ℝ := n + k * h
    min ((More.quantum q d h).partX k n M) ((74 * k * √((2 * k * q + N) * d * q) + 7 * √(2 * k * q * N) + 6 * N) / √M) }
/-- Gains.quantum with two terms made smaller where possible. collide may take the bound in which classical calls stand
with the relay's own calls. factor may take 2 x + x², the additive form of the value x of More.looks. -/
def looks (q d h : ℕ) : Gains := { Gains.quantum q d h with
  collide k n μ := let i : ℝ := max (2 * k - 1) 0
    min ((Gains.quantum q d h).collide k n μ) (Quantum.collisionBound (i * q) (i * d) (n + k * h) μ)
  factor k n M := let x := (More.looks q d h).partX k n M; min ((Gains.quantum q d h).factor k n M) (2 * x + x ^ 2) }
/-- The rule holds, a quantum adversary meets both bundles, and the values factor and collide are not negative. The part
on marks takes MarkRule as a premise. -/
def MeetsLooks : Prop := Quantum.FactorLooks ∧ (∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) (A : Quantum.Attacker I Q R α) q d h,
    A.Caps o 1 q d h → (looks q d h).Bounds o A.shadow ∧ (More.looks q d h).Bounds o A.shadow ∧
      (Lemmas.OneRound.Mark.MarkRule → (More.looks q d h).Marks o A.shadow)) ∧
  ∀ q d h k n, (∀ M, 0 ≤ (looks q d h).factor k n M) ∧ ∀ μ, 0 ≤ μ → 0 ≤ (looks q d h).collide k n μ
end Rime
