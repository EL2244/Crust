import Quantum.Weak.Statement
/-! # The sharp walk between passes

This is Lemma 1 of proofs/adaptive-quantum-kem.md, with tests at the midpoints of the steps.
An event and the rest of the verdicts, apart from finds in layers, give a point of the plane. Distances
of such points add along a walk, and they bound differences of roots, and of chances where no test is made. -/
noncomputable section
namespace Quantum.Weak
open Classical Common Textbook Puncture
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (E : Env Q' R') (i : I')
  (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop)

/-- The roots of the chances of V and of the other verdicts that are no find in a layer, at pass w. -/
def point (w : ℝ) (V : Verdict α' → Prop) : ℂ :=
  ⟨√(outcome L E i A hit stop w V), √(outcome L E i A hit stop w fun v => ¬ V v ∧ v ≠ .found true)⟩
def sigma (s : ℝ) : ℝ := Real.sinh s / √(Real.cosh s)
/-- The cost of J steps of length s from the full test, and of the last step to no test at depth d. -/
def cost (d : ℕ) (s : ℝ) (J : ℕ) : ℝ := sigma s * ∑ j ∈ Finset.range J, √(found L E i A hit stop (Real.tanh ((j + 1 / 2) * s))) +
  √d * Real.exp (-(J * s)) * √(found L E i A hit stop (Real.tanh (J * s)))

/-- One step costs the root of the chance of a find at its midpoint, times sigma s. -/
def Midpoint : Prop := Puncture.Each fun L E i A _ _ _ _ _ _ _ => ∀ hit stop (u s : ℝ) V, ¬ V (.found true) → 0 < s → s / 2 ≤ u →
  ‖point L E i A hit stop (Real.tanh (u + s / 2)) V - point L E i A hit stop (Real.tanh (u - s / 2)) V‖ ≤
    sigma s * √(found L E i A hit stop (Real.tanh u))
/-- The walk from no test to the full test. If one ε bounds the finds at all passes, the cost is a factor on sqrt ε. -/
def Sharp : Prop := Puncture.Each fun L E i A _ _ _ _ _ d _ => ∀ hit stop (s : ℝ) (J : ℕ) V, ¬ V (.found true) → 0 < s →
  ‖point L E i A hit stop 1 V - point L E i A hit stop 0 V‖ ≤ cost L E i A hit stop d s J ∧
  ∀ ε, (∀ y, 0 ≤ y → found L E i A hit stop (Real.tanh y) ≤ ε) →
    cost L E i A hit stop d s J ≤ (J * sigma s + √d * Real.exp (-(J * s))) * √ε
/-- Two hosts that agree off the set. With no test, chances and their roots differ by at most the sum of the two costs.
The event may hold classical finds and stops, and stop marks messages alone. -/
def TwoHosts : Prop := Puncture.Each fun L E i A o _ a k _ d _ => ∀ (h : Host L) hit stop (s : ℝ) (J : ℕ) V,
  Law.Pointwise o (Sum.elim a fun _ => true) k h → (∀ s x, ¬ hit s x → h x s = L.host x s) → (∀ s x, stop s x → ¬ o x) →
  ¬ V (.found true) → 0 < s → let x := cost L E i A hit stop d s J + cost (withHost L h) E i A hit stop d s J
  let p := outcome L E i A hit stop 1 V; let p' := outcome (withHost L h) E i A hit stop 1 V
  |√p - √p'| ≤ x ∧ |p - p'| ≤ x
/-- The factor at the depths 2^32 and 2^64, where the full test alone has 2^16 and 2^32. -/
def Sizes : Prop := let s := Real.log (39 / 8)
  0 < s ∧ 7 * sigma s + √(2 ^ 32) * Real.exp (-(7 * s)) ≤ 11.26 ∧ 14 * sigma s + √(2 ^ 64) * Real.exp (-(14 * s)) ≤ 21.52
def SharpClaim : Prop := Midpoint ∧ Sharp ∧ TwoHosts ∧ Sizes
end Quantum.Weak
