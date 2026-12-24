import Ml87.Common.Regularity.Proof.Ring
import Ml87.Common.Regularity.Proof.Span
-- A copy of `Common.Regularity.Proof.Plan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The plan of the proof, with one proposition for each step -/
noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring
open scoped BigOperators

/-! ## The mean over a uniform matrix -/

def Shape (psi : Fq → ℝ) : Prop := psi 0 = 1 ∧ ∀ x, 0 ≤ psi x ∧ psi x ≤ 1
def power (psi : Fq → ℝ) (m : ℕ) : ℝ := ∑ x, psi x ^ m
/-- The elements of the ring that vanish at each root outside J. -/
def ideal (J : Finset (Fin 256)) : Finset (Fin 256 → Fq) := {x | ∀ i ∉ J, ev (rt i) x = 0}
/-- The roots at which some element of v does not vanish. -/
def slots (v : Vec 8 Fq) : Finset (Fin 256) := {i | ∃ r, ev (rt i) (elt v r) ≠ 0}
def total (psi : Fq → ℝ) (J : Finset (Fin 256)) : ℝ := ∑ x ∈ ideal J, ∏ e, psi (x e)
def IdealCard : Prop := ∀ J, #(ideal J) = q ^ #J
/-- For a uniform A, the seven elements of the adjoint image of v are independent and uniform on the ideal. -/
def AdjMean : Prop := ∀ (v : Vec 8 Fq) (Φ : (Fin 256 → Fq) → ℝ),
  𝔼 A, ∏ j, Φ (elt (adj A v) j) = (𝔼 x ∈ ideal (slots v), Φ x) ^ 7
/-- Any |J| consecutive coefficients determine an element of the ideal. -/
def Determined : Prop := ∀ J (b : ℕ), b + #J ≤ 256 → ∀ x ∈ ideal J,
  (∀ e : Fin 256, b ≤ e → e < b + #J → x e = 0) → x = 0
def Blocks : Prop := ∀ psi J (m : ℕ), Shape psi → 0 < m → m * #J ≤ 256 → total psi J ≤ power psi m ^ #J
def OneSlot : Prop := ∀ psi (δ : ℝ) i, Shape psi → (∀ x : Fq, 2047 ≤ x.valMinAbs.natAbs → psi x ≤ δ) →
  total psi {i} ≤ 1 + q * δ ^ 128

/-! ## The numbers -/

/-- Each nonzero element that lives in s slots has at least b coefficients of size r or more. -/
def Large (s r b : ℕ) : Prop := ∀ J, #J = s → ∀ x ∈ ideal J, x ≠ 0 → b ≤ #{e | r ≤ (x e).valMinAbs.natAbs}
def FewSlots : Prop := Large 2 1308 32 ∧ Large 3 5641 11 ∧ Large 4 770 8

end Common.Regularity
