import Mathlib
import Standards.Fips204
/-! # ML-DSA-65 definitions from FIPS 204

This module names the ML-DSA-65 constants `q`, `γ1`, `γ2`, `β`, `ω`, `τ` and `d` of FIPS 204 (August 2024) and the
centred remainder `modpm`. Decompose, HighBits, LowBits and UseHint (Algorithms 36, 37, 38 and 40) are those of note 000014,
applied to an integer modulo `q`, and each is followed by its closed form. The scheme's predicate Vf^- and the digest's
packing of signatures into digits rest on these definitions. -/

namespace Aggregate.Circuit

/-- The modulus `q` of ML-DSA, equal to 8,380,417 = 2^23 - 2^13 + 1, as in Table 1 of FIPS 204. -/
def q : ℤ := 8380417
/-- The parameter `γ1` of ML-DSA-65, equal to 2^19 = 524,288. It bounds the coefficients of the mask and of the response
`z`. -/
def γ1 : ℤ := 524288
/-- The parameter `γ2` of ML-DSA-65, equal to (`q` - 1) / 32 = 261,888. It sets the low-order rounding range that
`decompose` uses. -/
def γ2 : ℤ := 261888
/-- The parameter `β` of ML-DSA-65, equal to 196, which is `τ` times η = 4. The verifier's norm test on `z` uses the bound
`γ1` minus `β`. -/
def β : ℤ := 196
/-- The parameter `ω` of ML-DSA-65, equal to 55. It is the largest number of ones that a valid hint may hold. -/
def ω : ℕ := 55
/-- The parameter `τ` of ML-DSA-65, equal to 49. It is the number of nonzero coefficients of the challenge polynomial c. -/
def τ : ℕ := 49
/-- The parameter `d` of ML-DSA, equal to 13. It is the number of low bits dropped from t when the public key stores t1. -/
def d : ℕ := 13

/-- The centred remainder of `m` modulo `α`, as in section 2.3 of FIPS 204. For positive `α`, the code takes the remainder
in 0 to `α` - 1 and subtracts `α` when it exceeds floor(`α` / 2). The result is then greater than -ceil(`α` / 2) and
at most floor(`α` / 2). -/
def modpm (m α : ℤ) : ℤ := if m % α ≤ α / 2 then m % α else m % α - α

theorem modpm_spec (m α : ℤ) (hα : 0 < α) :
    -((α + 1) / 2) < modpm m α ∧ modpm m α ≤ α / 2 ∧ α ∣ m - modpm m α := by
  have h0 := Int.emod_nonneg m hα.ne'
  have h1 := Int.emod_lt_of_pos m hα
  have h2 := Int.mul_ediv_add_emod m α
  unfold modpm
  split_ifs with h
  · refine ⟨by omega, h, ⟨m / α, by linarith⟩⟩
  · refine ⟨by omega, by omega, ⟨m / α + 1, by linarith⟩⟩

open Standards.Fips204 (Decompose HighBits LowBits UseHint ML_DSA_65)

/-- The residue of `r` modulo `q`. -/
def residue (r : ℤ) : Fin 8380417 := Standards.mod r 8380417

/-- Algorithm 36 of FIPS 204, Decompose, at ML-DSA-65. -/
@[irreducible] def decompose (r : ℤ) : ℤ × ℤ := Decompose (P := ML_DSA_65) (residue r)
/-- Algorithm 37, HighBits. -/
@[irreducible] def highBits (r : ℤ) : ℤ := HighBits (P := ML_DSA_65) (residue r)
/-- Algorithm 38, LowBits. -/
@[irreducible] def lowBits (r : ℤ) : ℤ := LowBits (P := ML_DSA_65) (residue r)
/-- Algorithm 40, UseHint. -/
@[irreducible] def useHint (h : Bool) (r : ℤ) : ℤ := UseHint (P := ML_DSA_65) h (residue r)

theorem decompose_form (r : ℤ) : decompose r =
    let rp := r % q
    let r0 := modpm rp (2 * γ2)
    if rp - r0 = q - 1 then (0, r0 - 1) else ((rp - r0) / (2 * γ2), r0) := by
  have e : (((((residue r).val : ℤ)) % 8380417).toNat : ℤ) = r % 8380417 := by
    simp only [residue, Standards.mod]; omega
  have m (x : ℤ) : Standards.Fips204.modPM x (2 * 261888) = modpm x 523776 := by
    simp only [Standards.Fips204.modPM, Standards.mod, modpm]; split_ifs <;> omega
  delta decompose
  show (let r' : ℤ := (((residue r).val : ℤ) % 8380417).toNat; let r0 := Standards.Fips204.modPM r' (2 * 261888)
    if r' - r0 = 8380416 then (0, r0 - 1) else ((r' - r0) / 523776, r0)) = _
  simp only [e, m]; rfl

theorem highBits_form (r : ℤ) : highBits r = (decompose r).1 := by delta highBits decompose; rfl
theorem lowBits_form (r : ℤ) : lowBits r = (decompose r).2 := by delta lowBits decompose; rfl

theorem useHint_form (h : Bool) (r : ℤ) : useHint h r =
    let m := (q - 1) / (2 * γ2)
    let r1 := (decompose r).1
    let r0 := (decompose r).2
    if h = true ∧ r0 > 0 then (r1 + 1) % m
    else if h = true ∧ r0 ≤ 0 then (r1 - 1) % m
    else r1 := by
  have e (x : ℤ) : ((Standards.mod x 16).val : ℤ) = x % 16 := by simp only [Standards.mod]; omega
  delta useHint decompose
  exact if_congr Iff.rfl (e _) (if_congr Iff.rfl (e _) rfl)

attribute [eqns decompose_form] decompose
attribute [eqns highBits_form] highBits
attribute [eqns lowBits_form] lowBits
attribute [eqns useHint_form] useHint

theorem m_eq : (q - 1) / (2 * γ2) = 16 := by decide

end Aggregate.Circuit
