import Sylvanite.Spec.Math.Nizk.NumCheck
import Sylvanite.Proof.Math.Nizk.Inst
/-! The error bounds that the integer side conditions on the parameters give. -/
open ENNReal
namespace Sylvanite.Nizk

theorem div_le_inv_of_nat {x y z : ℕ} (h : z * x ≤ y) : (x : ℝ≥0∞) / y ≤ (z : ℝ≥0∞)⁻¹ := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hy : y ≠ 0 := by have := Nat.mul_pos hz hx; omega
  rw [ENNReal.div_le_iff (by simpa using hy) (by simp), ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (by simpa using hz.ne')) (.inl (by simp)), mul_comm]
  exact_mod_cast h

theorem inv_pow_le {q n lam : ℕ} (h : 2 ^ lam ≤ q ^ n) :
    ((q : ℝ≥0∞) ^ n)⁻¹ ≤ ((2 : ℝ≥0∞) ^ lam)⁻¹ :=
  ENNReal.inv_le_inv.2 (by exact_mod_cast h)

namespace NumCore
variable {q bits logN ψ k m l η g a lam : ℕ} (h : NumCore q bits logN ψ k m l η g a lam)
include h

theorem epsDeg_le : epsDeg (2 ^ logN) (k + l) a q η ≤ ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  have := h.deg
  rw [← Nat.choose_eq_fast_choose] at this
  simpa [epsDeg] using div_le_inv_of_nat this

theorem epsQuery_le : epsQuery (2 ^ logN) l a g ≤ ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  have := h.query
  rw [← Nat.choose_eq_fast_choose] at this
  simpa [epsQuery] using div_le_inv_of_nat this

theorem hidden_le : ((q : ℝ≥0∞) ^ m)⁻¹ ≤ ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ := inv_pow_le h.hidden
theorem fresh_le : ((q : ℝ≥0∞) ^ η)⁻¹ ≤ ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ := inv_pow_le h.fresh
end NumCore

variable {q bits logN ψ k m l η g a lam : ℕ} [Fact q.Prime] {St : Type} {B nz : ℕ}

namespace NumA
variable {e μ zk : ℕ} (h : NumA q bits logN ψ k m l η g a lam e μ zk)
  {K : Type} [Field K] [Algebra (ZMod q) K] [Fintype K] (basis : Module.Basis (Fin e) (ZMod q) K)
include h

omit h in
include basis in
theorem card_K : Fintype.card K = q ^ e := by
  simpa using Fintype.card_congr basis.equivFun.toEquiv

include basis in
/-- The zero-knowledge error: failing or degenerate sumcheck challenges, and a deficient rank. -/
theorem zk_le : (μ : ℝ≥0∞) * (e * (2 ^ 256)⁻¹ + 2 / Fintype.card K) + (2 * μ : ℕ) / Fintype.card K
    ≤ ((2 : ℝ≥0∞) ^ zk)⁻¹ := by
  have h1 := div_le_inv_of_nat h.rank
  have h2 := div_le_inv_of_nat h.fail
  rw [← card_K basis] at h1
  calc _ = ((μ * e : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) + ((4 * μ : ℕ) : ℝ≥0∞) / Fintype.card K := by
        simp only [div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = u
        generalize (Fintype.card K : ℝ≥0∞)⁻¹ = v
        ring
    _ ≤ ((2 ^ (zk + 1) : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ (zk + 1) : ℕ) : ℝ≥0∞)⁻¹ := add_le_add h2 h1
    _ = _ := by
        push_cast
        rw [pow_succ, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two,
          mul_one]
end NumA

namespace NumB
variable {logk ψk ρ nb dq nc : ℕ} {Grp : Type}
  (h : NumB q bits logN ψ k m l η g a lam logk ψk ρ nb dq)
include h

/-- Every round error is at most `2^-lam` when the projection's is. -/
theorem eps_le (pt : ℕ → ZMod q) (ω : Fin k → ZMod q) (front : Front (ZMod q) St (Raw B) m k nz)
    (quad : Quad (ZMod q) St (Fin nc) Grp m k) {εp : ℝ≥0∞} (hp : εp ≤ ((2 : ℝ≥0∞) ^ lam)⁻¹)
    (i : ℕ) : (TailB.ofStreams B bits logN l η ρ nb dq g pt ω front quad).eps a εp i
      ≤ ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  rcases i with _ | _ | i
  · simpa [TailB.eps, TailB.ofStreams] using h.epsDeg_le
  · exact hp
  · simpa [TailB.eps] using inv_pow_le h.batch
end NumB

end Sylvanite.Nizk
