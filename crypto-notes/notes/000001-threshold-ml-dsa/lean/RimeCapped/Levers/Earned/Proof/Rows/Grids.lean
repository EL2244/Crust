import RimeCapped.Levers.Earned.Proof.Rows.Plan
/-! # The normalisers of the three grids -/
namespace RimeCapped.Levers.Earned.Rows
open Real Finset Common Common.Gauss Num RimeCapped.Rows
open Levers.Rows (GridOk kept_often)

theorem coarse_ok : ∀ r ∈ rows, GridOk r.L r.cA (2 ^ 40 / r.bA) (2 ^ 40 / r.bA) 1.00201 0.99799 ∧
    GridOk r.L0 r.cW (2 ^ 40 / r.bW) (2 ^ 40 / r.bW) 1.00044 0.99955 := by decide +kernel
theorem coarse : Coarse := by
  intro r hr t ρ
  obtain ⟨-, -, L1, L0, -⟩ := counts_pos r hr
  obtain ⟨A, -⟩ := (coarse_ok r hr).1.sound
  obtain ⟨W, -⟩ := (coarse_ok r hr).2.sound
  have eL (p) : (ρ.Ls p : ℕ) = ρ.byRow r.L r.L0 p := by
    unfold Row.Ls Row.byRow; split_ifs; exacts [PNat.toPNat'_coe L1, PNat.toPNat'_coe L0]
  have e (b : ℕ) : (2 ^ 40 / b : ℝ) = ((2 ^ 40 / b : ℚ) : ℝ) := by push_cast; rfl
  rw [← e] at A W
  refine ⟨fun p a => ?_, (kept_often A.2 W.2).trans_eq ((prod_byRow (ρ := ρ) rfl _ _).symm.trans (prod_congr rfl fun p _ => ?_))⟩
  · rw [Row.dA, eL, zero_mul, sub_zero]; unfold Row.Ns Row.byRow; split_ifs
    exacts [A.1 a, W.1 a]
  · rw [eL]; unfold Row.Ns Row.byRow; split_ifs <;> rfl

def finerVar (r : Ints) (e : ℚ) : ℚ := (1 - e) * (2 ^ 40 / r.bB) * (2 ^ 40 / r.bA - 2 ^ 40 / r.bB) / (2 ^ 40 / r.bA - e * (2 ^ 40 / r.bB))
def baseVar (r : Ints) : ℚ := 2 ^ 40 * (r.bB - r.bA) / r.bB ^ 2
def FineOk (r : Ints) : Prop := let d := 523776 / r.L / r.L'
  0 < r.cB ∧ 0 < d ∧ d ∣ 8380416 ∧ 0 < baseVar r ∧ ∀ e ∈ [0], 0 < finerVar r e ∧ wave d (finerVar r e) < 1 ∧
    (1 + 1 / 2 ^ 20) * up (lattice d (finerVar r e) / d * invUp r.cB (baseVar r)) ^ (5 * r.m) ≤ 1
instance (r : Ints) : Decidable (FineOk r) := by unfold FineOk; infer_instance
theorem fine_ok : ∀ r ∈ rows, FineOk r := by decide +kernel
theorem fine : Fine := by
  intro r hr t ρ
  obtain ⟨-, -, L0, -, L1⟩ := counts_pos r hr
  obtain ⟨c0, d0, dv, b0, hv⟩ := fine_ok r hr
  have ed : ρ.dB = 523776 / r.L / r.L' := by
    rw [Row.dB, show (ρ.L : ℕ) = r.L from PNat.toPNat'_coe L0, show (ρ.L' : ℕ) = r.L' from PNat.toPNat'_coe L1]
  have ev : ∀ e : ℚ, ρ.fineVar e = finerVar r e := fun e => by unfold finerVar Row.fineVar; push_cast; rfl
  have eN : ρ.NB = (r.cB * √(2 * π * baseVar r) / 2 ^ 64)⁻¹ := by rw [inv_div]; unfold baseVar; push_cast; rfl
  have v0 : (0 : ℝ) < baseVar r := by exact_mod_cast b0
  have c0' : (0 : ℝ) < r.cB := by exact_mod_cast c0
  have a := le_invUp r.cB b0
  have p : 0 < r.cB * √(2 * π * baseVar r) / 2 ^ 64 := by positivity
  rw [ed, eN, show ρ.nR = 5 * r.m from rfl]
  generalize (r.cB * √(2 * π * baseVar r) / 2 ^ 64 : ℝ) = y at a p
  generalize 523776 / r.L / r.L' = d at *
  have key : ∀ e ∈ [(0 : ℚ)], ∀ a', (1 + 1 / 2 ^ 20) * normaliser d (ρ.fineVar e) a' ^ (5 * r.m) ≤ y⁻¹ ^ (5 * r.m) := fun e he a' => by
    obtain ⟨h1, h2, h3⟩ := hv e he
    have n := normaliser_le_lattice d0 dv h1 h2 a'
    have n0 := normaliser_nonneg d (finerVar r e) a'
    have u := (Rat.cast_le (K := ℝ)).2 (le_up (lattice d (finerVar r e) / d * invUp r.cB (baseVar r)))
    have h3' := (Rat.cast_le (K := ℝ)).2 h3
    rw [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at u
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h3'
    rw [ev, inv_pow, ← one_div (y ^ _), le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul n a p.le (n0.trans n)).trans u) _)
      (by positivity)) h3'
  exact ⟨inv_pos.2 p, fun a' => by simpa using key 0 (by simp) a'⟩
end RimeCapped.Levers.Earned.Rows
