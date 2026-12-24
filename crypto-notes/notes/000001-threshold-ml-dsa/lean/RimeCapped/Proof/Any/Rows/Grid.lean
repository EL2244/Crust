import RimeCapped.Proof.Any.Rows.Plan
import RimeCapped.Proof.Rows.GridNum
/-! # The normalisers of the nineteen rows -/
namespace RimeCapped.Any.Rows
open Real Common Common.Gauss RimeCapped.Num RimeCapped.Rows

/-- The lattice bound at a variance serves all larger variances. -/
theorem normaliser_le_of_le {d : ℕ} (h0 : 0 < d) (hd : d ∣ q - 1) {u : ℚ} (hu : 0 < u) (hy : wave d u < 1) {v : ℝ} (h : u ≤ v) (a : ℝ) :
    normaliser d v a ≤ lattice d u / d := by
  have u0 : (0 : ℝ) < u := by exact_mod_cast hu
  have v0 := u0.trans_le h
  have d0 : (0 : ℝ) < d := by exact_mod_cast h0
  have pos : (0 : ℚ) ≤ 2 * piDown ^ 2 * u / d ^ 2 := by positivity
  have e : exp (-(2 * π ^ 2 * (√v / d) ^ 2)) ≤ wave d u := by
    refine exp_le_of_le ?_ (by linarith [show (0 : ℚ) < 2 ^ 64 by positivity])
    have p : (0 : ℝ) ≤ piDown := by unfold piDown; norm_num
    rw [div_pow, sq_sqrt v0.le]
    push_cast
    rw [neg_le_neg_iff, mul_div_assoc]
    gcongr
    exact piDown_le
  refine (normaliser_le h0 hd v0 a).trans (div_le_div_of_nonneg_right ?_ d0.le)
  have b := delta_le (div_pos (sqrt_pos.2 v0) d0) e (by exact_mod_cast hy)
  have c := (Rat.cast_le (K := ℝ)).2 (le_up (1 + 2 * wave d u / (1 - wave d u ^ 3)))
  rw [RimeCapped.Rows.lattice, fix_eq]
  push_cast at c
  linarith
/-- A normaliser times the inverse of a constant N. -/
theorem normaliser_mul_le {d c : ℕ} (h0 : 0 < d) (hd : d ∣ q - 1) {u v : ℚ} (hu : 0 < u) (hy : wave d u < 1) (hv : 0 < v) (a : ℝ) :
    normaliser d u a * (c * √(2 * π * v) / 2 ^ 64) ≤ (lattice d u / d * invUp c v : ℚ) := by
  have n := normaliser_le_lattice h0 hd hu hy a
  push_cast
  exact mul_le_mul n (le_invUp c hv) (div_nonneg (mul_nonneg c.cast_nonneg (sqrt_nonneg _)) (pow_pos two_pos 64).le) ((normaliser_nonneg d u a).trans n)

/-- The share η of a row. -/
def eta (r : Ints) : ℚ := if r.f1 = 1024 ∧ r.f2 = 1024 then 0 else 1 / 4
theorem eta_eq {r : Ints} (t : Tests r) : (r.row t).η = eta r := by
  show (if r.f1 = 1024 ∧ r.f2 = 1024 then 0 else 1 / 4 : ℝ) = _
  unfold eta; split_ifs <;> simp
def CoarseOk (r : Ints) : Prop := let d := 523776 / r.L; let u := coarseVar r.toInts 0; let v := coarseVar r.toInts (eta r)
  0 < r.L ∧ 0 < r.cA ∧ 0 < d ∧ d ∣ 8380416 ∧ 16 * r.L * d = 8380416 ∧ (0 < u ∧ wave d u < 1) ∧ (0 < v ∧ wave d v < 1) ∧
    lattice d u / d * invUp r.cA u ≤ 1 ∧ 0.998171 ≤ 16 * r.L / 8380417 * invDown r.cA u ∧ lattice d v ≤ 1.0018
def FineOk (r : Ints) : Prop := let d := 523776 / r.L / r.L'
  0 < r.L ∧ 0 < r.L' ∧ 0 < r.cB ∧ 0 < d ∧ d ∣ 8380416 ∧ 0 < baseVar r.toInts ∧ ∀ e ∈ [0, eta r], 0 < finerVar r.toInts e ∧
    wave d (finerVar r.toInts e) < 1 ∧ (1 + 1 / 2 ^ 20) * up (lattice d (finerVar r.toInts e) / d * invUp r.cB (baseVar r.toInts)) ^ (6 * r.m) ≤ 1
instance (r : Ints) : Decidable (CoarseOk r) := by unfold CoarseOk; infer_instance
instance (r : Ints) : Decidable (FineOk r) := by unfold FineOk; infer_instance
theorem coarse_ok : ∀ r ∈ rows, CoarseOk r := by decide +kernel
theorem fine_ok : ∀ r ∈ rows, FineOk r := by decide +kernel

theorem coarse : Coarse := by
  intro r hr t ρ
  obtain ⟨L0, c0, d0, dv, dL, hu, hv, h1, h2, h3⟩ := coarse_ok r hr
  have eL : (ρ.L : ℕ) = r.L := PNat.toPNat'_coe L0
  have ed : ρ.dA = 523776 / r.L := by rw [Row.dA, eL]
  have ev : ∀ e : ℚ, ρ.VA - e * ρ.VB = coarseVar r.toInts e := fun e => by unfold coarseVar; push_cast; rfl
  have e0 : ρ.VA = coarseVar r.toInts 0 := by rw [← ev, Rat.cast_zero, zero_mul, sub_zero]
  have eN : ρ.NA = (r.cA * √(2 * π * coarseVar r.toInts 0) / 2 ^ 64)⁻¹ := by rw [inv_div, ← e0]
  have eN' : ρ.NA' = 1.0018 / (523776 / r.L : ℕ) := rfl
  have qq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  rw [ed, eL, qq, eta_eq, ev, eN, eN', e0]
  have d0' : (0 : ℝ) < (523776 / r.L : ℕ) := by exact_mod_cast d0
  generalize 523776 / r.L = d at *
  have v0 : (0 : ℝ) < coarseVar r.toInts 0 := by exact_mod_cast hu.1
  have c0' : (0 : ℝ) < r.cA := by exact_mod_cast c0
  have b := invDown_le r.cA hu.1
  have p : 0 < r.cA * √(2 * π * coarseVar r.toInts 0) / 2 ^ 64 := by positivity
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  have h3' := (Rat.cast_le (K := ℝ)).2 h3
  have dL' : (16 * r.L * d : ℝ) = 8380416 := by exact_mod_cast dL
  push_cast at h2'
  refine ⟨⟨fun a => ?_, kept_often ?_⟩, fun v l a => ?_, kept_often ?_⟩
  · rw [← one_div, le_div_iff₀ p]
    exact (normaliser_mul_le d0 dv hu.1 hu.2 hu.1 a).trans (by exact_mod_cast h1)
  · rw [← div_div, div_inv_eq_mul]
    exact le_trans (by norm_num at h2' ⊢; exact h2') (mul_le_mul_of_nonneg_left b (by positivity))
  · refine (normaliser_le_of_le d0 dv hv.1 hv.2 l a).trans (div_le_div_of_nonneg_right ?_ d0'.le)
    norm_num at h3' ⊢; exact h3'
  · rw [← mul_div_assoc, div_div_eq_mul_div, dL']; norm_num

theorem fine : Fine := by
  intro r hr t ρ
  obtain ⟨L0, L1, c0, d0, dv, b0, hv⟩ := fine_ok r hr
  have ed : ρ.dB = 523776 / r.L / r.L' := by
    rw [Row.dB, Row.dA, show (ρ.L : ℕ) = r.L from PNat.toPNat'_coe L0, show (ρ.L' : ℕ) = r.L' from PNat.toPNat'_coe L1]
  have ev : ∀ e : ℚ, ρ.fineVar e = finerVar r.toInts e := fun e => by unfold finerVar Row.fineVar; push_cast; rfl
  have eN : ρ.NB = (r.cB * √(2 * π * baseVar r.toInts) / 2 ^ 64)⁻¹ := by rw [inv_div]; unfold baseVar; push_cast; rfl
  have v0 : (0 : ℝ) < baseVar r.toInts := by exact_mod_cast b0
  have c0' : (0 : ℝ) < r.cB := by exact_mod_cast c0
  have p : 0 < r.cB * √(2 * π * baseVar r.toInts) / 2 ^ 64 := by positivity
  rw [ed, eN, eta_eq, show ρ.m = r.m from rfl]
  generalize 523776 / r.L / r.L' = d at *
  have key : ∀ e ∈ [0, eta r], ∀ a, (1 + 1 / 2 ^ 20) * normaliser d (ρ.fineVar (e : ℚ)) a ^ (6 * r.m) ≤
      (r.cB * √(2 * π * baseVar r.toInts) / 2 ^ 64)⁻¹ ^ (6 * r.m) := fun e he a => by
    obtain ⟨h1, h2, h3⟩ := hv e he
    have n := (normaliser_mul_le (c := r.cB) d0 dv h1 h2 b0 a).trans ((Rat.cast_le (K := ℝ)).2 (le_up _))
    have n0 := normaliser_nonneg d (finerVar r.toInts e) a
    have h3' := (Rat.cast_le (K := ℝ)).2 h3
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h3'
    rw [ev, inv_pow, ← one_div (_ ^ (6 * r.m)), le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n _) (by positivity)) h3'
  refine ⟨inv_pos.2 p, fun e he a => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simpa using key 0 (by simp) a
  · exact key (eta r) (by simp) a
end RimeCapped.Any.Rows
