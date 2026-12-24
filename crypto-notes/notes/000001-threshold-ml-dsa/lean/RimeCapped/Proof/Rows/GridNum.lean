import RimeCapped.Proof.Rows.Grid
import RimeCapped.Proof.Rows.Plan
/-! # The normalisers of the eight rows -/
namespace RimeCapped.Rows
open Real Common Common.Gauss Num

/-- A bound on exp(-2 π² v/d²), and the lattice bound times d. -/
def wave (d : ℕ) (v : ℚ) : ℚ := expUp (-(2 * piDown ^ 2 * v / d ^ 2))
def lattice (d : ℕ) (v : ℚ) : ℚ := fix (wave d v) fun y => up (1 + 2 * y / (1 - y ^ 3))
theorem normaliser_le_lattice {d : ℕ} (h0 : 0 < d) (hd : d ∣ q - 1) {v : ℚ} (hv : 0 < v) (hy : wave d v < 1) (a : ℝ) :
    normaliser d v a ≤ lattice d v / d := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  have d0 : (0 : ℝ) < d := by exact_mod_cast h0
  have pos : (0 : ℚ) ≤ 2 * piDown ^ 2 * v / d ^ 2 := by positivity
  have e : exp (-(2 * π ^ 2 * (√v / d) ^ 2)) ≤ wave d v := by
    refine exp_le_of_le ?_ (by linarith [show (0 : ℚ) < 2 ^ 64 by positivity])
    have p : (0 : ℝ) ≤ piDown := by unfold piDown; norm_num
    rw [div_pow, sq_sqrt v0.le]
    push_cast
    rw [neg_le_neg_iff, mul_div_assoc]
    gcongr
    exact piDown_le
  refine (normaliser_le h0 hd v0 a).trans (div_le_div_of_nonneg_right ?_ d0.le)
  have b := delta_le (div_pos (sqrt_pos.2 v0) d0) e (by exact_mod_cast hy)
  have c := (Rat.cast_le (K := ℝ)).2 (le_up (1 + 2 * wave d v / (1 - wave d v ^ 3)))
  rw [lattice, fix_eq]
  push_cast at c
  linarith

/-- Bounds on c √(2 π v)/2^64, the inverse of a constant N. -/
def invUp (c : ℕ) (v : ℚ) : ℚ := c * sqrtUp (2 * piUp * v) / 2 ^ 64
def invDown (c : ℕ) (v : ℚ) : ℚ := c * sqrtDown (2 * piDown * v) / 2 ^ 64
theorem le_invUp (c : ℕ) {v : ℚ} (hv : 0 < v) : c * √(2 * π * v) / 2 ^ 64 ≤ invUp c v := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  have := sqrt_le_sqrtUp (2 * piUp * v)
  unfold invUp; push_cast at this ⊢
  gcongr
  exact le_trans (sqrt_le_sqrt (by gcongr; exact le_piUp)) this
theorem invDown_le (c : ℕ) {v : ℚ} (hv : 0 < v) : invDown c v ≤ c * √(2 * π * v) / 2 ^ 64 := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  have := sqrtDown_le (2 * piDown * v)
  unfold invDown; push_cast at this ⊢
  gcongr
  exact this.trans (sqrt_le_sqrt (by gcongr; exact piDown_le))

/-- The variances of the coarse and of the fine draw at the share e. -/
def coarseVar (r : Ints) (e : ℚ) : ℚ := 2 ^ 40 / r.bA - e * (2 ^ 40 / r.bB)
def finerVar (r : Ints) (e : ℚ) : ℚ := (1 - e) * (2 ^ 40 / r.bB) * (2 ^ 40 / r.bA - 2 ^ 40 / r.bB) / (2 ^ 40 / r.bA - e * (2 ^ 40 / r.bB))
def baseVar (r : Ints) : ℚ := 2 ^ 40 * (r.bB - r.bA) / r.bB ^ 2
def CoarseOk (r : Ints) : Prop := let d := 523776 / r.L
  0 < r.L ∧ 0 < r.cA ∧ 0 < d ∧ d ∣ 8380416 ∧ 16 * r.L * d = 8380416 ∧ (∀ e ∈ [0, 1 / 4], 0 < coarseVar r e ∧ wave d (coarseVar r e) < 1) ∧
    lattice d (coarseVar r 0) / d * invUp r.cA (coarseVar r 0) ≤ 1 ∧ 0.998171 ≤ 16 * r.L / 8380417 * invDown r.cA (coarseVar r 0) ∧
    lattice d (coarseVar r (1 / 4)) ≤ 1.0018
def FineOk (r : Ints) : Prop := let d := 523776 / r.L / r.L'
  0 < r.L ∧ 0 < r.L' ∧ 0 < r.cB ∧ 0 < d ∧ d ∣ 8380416 ∧ 0 < baseVar r ∧ ∀ e ∈ [0, 1 / 4], 0 < finerVar r e ∧ wave d (finerVar r e) < 1 ∧
    (1 + 1 / 2 ^ 20) * up (lattice d (finerVar r e) / d * invUp r.cB (baseVar r)) ^ (6 * r.m) ≤ 1
instance (r : Ints) : Decidable (CoarseOk r) := by unfold CoarseOk; infer_instance
instance (r : Ints) : Decidable (FineOk r) := by unfold FineOk; infer_instance
theorem coarse_ok : ∀ r ∈ rows, CoarseOk r := by decide +kernel
theorem fine_ok : ∀ r ∈ rows, FineOk r := by decide +kernel

theorem kept_often {x : ℝ} (h : 0.998171 ≤ x) : 0.06 ≤ x ^ 1536 := by
  have a : (6 / 100 : ℚ) ≤ (998171 / 1000000) ^ 1536 := by decide +kernel
  have b := (Rat.cast_le (K := ℝ)).2 a
  rw [Rat.cast_pow, Rat.cast_div, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat] at b
  exact le_trans (by norm_num) (b.trans (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) h) _))

theorem coarse : Coarse := by
  intro r hr t ρ x hx
  obtain ⟨L0, c0, d0, dv, dL, hv, h1, h2, h3⟩ := coarse_ok r hr
  have eL : (ρ.L : ℕ) = r.L := PNat.toPNat'_coe L0
  have ed : ρ.dA = 523776 / r.L := by rw [Row.dA, eL]
  have ev : ∀ e : ℚ, ρ.VA - e * ρ.VB = coarseVar r e := fun e => by unfold coarseVar; push_cast; rfl
  have qq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
  rw [ed, eL, qq]
  have d0' : (0 : ℝ) < (523776 / r.L : ℕ) := by exact_mod_cast d0
  generalize hd : 523776 / r.L = d at *
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx hv
  rcases hx with rfl | rfl
  · have e0 := ev 0
    have eN : ρ.NA = (r.cA * √(2 * π * coarseVar r 0) / 2 ^ 64)⁻¹ := by
      rw [inv_div, ← e0, Rat.cast_zero, zero_mul, sub_zero]
    have v0 : (0 : ℝ) < coarseVar r 0 := by exact_mod_cast hv.1.1
    have c0' : (0 : ℝ) < r.cA := by exact_mod_cast c0
    have a := le_invUp r.cA hv.1.1
    have b := invDown_le r.cA hv.1.1
    have p : 0 < r.cA * √(2 * π * coarseVar r 0) / 2 ^ 64 := by positivity
    rw [Rat.cast_zero] at e0
    dsimp only
    rw [e0, eN]
    generalize (r.cA * √(2 * π * coarseVar r 0) / 2 ^ 64 : ℝ) = y at a b p
    have h1' := (Rat.cast_le (K := ℝ)).2 h1
    have h2' := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at h1' h2'
    refine ⟨fun a' => ?_, kept_often ?_⟩
    · have n := normaliser_le_lattice d0 dv hv.1.1 hv.1.2 a'
      have n0 := normaliser_nonneg d (coarseVar r 0) a'
      rw [← one_div, le_div_iff₀ p]
      exact (mul_le_mul n a p.le (n0.trans n)).trans h1'
    · rw [← div_div, div_inv_eq_mul]
      refine le_trans (by norm_num at h2' ⊢; exact h2') (mul_le_mul_of_nonneg_left b (by positivity))
  · have e1 := ev (1 / 4)
    have eN : ρ.NA' = 1.0018 / d := by rw [← hd]
    have h3' := (Rat.cast_le (K := ℝ)).2 h3
    have dL' : (16 * r.L * d : ℝ) = 8380416 := by exact_mod_cast dL
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at e1
    dsimp only
    rw [eN]
    refine ⟨fun a' => ?_, kept_often ?_⟩
    · rw [show ρ.η = 1 / 4 from rfl, e1]
      refine (normaliser_le_lattice d0 dv hv.2.1 hv.2.2 a').trans (div_le_div_of_nonneg_right ?_ d0'.le)
      norm_num at h3' ⊢; exact h3'
    · rw [← mul_div_assoc, div_div_eq_mul_div, dL']; norm_num

theorem fine : Fine := by
  intro r hr t ρ
  obtain ⟨L0, L1, c0, d0, dv, b0, hv⟩ := fine_ok r hr
  have ed : ρ.dB = 523776 / r.L / r.L' := by
    rw [Row.dB, Row.dA, show (ρ.L : ℕ) = r.L from PNat.toPNat'_coe L0, show (ρ.L' : ℕ) = r.L' from PNat.toPNat'_coe L1]
  have ev : ∀ e : ℚ, ρ.fineVar e = finerVar r e := fun e => by unfold finerVar Row.fineVar; push_cast; rfl
  have eN : ρ.NB = (r.cB * √(2 * π * baseVar r) / 2 ^ 64)⁻¹ := by rw [inv_div]; unfold baseVar; push_cast; rfl
  have v0 : (0 : ℝ) < baseVar r := by exact_mod_cast b0
  have c0' : (0 : ℝ) < r.cB := by exact_mod_cast c0
  have a := le_invUp r.cB b0
  have p : 0 < r.cB * √(2 * π * baseVar r) / 2 ^ 64 := by positivity
  rw [ed, eN, show ρ.m = r.m from rfl]
  generalize (r.cB * √(2 * π * baseVar r) / 2 ^ 64 : ℝ) = y at a p
  generalize 523776 / r.L / r.L' = d at *
  have key : ∀ e ∈ [(0 : ℚ), 1 / 4], ∀ a', (1 + 1 / 2 ^ 20) * normaliser d (ρ.fineVar e) a' ^ (6 * r.m) ≤ y⁻¹ ^ (6 * r.m) := fun e he a' => by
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
  refine ⟨inv_pos.2 p, fun e he a' => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simpa using key 0 (by simp) a'
  · have := key (1 / 4) (by simp) a'
    rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at this
end RimeCapped.Rows
