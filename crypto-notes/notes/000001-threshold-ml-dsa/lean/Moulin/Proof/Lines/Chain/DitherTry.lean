import Shared.Gauss.Lemmas.LiftOpenSmooth
import Moulin.Proof.Games.Eng.All
import Moulin.Proof.Lines.Chain.DitherBlur
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
open Shared.Gauss.Numbers (RealPair dens)
open Moulin.Sampler (weights spread)
open Real (pi)
variable (r : Row)

def back (τ : Attempt) (y : Pair) : Pair :=
  (fun k => Moulin.P * y.1 k - q * (r.lift1 * τ.x.1 k + (-(r.lift1 * τ.a.1 k)).val),
    fun k => Moulin.P * y.2 k - q * (r.lift2 * τ.x.2 k + (-(r.lift2 * τ.a.2 k)).val))
theorem cast_back (y X : ℤ) : ((Moulin.P * y - q * X : ℤ) : Fq) = y := by
  have a : ((Moulin.P : ℕ) : Fq) = 1 := by decide +kernel
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, a, ZMod.natCast_self, one_mul, zero_mul,
    sub_zero]
theorem modq_back (τ y) : modq (back r τ y).1 = modq y.1 ∧ modq (back r τ y).2 = modq y.2 :=
  ⟨funext fun _ => cast_back .., funext fun _ => cast_back ..⟩
theorem image_back (A : Mat) (τ y) : image A (back r τ y) = image A y := by
  rw [image, (modq_back r τ y).1, (modq_back r τ y).2, image]
def blank (x : Pair) (a e : Both Fp) : Attempt :=
  ⟨x, 0, 0, a, (fun k => (e.1 k).valMinAbs, fun k => (e.2 k).valMinAbs), 0, .made⟩

def chain : ℝ := (1 + 2 ^ (-104.04 : ℝ)) ^ 21 * (1 + 2 ^ (-104.61 : ℝ)) ^ 20
theorem chain_pos : 0 < chain := by unfold chain; positivity
theorem gauss_le {s : ℝ} (hs : 0 < s) (z : ℤ) : gauss s 0 z ≤ .ofReal (dens s z) := by
  have t : s * √(2 * pi) ≤ Gauss.theta s 0 := by
    have := (Shared.Mldsa.LiftOpen.control_theta_gt (pow_pos hs 2)).le
    rwa [mul_comm (2 * pi), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le] at this
  rw [gauss_dens hs, sub_zero]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ t (Gauss.theta_pos hs 0).le))
theorem dens_scale {s P : ℝ} (hs : 0 < s) (hP : 0 < P) (z : ℝ) : dens s z = P⁻¹ * dens (s / P) (z / P) := by
  have := Real.pi_pos
  rw [dens, dens, Gauss.rho, Gauss.rho, show -(z / P) ^ 2 / (2 * (s / P) ^ 2) = -z ^ 2 / (2 * s ^ 2) by field_simp]
  field_simp
theorem ga_le {d lift floor} (h : Fit d lift floor) (z : ℤ) :
    Sampler.wide d z ≤ .ofReal chain * (Moulin.P : ℝ≥0∞)⁻¹ * .ofReal (dens (width d) (z / Moulin.P)) := by
  have P : (0 : ℝ) < Moulin.P := by norm_num
  have s : 0 < spread 13.2 (weights d.1 d.2) := (div_pos_iff_of_pos_right P).1 h.width_pos
  have one (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
  refine (Engine.laws.2 d.1 d.2 h.chain.1 h.chain.2 z).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_right₀ (one _) h.short)
    (pow_le_pow_right₀ (one _) (by have := h.short; omega)) (by positivity) (by positivity))) ((gauss_le s z).trans_eq ?_)
  rw [dens_scale s P, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos P, ENNReal.ofReal_natCast, width]
variable (lift : ℕ) (x d : ℤ) (a : Fp)
def top : ℤ := q * (lift * x + (-(lift * a)).val) + (-(q * lift) * ((x : Fp) - a) - d : Fp).valMinAbs + d
theorem top_div : Moulin.P * (top lift x d a / Moulin.P) = top lift x d a := by
  refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ Moulin.P).1 ?_)
  simp only [top, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.coe_valMinAbs, ZMod.natCast_zmod_val]
  ring
theorem top_back : Moulin.P * (top lift x d a / Moulin.P) - q * (lift * x + (-(lift * a)).val) =
    d + (-(q * lift) * ((x : Fp) - a) - d : Fp).valMinAbs := by
  rw [top_div, top]; ring
theorem top_centre : ((top lift x d a / Moulin.P : ℤ) : ℝ) - (q * (lift * x + (-(lift * a)).val) +
    (-(q * lift) * ((x : Fp) - a) - d : Fp).valMinAbs : ℤ) / Moulin.P = d / Moulin.P := by
  have P : (Moulin.P : ℝ) ≠ 0 := by norm_num
  have e : (Moulin.P : ℝ) * ((top lift x d a / Moulin.P : ℤ) : ℝ) = top lift x d a := by exact_mod_cast top_div lift x d a
  rw [sub_eq_iff_eq_add', ← add_div, eq_div_iff P, mul_comm, e, top, Int.cast_add]

variable (x : Pair) (a : Both Fp) (d : Pair)
def residues : Both Fp :=
  (fun k => -(q * r.lift1) * (modP x - a).1 k - d.1 k, fun k => -(q * r.lift2) * (modP x - a).2 k - d.2 k)
def rounded : Pair := (fun k => top r.lift1 (x.1 k) (d.1 k) (a.1 k) / Moulin.P, fun k => top r.lift2 (x.2 k) (d.2 k) (a.2 k) / Moulin.P)
theorem blank_e : (blank x a (residues r x a d)).e = residue r (modP x - a) d := rfl
theorem back_rounded : back r (blank x a (residues r x a d)) (rounded r x a d) = d + residue r (modP x - a) d :=
  Prod.ext (funext fun _ => top_back ..) (funext fun _ => top_back ..)
theorem pair_injective : Injective fun d => (residues r x a d, rounded r x a d) := fun d d' h => by
  have e := back_rounded r x a d
  rw [(Prod.mk.inj h).2, ← blank_e, (Prod.mk.inj h).1, back_rounded, blank_e] at e
  exact (add_right_cancel e).symm
theorem unif_pair (m n P : ℕ) [NeZero P] (e : (Fin m → ZMod P) × (Fin n → ZMod P)) :
    unif ((Fin m → ZMod P) × (Fin n → ZMod P)) e = (P : ℝ≥0∞)⁻¹ ^ m * (P : ℝ≥0∞)⁻¹ ^ n := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_prod, card_fun, card_fun, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    ENNReal.mul_inv (.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) (.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
    ENNReal.inv_pow, ENNReal.inv_pow]
theorem regroup (c p u v : ℝ≥0∞) (m n : ℕ) : (c * p) ^ m * u * ((c * p) ^ n * v) = c ^ (m + n) * (p ^ m * p ^ n * (u * v)) := by
  rw [mul_pow, mul_pow, pow_add]; ac_rfl
variable {cls : Class} {A : Mat} (hF : Fits)
include hF in
theorem dither_le : dither cls.row d ≤ .ofReal (chain ^ 2816) * (unif (Both Fp) (residues cls.row x a d) *
    normal (width cls.row.d1) (width cls.row.d2) (centre cls.row (blank x a (residues cls.row x a d))) (rounded cls.row x a d)) := by
  rw [dither, Shared.Gauss.Numbers.pair_apply, each_apply, each_apply, unif_pair, normal, ENNReal.ofReal_pow chain_pos.le,
    show 2816 = 5 * 256 + 6 * 256 from rfl, ← regroup]
  have one {n : ℕ} {f g : Fin n → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ k, f k ≤ c * g k) : ∏ k, f k ≤ c ^ n * ∏ k, g k :=
    (Finset.prod_le_prod' fun k _ => h k).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])
  exact mul_le_mul' (one fun k => (ga_le (fits hF cls).1 _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
    (one fun k => (ga_le (fits hF cls).2 _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
include hF in
theorem try_le (G : Good cls A) (F : Pair → Pair → ℝ≥0∞) :
    mean (dither cls.row) (fun d => F (residue cls.row (modP x - a) d) (d + residue cls.row (modP x - a) d)) ≤
    .ofReal dithered * mean (unif (Both Fp)) fun e => mean (unif (Vec 6 Fq)) fun w =>
      mean (blur cls.row A (centre cls.row (blank x a e)) w) fun y => F (blank x a e).e (back cls.row (blank x a e) y) := by
  let H (p : Both Fp × Pair) : ℝ≥0∞ := unif (Both Fp) p.1 * (unif (Vec 6 Fq) (image A p.2) *
    (blur cls.row A (centre cls.row (blank x a p.1)) (image A p.2) p.2 * F (blank x a p.1).e (back cls.row (blank x a p.1) p.2)))
  calc _ ≤ ∑' d, .ofReal dithered * H (residues cls.row x a d, rounded cls.row x a d) := ENNReal.tsum_le_tsum fun d => by
        simp only [H, back_rounded, blank_e, ← mul_assoc]
        refine mul_le_mul_left ((dither_le x a d hF).trans ?_) _
        rw [show dithered = chain ^ 2816 * (1 + 1 / 2 ^ 240) from rfl, ENNReal.ofReal_mul (pow_pos chain_pos _).le, mul_assoc,
          mul_assoc, mul_assoc, unif_w]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm, ← ENNReal.mul_le_iff_le_inv count_ne_zero count_ne_top]
        exact le_blur hF G
    _ ≤ .ofReal dithered * ∑' p, H p := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (pair_injective _ x a) H) _
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun e => ?_
        simp only [H]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        unfold mean
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact ENNReal.tsum_le_tsum fun y => ENNReal.le_tsum (f := fun w => unif (Vec 6 Fq) w *
          (blur cls.row A (centre cls.row (blank x a e)) w y * F (blank x a e).e (back cls.row (blank x a e) y))) (image A y)
end Moulin.Proof.Lines.Chain.Dither
