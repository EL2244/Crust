import Moulin.Proof.Chain.GateMat
import Moulin.Proof.DitherSmooth
import Moulin.Proof.Lift
import Moulin.Proof.Rejection.Units
import Moulin.Statement.Dither
open Shared.Gauss Shared.Gauss.Numbers Moulin.Proof Moulin.Proof.Chain.Dither Moulin.Proof.Test Moulin.Sampler
noncomputable section
namespace Moulin.Dither.Bridge
open Classical Common MeasureTheory Real
open scoped ENNReal
open Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Moulin.Rejection (RealPair noise real)

def cls : Size → Proof.Class | .small => .c32 | .large => .c128
theorem d1_eq (k : Size) : (cls k).row.d1 = k.row.d₁ := by cases k <;> rfl
theorem d2_eq (k : Size) : (cls k).row.d2 = k.row.d₂ := by cases k <;> rfl
theorem l1_eq (k : Size) : (cls k).row.lift1 = k.lift₁ := by cases k <;> rfl
theorem l2_eq (k : Size) : (cls k).row.lift2 = k.lift₂ := by cases k <;> rfl
theorem floors_eq (k : Size) : Chain.floors (cls k) = floors k := by cases k <;> rfl
theorem w_eq : Sampler.w = Sampler.w := by
  first
  | rfl
  | (funext n; induction n using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more n a b => rw [Sampler.w, Sampler.w, a, b])
theorem weights_eq : weights = Sampler.weights := by
  funext i l; rw [Sampler.weights]
theorem width_eq (d) : width d = deviation d / P := by rw [width, weights_eq]; rfl
theorem ga_eq (d) : wide d = Sampler.wide d := by rw [wide, weights_eq]
theorem rest_eq (d Λ) : Chain.rest d Λ = rest d Λ := by
  simp only [Chain.rest, rest, width_eq, gain, variance, Nat.cast_ofNat]
theorem wide_le {d lift floor} (h : Fit d lift floor) (z : ℤ) : Sampler.wide d z ≤ .ofReal (draws * density (deviation d) z) := by
  have P : (0 : ℝ) < _root_.Moulin.P := by norm_num
  have s : 0 < deviation d := (div_pos_iff_of_pos_right P).1 (width_eq d ▸ h.width_pos)
  refine (ga_eq d ▸ ga_le h z).trans_eq ?_
  rw [show density (deviation d) z = _ from dens_scale s P (z : ℝ), ENNReal.ofReal_mul (by unfold draws; positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos P, ENNReal.ofReal_natCast, mul_assoc, width_eq]
  rfl
theorem two_pow_le : (2 : ℝ) ^ (-104.04 : ℝ) ≤ 0.9727 / 2 ^ 104 ∧ (2 : ℝ) ^ (-104.61 : ℝ) ≤ 0.656 / 2 ^ 104 ∧
    0.757 / 2 ^ 87 ≤ (2 : ℝ) ^ (-87.4 : ℝ) := by
  have root {x y : ℝ} (n : ℕ) (hn : n ≠ 0) (hy : 0 ≤ y) (h : x ^ n ≤ y ^ n) : x ≤ y := le_of_pow_le_pow_left₀ hn hy h
  have pw (e : ℝ) (n : ℕ) (m : ℕ) (h : e * n = -m) : ((2 : ℝ) ^ e) ^ n = 1 / 2 ^ m := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), h, rpow_neg (by norm_num), rpow_natCast, one_div]
  refine ⟨root 25 (by norm_num) (by norm_num) ?_, root 100 (by norm_num) (by norm_num) ?_, root 5 (by norm_num) (by positivity) ?_⟩
  · rw [pw _ 25 2601 (by norm_num), div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
      show 2601 = 1 + 104 * 25 from rfl, pow_add (2 : ℝ), one_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [pw _ 100 10461 (by norm_num), div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
      show 10461 = 61 + 104 * 100 from rfl, pow_add (2 : ℝ), one_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [pw _ 5 437 (by norm_num), div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
      show 437 = 2 + 87 * 5 from rfl, pow_add (2 : ℝ), one_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
theorem factor_le : factor ≤ exp (2 ^ (-87.4 : ℝ)) := by
  obtain ⟨a, b, c⟩ := two_pow_le
  have one (x : ℝ) : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
  have u : draws ≤ exp (0.9727 / 2 ^ 104) ^ 21 * exp (0.656 / 2 ^ 104) ^ 20 := by
    unfold draws
    gcongr
    exacts [(one _).trans (exp_le_exp.2 a), (one _).trans (exp_le_exp.2 b)]
  refine (mul_le_mul (pow_le_pow_left₀ (by unfold draws; positivity) u 2816) (one _) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_nat_mul, ← exp_add]
  exact exp_le_exp.2 (le_trans (by norm_num) c)
theorem samplerFactor : SamplerFactor := ⟨fun k d hd z => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [d1_eq k ▸ wide_le (fits (cls k)).1 z, d2_eq k ▸ wide_le (fits (cls k)).2 z], factor_le⟩
theorem image_eq : image = image := rfl
theorem each_eq {α : Type} (n : ℕ) (p : Fin n → PMF α) : each n p = each n p := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun r : PMF (Fin n → α) => p 0 >>= fun a => r >>= fun v => pure (Fin.cons a v : Fin (n + 1) → α)) (ih _)
theorem total_eq' (s₁ s₂ : ℝ) (A : Mat) (μ w) :
    Chain.Dither.total s₁ s₂ A μ w = ∑' y, if image A y = w then normalAt s₁ s₂ μ y else 0 :=
  tsum_congr fun y => by
    rw [image_eq]
    by_cases h : image A y = w
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
theorem lifted_eq (k : Size) (A : Mat) (x a e w) : lifted k A x a e w =
    onCoset A (Numbers.gaussAt (rest k.row.d₁ k.lift₁) (rest k.row.d₂ k.lift₂) (centre k x a e)) w := by
  rw [lifted, gaussAt, ← each_eq (5 * 256), ← each_eq (6 * 256)]; rfl
theorem smooth_of {k : Size} {A : Mat} (G : Smoothing.Good ((floors k).1 ^ 2) ((floors k).2 ^ 2) A) : Smooth (floors k) A :=
  fun s₁ h₁ s₂ h₂ μ w => by
    have := total_near G (floors_eq k ▸ (fits (cls k)).1.floor_pos) (floors_eq k ▸ (fits (cls k)).2.floor_pos) h₁ h₂ μ w
    rw [total_eq'] at this
    unfold Chain.Dither.count at this
    exact this
theorem floor_le {d lift floor} (h : Fit d lift floor) : floor ≤ Chain.rest d lift :=
  le_sqrt_of_sq_le (by linarith [h.room])
theorem smoothing : Smoothing := fun k => ⟨
  by
    have := smooth (cls k)
    rw [floors_eq] at this
    exact le_trans (measure_mono fun A (h : ¬ Smooth _ A) G => h (smooth_of G)) this,
  by rw [← floors_eq, ← rest_eq, ← d1_eq, ← l1_eq]; exact floor_le (fits _).1,
  by rw [← floors_eq, ← rest_eq, ← d2_eq, ← l2_eq]; exact floor_le (fits _).2⟩
theorem centre_real (k : Size) (x : Pair) (a e) : Chain.centre (cls k).row (blank x a e) = centre k (real x) a e := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [Chain.centre, centre, blank, l1_eq, l2_eq, real] <;> push_cast <;> rfl
theorem centre_eq (k : Size) (x : Rejection.RealPair) (a e) (z : Fin 11264 → ℝ) :
    noisy (cls k).row 0 (centre k x a e) z = centre k (x + √((variance : ℝ) / 160) • slice z 0) a e := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [noisy, centre, gain, l1_eq, l2_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, variance, Nat.cast_ofNat] <;>
    (show _ + _ * z _ = (_ * (_ * (_ + _ * z _) + _) + _) / _; ring)
theorem measurable_lifted (k : Size) (A : Mat) (x a e w y) : Measurable fun ε : Rejection.RealPair => lifted k A (x + ε) a e w y := by
  have p₁ := (fits (cls k)).1.rest_pos
  have p₂ := (fits (cls k)).2.rest_pos
  rw [rest_eq, d1_eq, l1_eq] at p₁
  rw [rest_eq, d2_eq, l2_eq] at p₂
  have n (y : Pair) : Measurable fun ε : Rejection.RealPair => Dither.normal (rest k.row.d₁ k.lift₁) (rest k.row.d₂ k.lift₂) (centre k (x + ε) a e) y :=
    (Finset.measurable_prod _ fun _ _ => ((measurable_dens _).comp (by simp only [centre]; fun_prop)).ennreal_ofReal).mul
      (Finset.measurable_prod _ fun _ _ => ((measurable_dens _).comp (by simp only [centre]; fun_prop)).ennreal_ofReal)
  have c (p : Prop) (i : Decidable p) (y) : Measurable fun ε : Rejection.RealPair =>
      if p then Dither.normal (rest k.row.d₁ k.lift₁) (rest k.row.d₂ k.lift₂) (centre k (x + ε) a e) y else 0 := by
    split_ifs; exacts [n y, measurable_const]
  have e' (ε : Rejection.RealPair) := onCoset_apply p₁ p₂ A (centre k (x + ε) a e) w y
  simp only [lifted_eq, e']
  exact (c _ _ y).mul (Measurable.tsum (ι := Pair) fun y => c (image A y = w) (Classical.propDecidable _) y).inv
theorem blur_eq (k : Size) (A : Mat) (x : Rejection.RealPair) (a e w y) :
    blur (cls k).row A 0 (centre k x a e) w y = ∫⁻ ε, lifted k A (x + ε) a e w y ∂noise := by
  rw [blur_apply, ← Rejection.Bridge.noise_eq 0, lintegral_map (measurable_lifted k A _ a e w y) (by unfold slice; fun_prop)]
  simp only [centre_eq, rest_eq, d1_eq, d2_eq, l1_eq, l2_eq, lifted_eq]
theorem splits {k : Size} {A : Mat} (G : Sm (cls k) A) : Splits k A := fun x a F => by
  have h := try_le' x a G 0 fun e v => F e (modq v.1, modq v.2)
  have back (τ y) : (modq (back (cls k).row τ y).1, modq (back (cls k).row τ y).2) = (modq y.1, modq y.2) :=
    Prod.ext (modq_back _ τ y).1 (modq_back _ τ y).2
  have dith : Proof.dither (cls k).row = k.dither := by
    rw [Proof.dither, ga_eq, ga_eq, d1_eq, d2_eq, each_eq (5 * 256), each_eq (6 * 256)]; rfl
  simp only [back, dith, centre_real] at h
  refine le_of_eq_of_le (tsum_congr fun d => congrArg _ (congrArg₂ F ?_ ?_)) (h.trans_eq (congrArg _
    (tsum_congr fun e => congrArg _ (tsum_congr fun w => congrArg _ (tsum_congr fun y => congrArg (· * _) (blur_eq k A (real x) a e w y))))))
  · rw [← l1_eq, ← l2_eq]; rfl
  · rw [← l1_eq, ← l2_eq]
    exact Prod.ext (funext fun _ => Correct.liftForm ..) (funext fun _ => Correct.liftForm ..)
theorem gaussAt_eq (s₁ s₂ μ) : Numbers.gaussAt s₁ s₂ μ = gaussAt s₁ s₂ μ := by
  rw [gaussAt, ← each_eq (5 * 256), ← each_eq (6 * 256)]; rfl
theorem drawn {k : Size} {A : Mat} (G : Sm (cls k) A) : Drawn k A := fun x a e w y => by
  have h := blur_le_gaussAt' (i := 0) (μ := centre k x a e) (w := w) (y := y) G
  rwa [blur_eq, ← unif_w w, gaussAt_eq, width_eq, width_eq, d1_eq, d2_eq] at h
theorem split : Split := fun k =>
  le_trans (measure_mono fun A (h : ¬ (Splits k A ∧ Drawn k A)) G => h ⟨splits G, drawn G⟩) (smooth (cls k))
theorem shift : Shift := fun k A x a e w v => by
  have p₁ := (fits (cls k)).1.rest_pos
  have p₂ := (fits (cls k)).2.rest_pos
  rw [rest_eq, d1_eq, l1_eq] at p₁
  rw [rest_eq, d2_eq, l2_eq] at p₂
  have c : centre k (x + (1 - 1 / (P : ℝ))⁻¹ • real (fun i => 2 * k.row.g₁ * v.1 i, fun i => 2 * k.row.g₂ * v.2 i)) a e =
      centre k x a e + Core.Join.cast v := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> cases k <;>
      simp only [centre, real, Int.cast_mul, Int.cast_ofNat, Core.Join.cast, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Size.lift₁, Size.lift₂, Size.row, Row.small, Row.large, Nat.cast_ofNat] <;> ring
  ext y
  obtain ⟨y, rfl⟩ := (Equiv.addRight v).surjective y
  refine Eq.trans ?_ (map_inj_apply (Equiv.addRight v).injective _ y).symm
  rw [lifted_eq, lifted_eq, c, ← image_eq]
  exact onCoset_shift p₁.ne' p₂.ne' A _ w v y
theorem claim : Claim := ⟨samplerFactor, smoothing, split, shift⟩
end Moulin.Dither.Bridge
