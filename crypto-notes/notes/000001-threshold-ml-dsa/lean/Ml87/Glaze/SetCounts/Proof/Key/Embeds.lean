import Ml87.Glaze.SetCounts.Proof.Key.Copies
import Ml87.Glaze.Centred.Game.Proof.Continuous
-- A copy of `Glaze.SetCounts.Proof.Key.Embeds` at the constants of ML-DSA-87.
/-! # The embedding on ML-DSA-87 -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Keys
open Common Common.Gauss Real Classical Function Glaze.Game.Joined.Groups MeasureTheory ProbabilityTheory
open JointTest (parts RealPair)
open JointTest.Proof (mean_mix)
open Glaze.Game (noisy cancelling continuousMlwe blurred)
open Glaze.Game.NormalForm (regular regular_ge mean_cancelling cancels measurable_noisy pr_eq passes_sample passes)
open Finset hiding pi image
open scoped ENNReal

theorem delta_two : delta 2 ≤ 1.072 * 2⁻¹ ^ 113 := delta_two_le.trans (by
  rw [show (-(112.9 : ℝ)) = -(113 : ℕ) + 0.1 by norm_num, rpow_add two_pos, rpow_neg two_pos.le, rpow_natCast, inv_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_) (by positivity)
  rw [← rpow_natCast, ← rpow_mul two_pos.le]; norm_num)
theorem iota_mem : 0 ≤ iota ∧ iota ≤ 2.15 * 2⁻¹ ^ 113 := by
  have a := delta_two; have b := delta_nonneg 2
  have c : 0 < 1 - delta 2 := by linarith [show (1.072 * 2⁻¹ ^ 113 : ℝ) < 1 by norm_num]
  refine ⟨log_nonneg ((one_le_div c).2 (by linarith)), (log_le_sub_one_of_pos (by positivity)).trans ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ c]
  nlinarith [show (2⁻¹ ^ 113 : ℝ) ≤ 1 / 1000 by norm_num, show (0 : ℝ) < 2⁻¹ ^ 113 by positivity]
theorem loss_le {κ : Key 15} {x : ℝ} (h : (κ.inner + 2 * κ.m : ℝ) ≤ x) : loss κ ≤ 256 * 15 * x * (2.15 * 2⁻¹ ^ 113) := by
  have : (0 : ℝ) ≤ κ.inner + 2 * κ.m := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) iota_mem.2 iota_mem.1 (mul_nonneg (by norm_num) (this.trans h))
theorem loss_small {κ : Key 15} (c : κ.InRange) : exp (loss κ) ≤ 1 + 2⁻¹ ^ 14 := by
  have m := c.2.2.2.2.2.1
  have t : κ.top ≤ 9 := c.2.2.2.2.1.trans (min_le_right ..)
  have n : κ.inner ≤ 9 * (4096 * 9) := (sum_le_card_nsmul _ _ (4096 * 9) fun z hz => Nat.mul_le_mul ((Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos m))
    ((windows_le (mem_Icc.1 hz).2).trans t)).trans (by rw [Nat.card_Icc, smul_eq_mul]; omega)
  have l : loss κ ≤ 2⁻¹ ^ 20 := (loss_le (x := 400000) (by exact_mod_cast (by omega : κ.inner + 2 * κ.m ≤ 400000))).trans (by norm_num)
  exact (exp_le_exp.2 l).trans ((exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num))

/-! ## Pairs as fifteen polynomials -/
theorem parts_stack {S : Type} (b : Vec 7 S × Vec 8 S) : parts (stack b) = b := by
  refine Prod.ext (funext fun i => dif_pos i.2) (funext fun i => (dif_neg (by simp)).trans (congrArg b.2 (Fin.ext (by simp))))
theorem imageOf_add (A : Mat) (x y : Vec 15 ℤ) : imageOf A (x + y) = imageOf A x + imageOf A y := image_add A (parts x) (parts y)
theorem measurable_stack : Measurable (stack (S := ℝ)) := Measurable.of_eval fun i => by
  unfold stack; split_ifs
  exacts [(measurable_pi_apply _).comp measurable_fst, (measurable_pi_apply _).comp measurable_snd]
instance (n a) : IsProbabilityMeasure (Common.normal n a) := by unfold Common.normal; infer_instance
theorem stack_law {κ : Key 15} (h : κ.first = 7) : MeasurePreserving stack ((Common.normal 7 κ.width.1).prod (Common.normal 8 κ.width.2)) (errors κ) := by
  refine ⟨measurable_stack, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : stack ⁻¹' Set.univ.pi s = (Set.univ.pi fun i : Fin (7 * 256) => s (Fin.castAdd (8 * 256) i)) ×ˢ (Set.univ.pi fun i : Fin (8 * 256) => s (Fin.natAdd (7 * 256) i)) := by
    ext b
    have := Fin.forall_fin_add (m := 7 * 256) (n := 8 * 256) (P := fun i => stack b i ∈ s i)
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine this.trans (and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_))
    exacts [by rw [show stack b (Fin.castAdd (8 * 256) i) = b.1 i from congrFun (congrArg Prod.fst (parts_stack b)) i],
      by rw [show stack b (Fin.natAdd (7 * 256) i) = b.2 i from congrFun (congrArg Prod.snd (parts_stack b)) i]]
  rw [Measure.map_apply measurable_stack (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Common.normal, Common.normal, Measure.pi_pi, Measure.pi_pi]
  refine .trans (congrArg₂ _ (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_))
    (Fin.prod_univ_add (a := 7 * 256) (b := 8 * 256) fun i => gaussianReal 0 ((κ.ρ i : ℝ) ^ 2).toNNReal (s i)).symm
  · rw [Key.ρ, if_pos (by have := i.2; simp only [h, Fin.divNat, Fin.val_castAdd]; omega)]
  · rw [Key.ρ, if_neg (by simp only [h, Fin.divNat, Fin.val_natAdd]; omega)]

variable {r : ℕ} [Fact r.Prime] {κ : Key 15} {U : Finset κ.Party} {P : Vec 15 ℝ} (G : Game κ r)
theorem sample_le {n : ℕ} {κ : Key n} {U : Finset κ.Party} {P : Vec n ℝ} {Φ : Reader κ r} (h : ∀ o s V, Φ o s V ≤ 1) (b) : onSample U P Φ b ≤ 1 :=
  (lintegral_mono fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => h ..).trans_eq (by simp)
/-- The game with `τ` added to the image. -/
def moved (A : Mat) (τ : Vec 8 Fq) : Reader κ r := fun o s V => G o A (imageOf A s + τ) V
theorem embed_eq (a b) : embed U P G a b = ind (Injective a.1.app) * onSample U P (moved G (cancelling a) 0) (stack b) := by
  unfold moved; simp only [embed, ind, ite_mul, one_mul, zero_mul, add_zero]
theorem sample_noisy (c : Fine κ U) (A : Mat) (u : Vec 7 Fq × Vec 8 Fq) (e : RealPair) :
    onSample U P (moved G A 0) (stack (noisy u.1 e.1, noisy u.2 e.2)) = onSample U P (moved G A (A.app u.1 + u.2)) (stack e) := by
  have lift {n : ℕ} (v : Vec n Fq) (x : Vec n ℝ) : ∃ t : Vec n ℤ, modq t = v ∧ ∀ i, noisy v x i = x i + t i :=
    ⟨fun i => (v i).val - q * ⌊((v i).val + x i) / q⌋, funext fun i => by
      simp only [modq, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, ZMod.natCast_zmod_val], fun i => by
      rw [noisy, Int.fract, mul_sub (q : ℝ), mul_div_cancel₀ _ (by norm_num [q])]; push_cast; ring⟩
  obtain ⟨t₁, a₁, b₁⟩ := lift u.1 e.1; obtain ⟨t₂, a₂, b₂⟩ := lift u.2 e.2
  rw [show stack (noisy u.1 e.1, noisy u.2 e.2) = fun k => stack e k + stack (t₁, t₂) k from funext fun k => by unfold stack; split_ifs; exacts [b₁ _, b₂ _], sample_add P c]
  refine congrArg (onSample U P · _) (funext₃ fun o s V => congrArg (G o A · V) ?_)
  rw [add_zero, imageOf_add, ← a₁, ← a₂, imageOf, imageOf, parts_stack]; rfl
variable (U P) in
/-- The mean on normal errors. -/
def onErrors (A : Mat) (τ : Vec 8 Fq) : ℝ≥0∞ := ∫⁻ e, onSample U P (moved G A τ) e ∂errors κ
variable {G} (hG : ∀ o A t, Measurable (G o A t))
include hG
theorem blur_eq (c : Fine κ U) (h : κ.first = 7) (a) (u : Vec 7 Fq × Vec 8 Fq) :
    ∫⁻ e, embed U P G a (noisy u.1 e.1, noisy u.2 e.2) ∂(Common.normal 7 κ.width.1).prod (Common.normal 8 κ.width.2) =
      ind (Injective a.1.app) * onErrors U P G (cancelling a) ((cancelling a).app u.1 + u.2) := by
  simp only [embed_eq, sample_noisy G c]
  rw [lintegral_const_mul' _ _ (ind_ne_top _), (stack_law h).lintegral_comp (measurable_onSample (Φ := moved G _ _) P fun _ _ => hG ..)]; rfl
theorem advantage_eq (c : Fine κ U) (h : κ.first = 7) : advantage U P G = regular.toReal * |(mean (Common.unif Mat) fun A => onErrors U P G A 0).toReal -
    (mean (Common.unif Mat) fun A => mean (Common.unif _) (onErrors U P G A)).toReal| := by
  have blur := blur_eq (P := P) hG c h
  unfold advantage continuous
  rw [← abs_of_nonneg (ENNReal.toReal_nonneg (a := regular)), ← abs_mul, mul_sub, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul, ← mean_cancelling, ← mean_cancelling]
  simp only [blur, fun a x y => blur a (x, y), mean_mul]
  refine congrArg _ (congrArg₂ (·.toReal - ·.toReal) (mean_congr _ fun a _ => ?_) (mean_congr _ fun a _ => congrArg _ ?_))
  · by_cases h : Injective a.1.app
    · simp only [cancels a h, neg_add_cancel, mean_const]
    · simp only [ind_neg h, zero_mul]
  · rw [mean_unif_prod]
    exact (mean_congr _ fun u _ => mean_unif_equiv (.addLeft ((cancelling a).app u)) (onErrors U P G (cancelling a))).trans (mean_const ..)
theorem uniform_eq (A : Mat) : mean (Common.unif _) (fun τ => onDeal U P (moved G A τ)) = onDeal U P fun o _ V => mean (Common.unif _) fun t => G o A t V := by
  unfold onDeal
  rw [mean_comm]
  refine congrArg _ (funext fun d => (Flurry.Bridged.lintegral_mean _ _ fun _ => hG ..).symm.trans (lintegral_congr fun V => ?_))
  exact mean_unif_equiv (.addLeft (imageOf A (d.hidden U))) fun t => G (known U d) A t V
omit hG
instance (κ : Key 15) : IsProbabilityMeasure (errors κ) := by unfold errors; infer_instance
instance {n : ℕ} (P : Vec n ℝ) (s) : IsProbabilityMeasure (copyOf P s) := by unfold copyOf; infer_instance
theorem embeds : Embeds := fun κ r _ U P G c hr hU h b hG one => by
  have f : Fine κ U := ⟨c, hU⟩
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · have h0 : 0 ≤ half κ := pow_nonneg (zero_le_one.trans one_le_band) _
    have e1 (A τ) : onErrors U P G A τ ≤ 1 := (lintegral_mono fun _ => sample_le (fun _ _ _ => one ..) _).trans_eq (by simp)
    have d1 (Φ : Reader κ r) (h : ∀ o s V, Φ o s V ≤ 1) : onDeal U P Φ ≤ 1 := mean_le_one _ fun _ => (lintegral_mono fun _ => h ..).trans_eq (by simp)
    have carry {x y : ℝ≥0∞} (l : x ≤ .ofReal (half κ) * y) (y1 : y ≤ 1) : x.toReal ≤ half κ * y.toReal := by
      rw [← ENNReal.toReal_ofReal h0, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top y1)) l
    have real : onImage U P G ≤ half κ * (mean (Common.unif Mat) fun A => onErrors U P G A 0).toReal := carry (by
      rw [← mean_mul]
      refine mean_mono _ fun A _ => le_of_eq_of_le ?_ (both (Φ := moved G A 0) f hr b fun _ _ => hG ..).1
      simp only [onDeal, moved, add_zero]) (mean_le_one _ fun _ => e1 ..)
    have ideal : (mean (Common.unif Mat) fun A => mean (Common.unif _) (onErrors U P G A)).toReal ≤ half κ * onUniform U P G := carry (by
      rw [← mean_mul]
      refine mean_mono _ fun A _ => ?_
      rw [← uniform_eq hG, ← mean_mul]
      exact mean_mono _ fun τ _ => (both (Φ := moved G A τ) f hr b fun _ _ => hG ..).2) (mean_le_one _ fun _ => d1 _ fun _ _ _ => mean_le_one _ fun _ => one ..)
    rw [advantage_eq hG f h, mul_comm (1 + _), mul_assoc]
    have u0 : 0 ≤ onUniform U P G := ENNReal.toReal_nonneg
    have x0 := ENNReal.toReal_nonneg (a := mean (Common.unif Mat) fun A => onErrors U P G A 0)
    generalize (mean (Common.unif Mat) fun A => onErrors U P G A 0).toReal = X at *
    generalize (mean (Common.unif Mat) fun A => mean (Common.unif _) (onErrors U P G A)).toReal = Y at *
    refine real.trans (mul_le_mul (half_le κ) ?_ x0 (exp_pos _).le)
    have gap := le_abs_self (X - Y)
    have block := mul_le_mul_of_nonneg_right regular_ge (abs_nonneg (X - Y))
    have small := mul_le_mul_of_nonneg_right ((half_le κ).trans (loss_small c)) u0
    have := abs_nonneg (X - Y)
    linarith
  · simp only [funext (embed_eq G a)]
    exact ((measurable_onSample P fun _ _ => hG ..).comp measurable_stack).const_mul _
  · rw [embed]; split_ifs
    exacts [sample_le (fun _ _ _ => one ..) _, zero_le_one]

theorem ties : Ties := fun X _ _ s read D h => by
  have e (a) (b : Vec 7 Fq × Vec 8 Fq) : mean (blurred s read b) (fun x => passes (D a x)) =
      ∫⁻ e, mean (read (noisy b.1 e.1, noisy b.2 e.2)) (fun x => law (D a x) (fun _ => none) True) ∂(Common.normal 7 s.1).prod (Common.normal 8 s.2) :=
    mean_mix _ (fun x => (h x).comp ((measurable_noisy b.1).prodMap (measurable_noisy b.2))) _
  simp only [continuousMlwe, continuous, pr_eq, passes_sample, e]

end SetCounts.Keys
