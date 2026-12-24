import RimeCapped.Proof.Top.Draws
import Common.Tools.Ring
/-! # From Game 9 to MLWE and SelfTargetMSIS -/
noncomputable section
namespace RimeCapped.Outer
open Classical Finset Function MeasureTheory Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} (D : Draws ρ) (w : Win) (B : Core.Caller ρ)

theorem one_le_e1 (hρ : Fit ρ κ) : 1 ≤ κ.e1 := by
  obtain ⟨h0, h1⟩ := hρ.smoothing.2.1
  have : (1 : ℝ) / 2 ^ 30 < 1 := by norm_num
  unfold Choice.e1; rw [le_div_iff₀ (by linarith)]; linarith
theorem one_le_box (hρ : Fit ρ κ) : 1 ≤ boxFactor ρ κ := by
  have := sub_nonneg.2 (one_le_e1 hρ)
  exact one_le_exp (by positivity)
theorem one_le_flip (hρ : Fit ρ κ) : 1 ≤ flip ρ w := by
  have := hρ.orders.1
  cases w
  · exact le_rfl
  · show 1 ≤ ρ.M / (ρ.M - 1); rw [le_div_iff₀ (by linarith)]; linarith
theorem odds_nonneg (p : P Prop) (T) : 0 ≤ odds p T := ENNReal.toReal_nonneg
theorem odds_le_one (p : P Prop) (T) : odds p T ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using law_le_one p T)
theorem stop_nonneg : 0 ≤ stopTerm ρ := by unfold stopTerm; positivity

/-- The mean of a value over matrix, piece, samples and image, where img gives the law of the image. -/
def across (img : Mat → Pair → PMF (Vec 6 Fq)) (E : Rho × Mat → Pair → ρ.Samples → Vec 6 Fq → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean ρ.piece fun x => mean D.samples fun s => mean (img a.2 x) (E a x s)
/-- The true image. -/
def trueImage (A : Mat) (x : Pair) : PMF (Vec 6 Fq) := pure (image A (whole x))
/-- Game 9 on good matrices. -/
def nine (κ : Choice) (img : Mat → Pair → PMF (Vec 6 Fq)) : ℝ≥0∞ :=
  across D img fun a x s t => ind (Good ρ κ a.2) * law (ideal w a x t (B (a, s))) (fun _ => none) True
variable {D w B}
theorem across_le_one {img E} (h : ∀ a x s t, E a x s t ≤ 1) : across D img E ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ (h _ _ _)
theorem across_le {img E E'} {k e : ℝ≥0∞} {f : Rho × Mat → ℝ≥0∞} (h : ∀ a x s t, E a x s t ≤ k * E' a x s t + e + f a) :
    across D img E ≤ k * across D img E' + e + mean (unif _) f := by
  refine (mean_mono _ fun a _ => mean_mono _ fun x _ => mean_mono _ fun s _ => mean_mono _ fun t _ => h a x s t).trans (le_of_eq ?_)
  simp only [across, mean_add, mean_mul, mean_const]

theorem nine_unif (hE : EndStep) (hρ : Fit ρ κ) : (nine D w B κ fun _ _ => unif _).toReal ≤
    flip ρ w * (boxFactor ρ κ * (World.rom.stmsis65 (toTarget D B) + stopTerm ρ)) := by
  refine le_trans (le_of_eq ?_) (hE ρ κ hρ D w B)
  simp only [nine, across, Pr, law_draw_true, law_and]

theorem ends_arith {b e key stop δ y X R U N : ℝ} (hb : 1 ≤ b) (he : 1 ≤ e) (hk : 0 ≤ key) (hs : 0 ≤ stop) (hδ : 0 ≤ δ)
    (hX : X ≤ b * R + b * stop) (hR : R ≤ e * (key + e * U)) (hU : U ≤ b * N + stop + δ) (hN : N ≤ b * y) :
    X ≤ b ^ 3 * e ^ 2 * (key + stop + (δ + stop + y)) := by
  have b2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have e2 : 1 ≤ e ^ 2 := one_le_pow₀ he
  have h1 : U ≤ b ^ 2 * (δ + stop + y) := by nlinarith [mul_le_mul_of_nonneg_left hN (zero_le_one.trans hb)]
  have h2 : R ≤ b ^ 2 * e ^ 2 * (key + (δ + stop + y)) := by
    have : e ≤ b ^ 2 * e ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans e2), mul_le_mul_of_nonneg_right this hk]
  have h3 : stop ≤ b ^ 2 * e ^ 2 * stop := le_mul_of_one_le_left hs (one_le_mul_of_one_le_of_one_le b2 e2)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h3) (zero_le_one.trans hb)]

/-- An early game that lies near Game 9 in both orders, and whose images a decision problem of advantage key tells apart. -/
theorem nine_le (hE : EndStep) (hρ : Fit ρ κ) {E : Rho × Mat → Pair → ρ.Samples → Vec 6 Fq → ℝ} {e key : ℝ}
    (h0 : ∀ a x s t, 0 ≤ E a x s t) (h1 : ∀ a x s t, E a x s t ≤ 1)
    (hS : ∀ a x s t, Good ρ κ a.2 → let late := odds (ideal w a x t (B (a, s))) fun _ => none
      late ≤ boxFactor ρ κ * (E a x s t + stopTerm ρ) ∧ E a x s t ≤ boxFactor ρ κ * late + stopTerm ρ)
    (he : 1 ≤ e) (he' : e ≤ exp (2816 / 2 ^ 111)) (hk : 0 ≤ key)
    (hK : (across D trueImage fun a x s t => .ofReal (E a x s t)).toReal ≤
      e * (key + e * (across D (fun _ _ => unif _) fun a x s t => .ofReal (E a x s t)).toReal)) :
    (nine D w B κ trueImage).toReal ≤ exp (endLoss κ ρ) *
      (key + stopTerm ρ + (κ.δ + stopTerm ρ + flip ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm ρ))) := by
  have hb := one_le_box hρ; have hf := one_le_flip w hρ; have hs := stop_nonneg (ρ := ρ); have hδ := hρ.smoothing.2.2.2.2.1
  have ht : 0 ≤ World.rom.stmsis65 (toTarget D B) := Env.pr_nonneg ..
  have end' := nine_unif (D := D) (w := w) (B := B) hE hρ
  have fin (img) : (across D img fun a x s t => .ofReal (E a x s t)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (across_le_one fun a x s t => ENNReal.ofReal_le_one.2 (h1 a x s t))
  have fin' (img) : nine D w B κ img ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (across_le_one fun a x s t => mul_le_one' (ind_le_one _) (law_le_one ..))
  have hb0 := zero_le_one.trans hb
  have hX : nine D w B κ trueImage ≤ .ofReal (boxFactor ρ κ) * (across D trueImage fun a x s t => .ofReal (E a x s t)) +
      .ofReal (boxFactor ρ κ * stopTerm ρ) := by
    refine (across_le (f := fun _ => 0) fun a x s t => ?_).trans (by rw [mean_const, add_zero])
    by_cases ha : Good ρ κ a.2
    · rw [ind_pos ha, one_mul, add_zero, ← ofReal_odds, ← ENNReal.ofReal_mul hb0,
        ← ENNReal.ofReal_add (mul_nonneg hb0 (h0 ..)) (mul_nonneg hb0 hs), ← mul_add]
      exact ENNReal.ofReal_le_ofReal (hS a x s t ha).1
    · rw [ind_neg ha, zero_mul]; exact zero_le
  have hU : (across D (fun _ _ => unif _) fun a x s t => .ofReal (E a x s t)) ≤
      .ofReal (boxFactor ρ κ) * nine D w B κ (fun _ _ => unif _) + .ofReal (stopTerm ρ + κ.δ) := by
    rw [ENNReal.ofReal_add hs hδ, ← add_assoc]
    refine (across_le fun a x s t => ?_).trans (add_le_add le_rfl (few_bad hρ))
    by_cases ha : Good ρ κ a.2
    · rw [ind_pos ha, one_mul, ← ofReal_odds, ← ENNReal.ofReal_mul hb0, ← ENNReal.ofReal_add (mul_nonneg hb0 (odds_nonneg ..)) hs]
      exact (ENNReal.ofReal_le_ofReal (hS a x s t ha).2).trans le_self_add
    · rw [ind_pos ha]; exact (ENNReal.ofReal_le_one.2 (h1 ..)).trans le_add_self
  replace hX := toReal_le_mul_add (fin _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hX
  replace hU := toReal_le_mul_add (fin' _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal hb0, ENNReal.toReal_ofReal (by positivity)] at hX hU
  have hy : 0 ≤ flip ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm ρ) := by positivity
  refine (ends_arith hb he hk hs hδ hX hK (hU.trans_eq (add_assoc ..).symm) (end'.trans_eq (mul_left_comm ..))).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : 0 ≤ ρ.Qa * (κ.e1 - 1) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (one_le_e1 hρ))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans he) he' 2) (by positivity)).trans ?_
  rw [boxFactor, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, endLoss]
  exact exp_le_exp.2 (by push_cast; nlinarith)

theorem onCopy_le_one (A : Mat) (x φ : Centre) (p : Box.Player ρ Prop) (T) : onCopy A x φ p T ≤ 1 := by
  have _ (n a) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
  have : IsProbabilityMeasure standard := by unfold standard; infer_instance
  have : IsProbabilityMeasure (tapes ρ) := by unfold tapes; infer_instance
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ((lintegral_mono fun _ => law_le_one ..).trans ?_)
  simp

theorem nine_grid (hS : Slots) (hM : Embedding) (hE : EndStep) (hρ : Fit ρ κ) (hs : ¬ ρ.stock) :
    (nine D w B κ trueImage).toReal ≤ exp (endLoss κ ρ) *
      (keyTerm D w B + stopTerm ρ + (κ.δ + stopTerm ρ + flip ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm ρ))) :=
  nine_le hE hρ (E := fun a x s t => onCopy a.2 (real x) (fraction x) (Sim.wins w a t (B (a, s))) fun _ => none)
    (fun _ _ _ _ => ENNReal.toReal_nonneg) (fun _ _ _ _ => onCopy_le_one ..)
    (fun a x s t ha => hS ρ κ hρ a.2 ha _ _ _ _ _ (.tail _ (.head _))) (one_le_exp (by positivity)) le_rfl
    (by rw [keyTerm, if_neg hs]; exact abs_nonneg _) (hM ρ κ hρ hs D w B).1

theorem whole_smul (k : Pair) : whole ((1024 : ℤ) • k) = k := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [whole]
theorem knows_stock (h1 : ρ.υ1 = 0) (h2 : ρ.υ2 = 0) (k : Pair) : knows ρ ((1024 : ℤ) • k) = own ρ 0 0 := by
  have : fraction ((1024 : ℤ) • k) = 0 := by
    rw [fraction, whole_smul]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [real, cast]
  rw [knows, this]
  simp [own, turn, h1, h2]

theorem nine_stock (hS : Slots) (hE : EndStep) (hρ : Fit ρ κ) (hs : ρ.stock) :
    (nine D w B κ trueImage).toReal ≤ exp (endLoss κ ρ) *
      (keyTerm D w B + stopTerm ρ + (κ.δ + stopTerm ρ + flip ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm ρ))) := by
  have hp := hρ.pieces.2.2.2.2.2
  rw [if_pos hs] at hp
  refine nine_le hE hρ (E := fun a x s t => odds (Box.run true (knows ρ x) a.2 (Sim.wins w a t (B (a, s)))) fun _ => none)
    (fun _ _ _ _ => ENNReal.toReal_nonneg) (fun _ _ _ _ => odds_le_one ..)
    (fun a x s t ha => hS ρ κ hρ a.2 ha _ _ _ _ _ (.head _)) le_rfl (one_le_exp (by positivity))
    (by rw [keyTerm, if_pos hs]; exact abs_nonneg _) ?_
  rw [one_mul, one_mul, keyTerm, if_pos hs, ← sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  simp only [across, trueImage, piece, if_pos hs, mean_map', mean_pure', ofReal_odds, whole_smul, knows_stock hp.2.2.1 hp.2.2.2.1, mean_const]
  refine Eq.symm (congrArg₂ (· - ·) ((World.rom_pr _).trans (congrArg ENNReal.toReal ?_))
    ((World.rom_pr _).trans (congrArg ENNReal.toReal ?_)))
  · exact (law_draw_true ..).trans (congrArg _ (funext fun a => (law_draw_true ..).trans
      (congrArg _ (funext fun k => law_draw_true ..))))
  · exact (law_draw_true ..).trans (congrArg _ (funext fun a => (law_draw_true ..).trans
      ((congrArg _ (funext fun k => law_draw_true ..)).trans (mean_comm ..))))
end RimeCapped.Outer
