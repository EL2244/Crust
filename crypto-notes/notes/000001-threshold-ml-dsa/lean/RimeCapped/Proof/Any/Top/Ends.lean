import RimeCapped.Proof.Any.Top.Draws
import RimeCapped.Proof.Top.Ends
import RimeCapped.Proof.Early.Cells
/-! # Any signer set: from Game 9′ of proofs/rime-capped-any.md to MLWE and SelfTargetMSIS -/
noncomputable section
namespace RimeCapped.Any.Outer
open Classical Finset Function MeasureTheory Real Common Row RimeCapped.Outer
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} (D : Draws G) (w : Win) (B : Core.Caller G)

theorem slack_nonneg (hG : Fit G κ ℓ) : 0 ≤ holders G * G.ρ.Qa * (κ.e1 - 1) := by
  have := sub_nonneg.2 (one_le_e1 hG.row.1)
  positivity
theorem one_le_box (hG : Fit G κ ℓ) : 1 ≤ boxFactor κ G := by
  have := sub_nonneg.2 (one_le_e1 hG.row.1)
  exact one_le_exp (by positivity)
theorem stop_nonneg : 0 ≤ stopTerm G := by unfold stopTerm; positivity

/-- The mean of a value over matrix, key, samples and image, where img gives the law of the image. -/
def across (img : Mat → Pair → PMF (Vec 6 Fq)) (E : Rho × Mat → Key G → Checks G → Vec 6 Fq → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean D.mixed fun k => mean D.checks fun s => mean (img a.2 (k.piece G.C)) (E a k s)
/-- The true image. -/
def trueImage (A : Mat) (x : Pair) : PMF (Vec 6 Fq) := pure (image A (nearest x))
/-- Game 9′ on good matrices. -/
def nine (κ : Choice) (img : Mat → Pair → PMF (Vec 6 Fq)) : ℝ≥0∞ :=
  across D img fun a k s t => ind (Good G.ρ κ a.2) * law (ideal w a k t (B (a, k.shown, s))) (fun _ => none) True
variable {D w B}
theorem across_le_one {img E} (h : ∀ a x s t, E a x s t ≤ 1) : across D img E ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ (h _ _ _)
theorem across_le {img E E'} {k e : ℝ≥0∞} {f : Rho × Mat → ℝ≥0∞} (h : ∀ a x s t, E a x s t ≤ k * E' a x s t + e + f a) :
    across D img E ≤ k * across D img E' + e + mean (unif _) f := by
  refine (mean_mono _ fun a _ => mean_mono _ fun x _ => mean_mono _ fun s _ => mean_mono _ fun t _ => h a x s t).trans (le_of_eq ?_)
  simp only [across, mean_add, mean_mul, mean_const]
theorem nine_ne_top (img) : nine D w B κ img ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (across_le_one fun _ _ _ _ => mul_le_one' (ind_le_one _) (law_le_one ..))

theorem nine_unif (hE : EndStep) (hG : Fit G κ ℓ) : (nine D w B κ fun _ _ => unif _).toReal ≤
    flip G.ρ w * (boxFactor κ G * (World.rom.stmsis65 (toTarget D B) + stopTerm G)) := by
  refine le_trans (le_of_eq ?_) (hE G κ ℓ hG D w B)
  simp only [nine, across, Pr, law_draw_true, law_and]

/-- An early game that lies near Game 9′ in both orders, and whose images a decision problem of advantage key tells apart. -/
theorem nine_le (hE : EndStep) (hG : Fit G κ ℓ) {E : Rho × Mat → Key G → Checks G → Vec 6 Fq → ℝ} {e key : ℝ}
    (h0 : ∀ a x s t, 0 ≤ E a x s t) (h1 : ∀ a x s t, E a x s t ≤ 1)
    (hS : ∀ a k s t, Good G.ρ κ a.2 → let late := odds (ideal w a k t (B (a, k.shown, s))) fun _ => none
      late ≤ boxFactor κ G * (E a k s t + stopTerm G) ∧ E a k s t ≤ boxFactor κ G * late + stopTerm G)
    (he : 1 ≤ e) (he' : e ≤ exp (2816 / 2 ^ 111)) (hk : 0 ≤ key)
    (hK : (across D trueImage fun a x s t => .ofReal (E a x s t)).toReal ≤
      e * (key + e * (across D (fun _ _ => unif _) fun a x s t => .ofReal (E a x s t)).toReal)) :
    sumFactor κ G * (nine D w B κ trueImage).toReal ≤ exp (endLoss κ G) *
      (key + stopTerm G + (κ.δ + stopTerm G + flip G.ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm G))) := by
  have hb := one_le_box hG; have hf := one_le_flip w hG.row.1; have hs := stop_nonneg (G := G); have hδ := hG.row.1.smoothing.2.2.2.2.1
  have ht : 0 ≤ World.rom.stmsis65 (toTarget D B) := Env.pr_nonneg ..
  have end' := nine_unif (D := D) (w := w) (B := B) hE hG
  have fin (img) : (across D img fun a x s t => .ofReal (E a x s t)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (across_le_one fun a x s t => ENNReal.ofReal_le_one.2 (h1 a x s t))
  have hb0 := zero_le_one.trans hb
  have hX : nine D w B κ trueImage ≤ .ofReal (boxFactor κ G) * (across D trueImage fun a x s t => .ofReal (E a x s t)) +
      .ofReal (boxFactor κ G * stopTerm G) := by
    refine (across_le (f := fun _ => 0) fun a x s t => ?_).trans (by rw [mean_const, add_zero])
    by_cases ha : Good G.ρ κ a.2
    · rw [ind_pos ha, one_mul, add_zero, ← ofReal_odds, ← ENNReal.ofReal_mul hb0,
        ← ENNReal.ofReal_add (mul_nonneg hb0 (h0 ..)) (mul_nonneg hb0 hs), ← mul_add]
      exact ENNReal.ofReal_le_ofReal (hS a x s t ha).1
    · rw [ind_neg ha, zero_mul]; exact zero_le
  have hU : (across D (fun _ _ => unif _) fun a x s t => .ofReal (E a x s t)) ≤
      .ofReal (boxFactor κ G) * nine D w B κ (fun _ _ => unif _) + .ofReal (stopTerm G + κ.δ) := by
    rw [ENNReal.ofReal_add hs hδ, ← add_assoc]
    refine (across_le fun a x s t => ?_).trans (add_le_add le_rfl (few_bad hG.row.1))
    by_cases ha : Good G.ρ κ a.2
    · rw [ind_pos ha, one_mul, ← ofReal_odds, ← ENNReal.ofReal_mul hb0, ← ENNReal.ofReal_add (mul_nonneg hb0 (odds_nonneg ..)) hs]
      exact (ENNReal.ofReal_le_ofReal (hS a x s t ha).2).trans le_self_add
    · rw [ind_pos ha]; exact (ENNReal.ofReal_le_one.2 (h1 ..)).trans le_add_self
  replace hX := toReal_le_mul_add (fin _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hX
  replace hU := toReal_le_mul_add (nine_ne_top _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal hb0, ENNReal.toReal_ofReal (by positivity)] at hX hU
  have hy : 0 ≤ flip G.ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm G) := by positivity
  refine (mul_le_mul_of_nonneg_left (ends_arith hb he hk hs hδ hX hK (hU.trans_eq (add_assoc ..).symm) (end'.trans_eq (mul_left_comm ..)))
    (exp_pos _).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := slack_nonneg hG
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans he) he' 2) (by positivity))
    (exp_pos _).le).trans ?_
  rw [boxFactor, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, endLoss]
  exact exp_le_exp.2 (by push_cast; nlinarith)

theorem onCopy_le_one (A : Mat) (x φ : Centre) (p : Box.Player G Prop) (T) : onCopy A x φ p T ≤ 1 := by
  have _ (n a) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
  have : IsProbabilityMeasure standard := by unfold standard; infer_instance
  have : IsProbabilityMeasure (RimeCapped.tapes G.ρ) := by unfold RimeCapped.tapes; infer_instance
  have : IsProbabilityMeasure (tapes G) := by unfold tapes; infer_instance
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ((lintegral_mono fun _ => law_le_one ..).trans ?_)
  simp

theorem nine_grid (hS : Slots) (hM : Embedding) (hE : EndStep) (hG : Fit G κ ℓ) (hs : ¬ G.stock) :
    sumFactor κ G * (nine D w B κ trueImage).toReal ≤ exp (endLoss κ G) *
      (keyTerm D w B + stopTerm G + (κ.δ + stopTerm G + flip G.ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm G))) :=
  nine_le hE hG (E := fun a k s t =>
      onCopy a.2 (real (k.piece G.C)) (near (k.piece G.C)) (Sim.wins w a k.shown t (B (a, k.shown, s))) fun _ => none)
    (fun _ _ _ _ => ENNReal.toReal_nonneg) (fun _ _ _ _ => onCopy_le_one ..)
    (fun a x s t ha => hS G κ ℓ hG a.2 ha _ _ _ _ _ (.tail _ (.head _))) (one_le_exp (by positivity)) le_rfl
    (by rw [keyTerm, if_neg hs]; exact abs_nonneg _) (hM G κ ℓ hG hs D w B).1

theorem nearest_smul (k : Pair) : nearest ((1024 : ℤ) • k) = k := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [nearest, whole] <;> omega
theorem knows_stock (h1 : G.ρ.υ1 = 0) (h2 : G.ρ.υ2 = 0) (k : Pair) : knows G ((1024 : ℤ) • k) = own G 0 0 := by
  have : near ((1024 : ℤ) • k) = 0 := by
    rw [near, nearest_smul]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [real, cast]
  rw [knows, this]
  simp [own, turn, h1, h2]
theorem mean_indep_again {ι β : Type} [Fintype ι] [i : DecidableEq ι] (P : ι → PMF β) (j : ι) (g : (ι → β) → ℝ≥0∞) :
    mean (indep P) g = mean (P j) fun b => mean (indep P) fun s => g (update s j b) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  simpa only [update_eq_self] using mean_indep_update P j (P j) g
/-- With no groups, the hidden piece is independent of the shown key. -/
theorem mean_mixed (h : G.sizes = ∅) (F : Pair → Key G → ℝ≥0∞) :
    mean D.mixed (fun k => F (k.piece G.C) k.shown) = mean (exactPiece G) fun x => mean D.mixed fun k => F x k.shown := by
  have : IsEmpty (Group G) := ⟨fun X => by simpa [h] using X.2⟩
  have e' (x : PieceSet G → Pair) (y ξ) : (Key.of (update x G.C y) ξ).shown = (Key.of x ξ).shown := by
    simp only [Key.shown, Key.of, update_idem]; congr 1; exact Subsingleton.elim ..
  simp only [Draws.mixed, keys, mean_bind', mean_pure']
  rw [mean_indep_again _ G.C, if_pos rfl]
  simp only [e']
  simp only [Key.of, update_self]

theorem law_toStock (a t) : law (toStock D w B a t) (fun _ => none) True = mean D.mixed fun k => mean D.checks fun s =>
    law (Box.run true (own G 0 0) a.2 (Sim.wins w a k.shown t (B (a, k.shown, s)))) (fun _ => none) True :=
  (law_draw_true D.mixed _ _).trans (congrArg _ (funext fun _ => law_draw_true D.checks _ _))
theorem nine_stock (hS : Slots) (hE : EndStep) (hG : Fit G κ ℓ) (hs : G.stock) :
    sumFactor κ G * (nine D w B κ trueImage).toReal ≤ exp (endLoss κ G) *
      (keyTerm D w B + stopTerm G + (κ.δ + stopTerm G + flip G.ρ w * (World.rom.stmsis65 (toTarget D B) + stopTerm G))) := by
  have hp := hG.pieces
  rw [if_pos hs] at hp
  refine nine_le hE hG (E := fun a k s t =>
      odds (Box.run true (knows G (k.piece G.C)) a.2 (Sim.wins w a k.shown t (B (a, k.shown, s)))) fun _ => none)
    (fun _ _ _ _ => ENNReal.toReal_nonneg) (fun _ _ _ _ => odds_le_one ..)
    (fun a x s t ha => hS G κ ℓ hG a.2 ha _ _ _ _ _ (.head _)) le_rfl (one_le_exp (by positivity))
    (by rw [keyTerm, if_pos hs]; exact abs_nonneg _) ?_
  rw [one_mul, one_mul, keyTerm, if_pos hs, ← sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  have e (img : Mat → Pair → PMF (Vec 6 Fq)) : (across D img fun a k s t => .ofReal
      (odds (Box.run true (knows G (k.piece G.C)) a.2 (Sim.wins w a k.shown t (B (a, k.shown, s)))) fun _ => none)) =
      mean (unif (Rho × Mat)) fun a => mean Stock.key fun x => mean (img a.2 ((1024 : ℤ) • x)) fun t =>
        law (toStock D w B a t) (fun _ => none) True := by
    unfold across
    refine congrArg (mean _) (funext fun a => (mean_mixed hp.2.2.2.1 fun x k => mean D.checks fun s => mean (img a.2 x) fun t => .ofReal
      (odds (Box.run true (knows G x) a.2 (Sim.wins w a k t (B (a, k, s)))) fun _ => none)).trans ?_)
    simp only [exactPiece, if_pos hs, mean_map', ofReal_odds, knows_stock hp.2.2.2.2.1 hp.2.2.2.2.2.1]
    simp only [law_toStock, mean_comm D.checks (img _ _), mean_comm D.mixed (img _ _)]
  rw [e, e]
  simp only [trueImage, mean_pure', nearest_smul, mean_const]
  refine Eq.symm (congrArg₂ (· - ·) ((World.rom_pr _).trans (congrArg ENNReal.toReal ?_))
    ((World.rom_pr _).trans (congrArg ENNReal.toReal ?_)))
  all_goals exact (law_draw_true ..).trans (congrArg _ (funext fun a => law_draw_true ..))
end RimeCapped.Any.Outer
