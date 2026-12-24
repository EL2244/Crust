import Pingo.Game.Ramp.Sides
import JointTest.Proof.Ends
/-! A key on a ramp: key-only forgery is bounded by MLWE with a rounded secret and SelfTargetMSIS. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset MeasureTheory Common Common.Gauss Pingo.Ramp JointTest Coin
open scoped ENNReal
variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ} {U : Finset (Fin ρ.N)} {α : Type}

/-- The chance that a program accepts. -/
def chance (p : Common.P Prop) : ℝ≥0∞ := Common.law p (fun _ => none) True
theorem chance_le (p : Common.P Prop) : chance p ≤ 1 := PMF.coe_le_one ..
theorem ofReal_pr (p : Common.P Prop) : .ofReal (Pr p) = chance p := ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)
theorem chance_sample (l : PMF α) (f : α → Common.P Prop) : chance (sample l >>= f) = mean l fun x => chance (f x) := PMF.bind_apply ..
theorem rounded_eq (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 6 Fq)) (A f b) : K.rounded U a D A f b =
    mean (K.lift U a f) fun o => mean (unif Rho) fun r => chance (D o.1 (r, A) (b + image A o.2)) := by
  rw [rounded, ofReal_pr, chance_sample, mean_comm]
  exact congrArg _ (funext fun r => chance_sample ..)
theorem exp_le : Real.exp (2⁻¹ ^ 209) ≤ 1 + 2⁻¹ ^ 202 :=
  (Real.exp_bound' (n := 1) (by positivity) (by norm_num) one_pos).trans (by norm_num)
theorem toReal_le {x y : ℝ≥0∞} (h : x ≤ .ofReal (Real.exp (2⁻¹ ^ 209)) * y) (hy : y ≤ 1) : x.toReal ≤ (1 + 2⁻¹ ^ 202) * y.toReal := by
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hy)) h).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right exp_le ENNReal.toReal_nonneg

/-- The real run of the distinguisher covers the game, and the solver covers its uniform run. -/
theorem sides (shape : Shape) (row : ρ ∈ rows) (keep : K.Keeps ρ a) (hU : #U = ρ.f)
    (B : K.Draw ρ × Pair → KeyOnly.Public → Common.P (Bytes × Sig)) :
    let shown := (K.deal ρ shape).map fun d => (K.seen U d.1, d.2); let D := K.rounded U a (accepting B)
    keyOnly shown B ≤ (1 + 2⁻¹ ^ 202) * Ladder.realR a.1 a.2 D ∧
      Ladder.uniformR a.1 a.2 D ≤ (1 + 2⁻¹ ^ 202) * World.rom.stmsis65 (solving (shown.map (·.1)) B) := by
  intro shown D
  have pull (t : Mat → Pair → PMF (Vec 6 Fq)) : chance (do
      let x ← sample (unif (Rho × Mat)); let d ← sample shown; accepting B d.1 x (← sample (t x.2 d.2))) = mean shown fun d =>
      mean (unif Mat) fun A => mean (t A d.2) fun b => mean (unif Rho) fun r => chance (accepting B d.1 (r, A) b) := by
    rw [chance_sample, mean_unif_prod, mean_comm, mean_comm shown]
    refine congrArg _ (funext fun A => ?_)
    simp only [mean_comm _ (unif Rho)]
    exact congrArg _ (funext fun r => (chance_sample ..).trans (congrArg _ (funext fun d => chance_sample ..)))
  have one (Φ : K.Draw ρ × Pair → Pair → ℝ≥0∞) (h : ∀ o s, Φ o s ≤ 1) : ∫⁻ e, mean (K.lift U a (Ladder.fraction e))
      (fun o => Φ o.1 (Ladder.rounded e + o.2)) ∂(normal 5 a.1).prod (normal 6 a.2) ≤ 1 :=
    (lintegral_mono fun e => mean_le_one _ fun _ => h _ _).trans (by simp)
  constructor
  · let Φ (o : K.Draw ρ × Pair) (s : Pair) := mean (unif Mat) fun A => mean (unif Rho) fun r => chance (accepting B o (r, A) (image A s))
    have h := toReal_le (both shape row keep hU Φ).1 (one Φ fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => chance_le _)
    refine le_of_eq_of_le (congrArg ENNReal.toReal ?_) (h.trans_eq (congrArg _ (congrArg ENNReal.toReal (lintegral_congr fun e => ?_))))
    · refine Eq.trans ?_ ((pull fun A s => pure (image A s)).trans (by simp only [mean_pure']; rfl))
      refine (chance_sample ..).trans (Eq.trans ?_ (chance_sample ..).symm)
      refine congrArg _ (funext fun x => (chance_sample ..).trans (Eq.trans ?_ (chance_sample ..).symm))
      exact congrArg _ (funext fun d => ((chance_sample _ (accepting B d.1 x)).trans (mean_pure' ..)).symm)
    · refine (mean_comm ..).trans (congrArg _ (funext fun A => ?_))
      rw [mean_pure']
      exact (congrArg _ (funext fun o => by rw [Ladder.image_add]; rfl)).trans (rounded_eq _ A _ _).symm
  · let Φ (o : K.Draw ρ × Pair) (_ : Pair) := mean (unif Mat) fun A => mean (unif (Vec 6 Fq)) fun b =>
      mean (unif Rho) fun r => chance (accepting B o (r, A) b)
    have h := toReal_le (both shape row keep hU Φ).2
      (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => chance_le _)
    have e := (Proof.ends _ B).1 shown
    have e' : decides shown (accepting B) = keyOnly shown B - (mean shown fun d => Φ d.1 d.2).toReal :=
      congrArg (fun x : ℝ≥0∞ => keyOnly shown B - x.toReal) (pull fun _ _ => unif _)
    refine le_of_eq_of_le (congrArg ENNReal.toReal (lintegral_congr fun e => ?_))
      (h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    simp only [D, Φ]
    rw [mean_comm (K.lift U a _)]
    refine congrArg _ (funext fun A => ?_)
    rw [mean_congr _ fun b _ => rounded_eq _ A _ b, mean_comm]
    exact congrArg _ (funext fun o => mean_unif_equiv (Equiv.addRight (image A o.2))
      fun b => mean (unif Rho) fun r => chance (accepting B o.1 (r, A) b))
theorem measurable_rounded (keep : K.Keeps ρ a) (D A b) : Measurable (K.rounded U a D A · b) := by
  simp only [rounded_eq]; exact measurable_lift keep _
theorem rounded_le (D A f b) : K.rounded U a D A f b ≤ 1 := (ofReal_pr _).trans_le (chance_le _)

theorem rampKey : RampKey := by
  intro ρ h tw K shape C a row keep
  have size := Coin.Proof.rowSizes.2 ρ row
  refine ⟨fun few => exists_superset_card_eq few ?_, fun U hC hU => ⟨proper shape row keep hC hU, fun B => ?_⟩⟩
  · have := size.corrupt; rw [Fintype.card_fin]; omega
  intro shown D
  obtain ⟨h1, h2⟩ := sides shape row keep hU B
  refine ⟨h1.trans ?_, measurable_rounded keep _, rounded_le _⟩
  have m : Ladder.realR a.1 a.2 D - Ladder.uniformR a.1 a.2 D ≤ mlweR a.1 a.2 D := le_abs_self _
  have m0 : 0 ≤ mlweR a.1 a.2 D := abs_nonneg _
  have s0 : 0 ≤ World.rom.stmsis65 (solving (shown.map (·.1)) B) := ENNReal.toReal_nonneg
  change _ * Ladder.realR a.1 a.2 D ≤ _
  change Ladder.uniformR a.1 a.2 D ≤ _ * World.rom.stmsis65 (solving (shown.map (·.1)) B) at h2
  generalize World.rom.stmsis65 (solving (shown.map (·.1)) B) = s at *
  generalize mlweR a.1 a.2 D = x at *
  norm_num at h2 ⊢
  linarith

theorem unforgeableRamp_of (u : ToKeyOnly) (r : RampRows) : UnforgeableRamp := by
  intro ρ h tw shape C U a some R Z t α α' N L K row ramp hC hU fit a1 a2 a3 a4 rate Γ A hN h2 h12 h2' h28 hL hZ ht hl htl B
  have pos : (K.deal ρ shape).toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨proper, key⟩ := (rampKey ρ h tw K shape C a row ((r.1 ρ row ramp).2.2.1 a a1 a2 a3 a4)).2 U hC hU
  have := u Γ C (K.handed shape U C) some (K.deal ρ shape) (AllPass ρ) R Z t α α' A N L
    (proper fit ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)) rate hN h2 h12 h2' h28 hL hZ ht hl htl _ (key B).1
  rwa [PMF.map_comp] at this
end Pingo.Game.Ramp
