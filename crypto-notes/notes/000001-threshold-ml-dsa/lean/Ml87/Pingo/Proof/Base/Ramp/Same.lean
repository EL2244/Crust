import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Common.Tools.RingSlots
import Ml87.Glaze.Game.Proof.ContinuousRound
import Ml87.Pingo.Proof.Base.Game.Ramp
import Ml87.Pingo.Statement.Base.Embeds
-- A copy of `Pingo.Ramp.Proof.Same`, cut to what is used here.
/-! Two ways to hold a real modulo `q` give one problem. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Classical Finset MeasureTheory ProbabilityTheory Common Common.Gauss JointTest Game.Ramp
open Glaze.Game (continuousMlwe noisy)
open Glaze.Game.NormalForm (measurable_noisy)
open scoped ENNReal
variable {n : ℕ}

section Means
variable {β X : Type} [MeasurableSpace X] (p : PMF β) {F : X → β → ℝ≥0∞}
theorem mean_support (g : β → ℝ≥0∞) : mean p g = ∑' b : p.support, p b * g b :=
  (tsum_subtype_eq_of_support_subset (f := fun b => p b * g b) fun _ h => left_ne_zero_of_mul h).symm
theorem measurable_mean (h : ∀ b, Measurable (F · b)) : Measurable fun x => mean p (F x) := by
  have := p.support_countable.to_subtype
  simp only [mean_support]; exact Measurable.tsum fun b => (h b).const_mul _
theorem lintegral_mean_comm (μ : Measure X) (h : ∀ b, Measurable (F · b)) :
    ∫⁻ x, mean p (F x) ∂μ = mean p fun b => ∫⁻ x, F x b ∂μ := by
  have := p.support_countable.to_subtype
  simp only [mean_support]
  rw [lintegral_tsum fun b : p.support => ((h b).const_mul _).aemeasurable]
  exact tsum_congr fun b => lintegral_const_mul _ (h b)
end Means

theorem fract_shift {m : ℕ} [NeZero m] (c : ZMod m) (r : ℤ) (e : ℝ) :
    Int.fract (((c + r).val + (e - r)) / m) = Int.fract ((c.val + e) / m) := by
  obtain ⟨z, hz⟩ : (m : ℤ) ∣ ((c + r).val : ℤ) - r - c.val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)
  refine Int.fract_eq_fract.2 ⟨z, ?_⟩
  have hz := congrArg (Int.cast (R := ℝ)) hz
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hz
  rw [← sub_div, div_eq_iff (NeZero.ne _)]
  linarith
theorem noisy_round (c : Common.Vec n Fq) (e : Common.Vec n ℝ) :
    noisy (c + modq fun i => round (e i)) (fun i => e i - round (e i)) = noisy c e :=
  funext fun i => by simp only [noisy, Pi.add_apply, modq, fract_shift]

theorem sameProblem : SameProblem := by
  intro V _ _ a read D m
  have p (n a) : IsProbabilityMeasure (Common.normal n a) := by unfold Common.normal; infer_instance
  let G (M : Square × Mat) (y : RealPair) := mean (read y) fun v => chance (D M v)
  have mG (M) : Measurable (G M) := JointTest.Proof.measurable_mean m fun _ => measurable_const
  have mN (b : Common.Vec 7 Fq × Common.Vec 8 Fq) : Measurable fun e : RealPair => (noisy b.1 e.1, noisy b.2 e.2) :=
    ((measurable_noisy _).comp measurable_fst).prodMk ((measurable_noisy _).comp measurable_snd)
  have r (M f b) : reading World.rom.env read D M f b = G M (noisy b.1 f.1, noisy b.2 f.2) :=
    (congrArg _ (World.rom_pr _)).trans ((ofReal_pr _).trans (chance_sample ..))
  refine congrArg (|·|) (congrArg₂ (·.toReal - ·.toReal) ((chance_sample ..).trans ?_) ((chance_sample ..).trans ?_))
  · simp only [r, noisy_round]
    refine Eq.trans (congrArg _ (funext fun M => ?_)) (lintegral_mean_comm _ _ fun M =>
      measurable_mean _ fun x => (mG M).comp (mN (M.1.app x, M.2.app x))).symm
    refine (chance_sample ..).trans (Eq.trans (congrArg _ (funext fun x => ?_))
      (lintegral_mean_comm _ _ fun x => (mG M).comp (mN (M.1.app x, M.2.app x))).symm)
    exact (chance_sample ..).trans (JointTest.Proof.mean_mix _ (fun v => (m v).comp (mN (M.1.app x, M.2.app x))) _)
  · simp only [r, noisy_round]
    refine Eq.trans (congrArg _ (funext fun M => ?_)) (lintegral_mean_comm _ _ fun M =>
      measurable_mean _ fun u => (mG M).comp (mN u)).symm
    refine (chance_sample ..).trans (Eq.trans (congrArg _ (funext fun u => ?_)) (lintegral_mean_comm _ _ fun u => (mG M).comp (mN u)).symm)
    exact (chance_sample ..).trans (JointTest.Proof.mean_mix _ (fun v => (m v).comp (mN u)) _)
end Pingo.Ramp.Proof
