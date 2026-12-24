import Gyre.Engine.Main
/-! # The common game with a random hash, at free caps

`Scheme.AtRandomHash` takes its caps from the number of processes, so it pays each term for every process as if each opened a key. Here the caps on
key generations and on opened attempts are free, as in `Scheme.AtEachHash`. -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Common.Threshold Classical MeasureTheory

/-- With `H` and `G` random oracles, the chance of a win within the caps is at most the mean of the bound over all tables of `H`. -/
def AtRandomCapped : Prop := ∀ (p : Setup) E (A : Forger p E) (NG N qG a L : ℕ), p.Ok → Bounded E A qG a → 6 ≤ L →
  ENNReal.ofReal ((Env.random (Oracle.law p)).Pr (capped E NG N A)) ≤
    letI : MeasurableSpace Out := ⊤
    ∫⁻ H, .ofReal (bound E H A NG N qG a L) ∂Measure.infinitePi fun _ : Bytes => (unif Out).toMeasure
theorem atRandomCapped : AtRandomCapped := fun p E A NG N qG a L hp hb hL => by
  letI : MeasurableSpace Out := ⊤
  haveI : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have e₁ : (Env.random (Oracle.law p)).Pr (capped E NG N A) =
      (Env.random fun _ : Bytes => unif Out).Pr (aside (fun _ => unif (Ext Fq)) (capped E NG N A)) := by
    refine Eq.trans ?_ (Ladder.pr_aside (fun _ : HashIn p => unif (Ext Fq)) _)
    exact congrArg (fun ν => (Env.random ν).Pr _) (funext fun x => by cases x <;> rfl)
  rw [e₁, Env.ofReal_pr, Env.law_random, Witness.lazy_eq_lintegral]
  refine lintegral_mono fun H => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (Main.atEachHash p E H A NG N qG a L hp hb hL).1)
  rw [chanceAt, Env.ofReal_pr, Env.law_fixed]
  rfl
end Gyre.Engine.Scheme
