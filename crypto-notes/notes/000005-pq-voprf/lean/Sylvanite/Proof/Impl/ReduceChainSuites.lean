import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceChainPrices
import Sylvanite.Proof.Impl.ReduceGuessSuites
import Sylvanite.Proof.Impl.ReduceForgerStepsSuites
import Sylvanite.Proof.Impl.ReduceVictimStepsSuites
import Sylvanite.Proof.Impl.ReduceBaseSuites
import Sylvanite.Proof.Math.Final.FinalSuites
/-! The parts of the chain for every suite, given its context. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Chain
open Cost Final Suites
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.chainParts (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    Nonempty (Parts s.setting cx s.rust.id (confOf s.gauss s.gaussBits) s.K prices) := by
  obtain ⟨core, st⟩ : ∃ K : Cache.Core s.setting cx, Cache.Steps K Cache.nums := by
    cases s; exacts [Cache.code_P192T e, Cache.code_V192 e, Cache.code_V192T e, Cache.code_B192 e]
  obtain ⟨z, f, v⟩ : ∃ z : Sizes cx, Forger.Heavy z ∧ Victim.Heavy z := by
    cases s; exacts [⟨_, Forger.heavy_P192T e, Victim.heavy_P192T e⟩, ⟨_, Forger.heavy_V192 e, Victim.heavy_V192 e⟩, ⟨_, Forger.heavy_V192T e, Victim.heavy_V192T e⟩, ⟨_, Forger.heavy_B192 e, Victim.heavy_B192 e⟩]
  have p : Guess.Pieces s.rust.id := by cases s; exacts [Guess.pieces_P192T, Guess.pieces_V192, Guess.pieces_V192T, Guess.pieces_B192]
  obtain ⟨⟨g⟩, td⟩ := s.prepared s.setting.Good
  let k := Dummy.clientCode (s.envs (s.wf e).2 (s.wf e).1)
  exact ⟨⟨s.settingShort, le_rfl, by cases s <;> decide, s.cacheHyp, core, st, g, td, p.priced, each_le, _, _,
    fun _ => Forger.stepBounds (K := k) f, Victim.steps_of k v, fun hA hT => (s.reduceBase e ⟨rfl, rfl, rfl⟩ hA hT).imp_right
      (run_mono · (by dsimp only [prices]; omega) le_rfl le_rfl), machines_fair⟩⟩

end Sylvanite.Impl.Chain
