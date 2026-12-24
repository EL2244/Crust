import Ml87.Glaze.Moulin.Statement.Field
import Ml87.Common.Dist
import Ml87.Glaze.Moulin.Statement.Sampler
import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Common.Hops.Game
import Common.Threshold
import Common.Channels.Statement.Board
import Ml87.Glaze.MoulinUnaided.Statement.Engine
import Ml87.Glaze.Moulin.Engine.Program
import Ml87.Glaze.Common.Tools.Norm
import Shared.Gauss.Lemmas.SampDefs
import Moulin.Model.Nonce
import Ml87.Glaze.Moulin.Engine.Reductions
import Common.Hops.Statement.Boxes
import Common.Laws
import Shared.Gauss.Lemmas.RimeDefs
import Ml87.Glaze.Common.Smoothing.Proof.Defs
import Shared.Gauss.Lemmas.GadgetFresh
import Moulin.Model.Renyi.Conclusion
import Moulin.Model.Window.Gate
import Quantum.Statement.Model
import Common.Hops.Statement.Reduction
import Ml87.Glaze.MoulinUnaided.Statement.EngineDrawn
import Ml87.Glaze.Moulin.Engine.Network
import Ml87.Glaze.MoulinUnaided.Proof.Placing.A5
import Ml87.Glaze.MoulinUnaided.Proof.Engine
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Calm
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Copy
import Ml87.Glaze.Moulin.Proof.Engine.Tail
import Ml87.Glaze.Moulin.Proof.Engine.CoinSpread
import Ml87.Glaze.Moulin.Proof.Engine.FormNorm
import Ml87.Glaze.Moulin.Proof.Engine.SoundDrawn
import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.BaseSame
import Ml87.Glaze.Moulin.Proof.Engine.EndCountBuilt
import Ml87.Glaze.Moulin.Proof.Engine.EndCountRun
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Plan
import Ml87.Glaze.Moulin.Proof.Engine.FactsGamma
import Ml87.Glaze.Moulin.Proof.Engine.FactsMaps
import Ml87.Glaze.Moulin.Proof.Engine.BaseSampler
import Ml87.Glaze.Moulin.Proof.Engine.TailSub
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Enter
import Ml87.Glaze.Moulin.Proof.Engine.Inner
import Ml87.Glaze.Moulin.Proof.Engine.RunLaw
import Ml87.Glaze.MoulinUnaided.Witness.EngineGame
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Own
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SmallReach
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Sum
import Ml87.Glaze.Moulin.Proof.Engine.RunCap
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CalmPlan
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CalmProg
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SumAns
import Ml87.Glaze.Common.Hops.Proof.Eval
import Ml87.Glaze.Common.Tools.Prog
import Moulin.Model.Window.Defs
import Ml87.Glaze.MoulinUnaided.Witness.EngineRun
-- A copy of `MoulinUnaided.Witness.Joined`, cut to what is used here, with no constant changed.
/-! # The functionality meets the engine's rules -/
noncomputable section
namespace MoulinUnaided.Joined.Witness
open Common Common.Threshold Moulin Finset Classical Function
open MoulinUnaided.Engine.Witness Moulin.Engine

/-- The functionality meets the engine's rules, with the list of tosses beside the state. -/
theorem ruled {G : Engine.Setup} {α : Type} (K : Engine.Rest G α) (lay) : IdealRules 0 (K.after lay).upper (·.1.2)
    (fun w c => ((w.1.1, c), w.2)) (fun t w => K.takes t w.1.1) lay := by
  have st {β : Type} := K.law_step (β := β) lay
  refine ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩, fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (K.handOver_coins v e w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => (st _ _).trans (K.law_no w.1 w.2 v e h), fun h r hr => K.law_some w.1 w.2 v e h r (st _ _ ▸ hr)⟩,
    fun ρ v w => (K.law_call lay (.inr (none, .toss ρ v)) w.1 w.2).trans (K.law_coin lay w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (K.law_call lay (.inr (some v, .final a u out)) w.1 w.2).trans
      ((K.law_gate lay w.1 w.2 v a u out ⟨h1, h2, h3, h4, h5, h6⟩).trans
        (congrArg _ (funext fun u' => (st (K.handOver v (a.entry u' out) w.1) w.2).symm))),
    fun v a u out w h => (K.law_call lay (.inr (some v, .final a u out)) w.1 w.2).trans (K.law_refused lay w.1 w.2 v a u out h),
    fun v w e e' h1 h2 h3 h4 => congrArg ((K.after lay).step · w.2) (K.handOver_congr w.1 v h1 (Engine.honestPart_congr h1 h2 h3 h4))⟩
  rintro (x | x) w c h
  · exact (st _ _).trans ((K.law_coins (K.outer_coins lay w.1 x c) _).trans (congrArg _ (st _ _)).symm)
  · exact absurd h (by simp)
end MoulinUnaided.Joined.Witness
