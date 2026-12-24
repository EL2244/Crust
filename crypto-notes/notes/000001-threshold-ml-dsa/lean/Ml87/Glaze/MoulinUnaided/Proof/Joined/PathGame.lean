import Ml87.Glaze.MoulinUnaided.Proof.First.Support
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
import Common.Channels.Statement.Wire
import Common.Threshold.Abort
import Ml87.Glaze.Moulin.Engine.Network
import Ml87.Glaze.MoulinUnaided.Proof.Placing.A5
import Ml87.Glaze.Common.Tools.RingConj
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Hops.Proof.Eval
import Ml87.Glaze.Common.Tools.Prog
import Moulin.Model.Window.Defs
import Ml87.Glaze.MoulinUnaided.Proof.Box.Base
import Moulin.Proof.Gauss.Live.Base
import Ml87.Glaze.Common.Tools.GaussTheta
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
import Ml87.Glaze.MoulinUnaided.Witness.EngineRun
import Ml87.Glaze.Moulin.Proof.Engine.Bridge
import Shared.Games.Base.Mean
import Ml87.Glaze.Moulin.Proof.Engine.BaseEachLaw
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.PathEnter
import Ml87.Glaze.MoulinUnaided.Proof.Joined.Board
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterObey
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterReply
-- A copy of `MoulinUnaided.Proof.Joined.PathGame`, cut to what is used here, with no constant changed.
/-! # Paths in the real joined game, on fixed oracles -/
noncomputable section
namespace MoulinUnaided.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Crs World Tossed Top Mid Upper After Face Outputs distM ofLaw)
open MoulinUnaided.Engine.Witness (relaysAt Used Tosses)
open MoulinUnaided.Witness (mem_lazy)
attribute [local irreducible] Prog.Same Engine.crs relaysAt

variable {α β : Type}
theorem fixed_map' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f :=
  Middle.fixed_bind' g p _
/-! ## The engine's runs -/
section
variable {G : Engine.Setup} {F : Face G} (K : After F α) (g : (z : K.Z) → K.V z)
/-- The later game on the fixed oracles `g`. -/
def still : Upper F := ⟨K.σ, ofLaw (fixed g K.init), fun x w => ofLaw (fixed g (K.answer x w)), fun v e w => ofLaw (fixed g (K.enter v e w))⟩
theorem law_still (p : Mid F β) (w : K.σ) : distM 0 (p.serve (Engine.around (still K g)) w) = fixed g ((ofCoins p).serve K.around w) := by
  induction p generalizing w with
  | ret b => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext fun i => ih i w)
  | ask x k ih =>
    have e : distM 0 (Engine.around (still K g) x w) = fixed g (K.around x w) := by
      cases x with
      | draw x l => exact (Engine.lawM_map _ _ _).trans (congrArg _ (Engine.Bridge.lawM_draw x l))
      | _ => exact Engine.Bridge.lawM_ofLaw ..
    refine (Engine.lawM_bind _ _ _).trans (Eq.trans ?_ (Middle.fixed_bind' g _ _).symm)
    rw [e]; exact congrArg _ (funext fun r => ih r.1 r.2)
end
theorem pos_of {G : Engine.Setup} {F : Face G} (K : After F α) (ρ A) (p : Prog K.Z K.V Bool) (h : Prog.Same ((K.real ρ).play A) p)
    (g : (z : K.Z) → K.V z) (hg : ∀ z, g z ∈ (K.ν z).support) (m : true ∈ (fixed g p).support) : 0 < (K.real ρ).chance A := by
  rw [chance_real _ _ _ _ h]
  exact ENNReal.toReal_pos (mem_lazy hg m _ nofun) (PMF.apply_ne_top _ _)
end MoulinUnaided.Joined.Path
