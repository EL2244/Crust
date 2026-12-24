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
import Ml87.Glaze.Common.Channels.Statement
import Ml87.Glaze.Common.Channels.Statement.Digest
import Ml87.Glaze.MoulinUnaided.Proof.Joined.Commute
import Common.Hops.Proof.LawVal
import Ml87.Glaze.MoulinUnaided.Proof.Joined.Counts
import Ml87.Glaze.Common.Channels.Proof.Running
import Ml87.Glaze.Common.Tools.Coupled
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Calls
import Common.Hops.Proof.LawPlay
-- A copy of `MoulinUnaided.Proof.Joined.Board`, cut to what is used here, with no constant changed.
/-! # The chance of the real game as a lazy draw -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Crs World Tossed Top)
attribute [local irreducible] Prog.Same Prog.Below Engine.crs

variable {C : Finset ℕ} {R n : ℕ}
theorem chance_real {G : Engine.Setup} {F : Engine.Face G} {α : Type} (K : Engine.After F α) (ρ) (A) (p : Prog K.Z K.V Bool)
    (h : Prog.Same ((K.real ρ).play A) p) : (K.real ρ).chance A = (lazy K.ν p (fun _ => none) true).toReal :=
  Hop.chance_law (K.real ρ) A (h.lazy_eq (K.real ρ).ν fun _ => none)
end MoulinUnaided.Joined
