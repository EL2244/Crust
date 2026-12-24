import Ml87.Glaze.MoulinUnaided.Proof.Joined.Commute
import Common.Hops.Proof.LawVal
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
import Ml87.Glaze.MoulinUnaided.Proof.EngineTop
import Common.Hops.Proof.LawPlay
-- A copy of `MoulinUnaided.Proof.Joined.Drawn`, cut to what is used here, with no constant changed.
/-! # Answers with the same distribution give the same games -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Classical Function
attribute [local irreducible] Prog.Same Engine.crs

theorem lazyT_eq {O α : Type} {V : O → Type} (ν : (z : O) → PMF (V z)) (p : Prog O V α) (T) : lazyT ν p T = lawWith (Env.random ν).answer p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask z k ih =>
    simp only [lazyT, lawWith, Env.random]
    cases T z <;> simp only [ih, PMF.pure_bind, PMF.bind_map, comp_def, Env.random]
section
variable {G : Engine.Setup} {F : Engine.Face G} {α : Type} (K : Engine.After F α) (h : (x : F.Q) → K.σ → Prog K.Z K.V (F.R x × K.σ))
  (e : ∀ x w, (h x w).Same (K.answer x w))
include e
/-- Answers with the same distribution give the same games. -/
theorem ideal_eq (B) : (Engine.After.ideal { K with answer := h }).chance B = K.ideal.chance B := by
  rw [Engine.After.ideal, Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1]
  exact congrArg (fun μ : PMF Bool => (μ true).toReal)
    ((Prog.Same.right _ fun y => (Prog.Same.serve_host _ e _).left _).lazy_eq K.ν fun _ => none)
theorem real_eq (ρ A) : (Engine.After.real { K with answer := h } ρ).chance A = (K.real ρ).chance A := by
  have a (x w) : (Engine.After.around { K with answer := h } x w).Same (K.around x w) := by cases x; exacts [e .., .refl _, .refl _]
  refine Hop.chance_congr (Prog.Same.lazy_eq ?_ K.ν fun _ => none)
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1]
  exact Prog.Same.right _ fun y => (Prog.Same.serve_host _ (fun x t => (Prog.Same.serve_host _ a _).map _) _).left _
end
variable {C : Finset ℕ} {R : ℕ}
end MoulinUnaided.Joined
