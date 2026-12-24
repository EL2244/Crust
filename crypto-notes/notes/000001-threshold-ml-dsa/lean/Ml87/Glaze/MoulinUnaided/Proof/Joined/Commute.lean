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
import Ml87.Glaze.Common.Tools.Same
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Threshold.Proof.Simulate
-- A copy of `MoulinUnaided.Proof.Joined.Commute`, cut to what is used here, with no constant changed.
/-! # Draws that commute with a host -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Classical
variable {O Q σ α β : Type} {RO : O → Type} {R : Q → Type}

theorem same_leaves {P : α → Prop} {p : Prog O RO α} (hp : Leaves P p) {f f' : α → Prog O RO β}
    (h : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := by
  induction p with
  | ret a => exact h a hp
  | draw d k ih => exact Prog.Same.right (sample d) fun b => ih b (hp b)
  | ask x k ih => exact Prog.Same.right (call x) fun r => ih r (hp r)
/-- Filling in the state after the step is filling it in before. -/
def Comm (κ : σ → PMF σ) (h : σ → Prog O RO (α × σ)) (z : σ) : Prop :=
  (h z >>= fun r => (r.1, ·) <$> sample (κ r.2)).Same (sample (κ z) >>= h)
theorem Comm.then {κ : σ → PMF σ} {h : σ → Prog O RO (α × σ)} {z} (c : Comm κ h z) (k : α × σ → Prog O RO β) :
    (h z >>= fun r => sample (κ r.2) >>= fun z' => k (r.1, z')).Same (sample (κ z) >>= fun z' => h z' >>= k) := by
  have := Prog.Same.left c k
  simpa only [LawfulMonad.bind_assoc, bind_map_left] using this
theorem comm_serve {κ : σ → PMF σ} {h : (x : Q) → σ → Prog O RO (R x × σ)} {mark : Q → Bool}
    (hc : ∀ x z, mark x = false → Comm κ (h x) z) (p : Prog Q R α) (hp : p.Calls mark 0) (z : σ) : Comm κ (p.serve h) z := by
  induction p generalizing z with
  | ret a => exact .refl _
  | draw d k ih =>
    refine (Prog.Same.right (sample d) fun b => ih b (hp b) z).trans ?_
    exact Prog.Same.sample_comm d (sample (κ z)) fun b => (k b).serve h
  | ask x k ih =>
    have m : mark x = false := by have := hp.1; cases e : mark x <;> simp_all
    have hk (r) : (k r).Calls mark 0 := by simpa using hp.2 r
    refine .trans (.of_eq (LawfulMonad.bind_assoc (h x z) _ _)) ((Prog.Same.right (h x z) fun (r : R x × σ) => ih r.1 (hk _) r.2).trans ?_)
    exact (hc x z m).then fun r => (k r.1).serve h r.2
end MoulinUnaided.Joined
