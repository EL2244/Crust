import Common.Hops.Proof.Eval
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Common
open scoped ENNReal
open Common.Hop (raise)
open Common (Nothing)
variable {α β Q Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

theorem lawWith_embed {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (e : τ → σ)
    (he : ∀ x t, h x (e t) = (h' x t).map fun r => (r.1, e r.2)) (p : Prog Q R β) (t : τ) :
    lawWith h p (e t) = (lawWith h' p t).map fun r => (r.1, e r.2) := by
  induction p generalizing t with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw q k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, he, PMF.map_bind, PMF.bind_map, comp_def, ih]
theorem fixed_via {g : (z : Z) → V z} {g' : (z : Z') → V' z} {h : (z : Z') → Prog Z V (V' z)} (e : ∀ z, fixed g (h z) = .pure (g' z))
    (p : Prog Z' V' β) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => rw [Prog.via, fixed_bind', e, PMF.pure_bind, ih]; rfl
end MoulinUnaided.Whole.Marking
