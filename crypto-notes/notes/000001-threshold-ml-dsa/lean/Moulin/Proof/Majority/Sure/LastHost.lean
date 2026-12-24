import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Grant.MiddleWalk
import Moulin.Proof.Majority.Roster.FlatTwoLine
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace MoulinUnaided.Whole.StrongWin.Flat
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task Mid Top)
open MoulinUnaided.Whole.Marking
open Moulin.Proof.Taken.Grant (Path)
open Common.Hop (raise)
variable {α β Q σ τ : Type} {R : Q → Type}

theorem law_beside {ok : Q → Prop} {h : (x : Q) → σ × τ → PMF (R x × σ × τ)} {h' : (x : Q) → σ → PMF (R x × σ)} {l : τ}
    (he : ∀ x s, ok x → h x (s, l) = (h' x s).map fun r => (r.1, r.2, l)) {p : Prog Q R β} (hp : Only ok p) (s : σ) :
    lawWith h p (s, l) = (lawWith h' p s).map fun r => (r.1, r.2, l) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw q k ih => simp only [lawWith, PMF.map_bind, ih _ (hp _)]
  | ask x k ih => simp only [lawWith, he x s hp.1, PMF.map_bind, PMF.bind_map, comp_def, ih _ (hp.2 _)]
theorem bind_over {A B C D : Type} (p : X A) (f : A → B) (k : B → X C) (k' : A → X D) (φ : D → C) (h : ∀ r, k (f r) = φ <$> k' r) :
    (f <$> p) >>= k = φ <$> (p >>= k') := by rw [bind_map_left, _root_.map_bind]; exact bind_congr h
theorem only_of {c : Q → Prop} {p : Prog Q R β} (h : Moulin.Proof.Taken.Grant.Only c p) : Only c p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end MoulinUnaided.Whole.StrongWin.Flat
