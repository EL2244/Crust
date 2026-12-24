import Graupel.Proof.Resharing.SigBatchCoin
import Graupel.Proof.Resharing.SigBatchStart
import Graupel.Proof.Resharing.SigSignClose
import Graupel.Proof.Resharing.SigSignTell
open Common.Hop
/-! # Graupel across resharing: each step of signing keeps the relation -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open Graupel.Mirror hiding Ground seat Frame Takes task_of_seat Low Floor
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α : Type}
namespace Ground
theorem Sim.leaves {G : Ground F T N C} {β p l w} {a : Code E α} {b : Mixed (E := E) T N C β} {P} {Q : α → Prop} (q : Leaves Q a)
    (h : G.Sim p a b l w P) : G.Sim p a b l w fun x l' y w' => P x l' y w' ∧ Q x := fun X Y d e => by
  have (a : Code E α) (q : Leaves Q a) : ∀ l, Hop.val (G.left p) X a l ≤ Hop.val (G.left p) (fun x l' => if Q x then X x l' else 0) a l := by
    induction a with
    | ret x => intro l; rw [val_ret, val_ret, if_pos (show Q x from q)]
    | draw _ k ih => intro l; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b (q b) l
    | ask x k ih => intro l; rw [val_ask, val_ask]; exact avg_le_avg fun r _ => ih _ (q _) _
  refine (this a q l).trans (h _ Y (fun x l' u => by rw [d x l' u, ite_self]) fun x l' y w' u => ?_)
  split_ifs with m
  exacts [e _ _ _ _ ⟨u, m⟩, zero_le]
/-- Each step of a party keeps the relation. -/
theorem keeps (G : Ground F T N C) (s : State E) (r : ℕ) (x : Input) : G.Keeps s r x := by
  cases h : s.run r <;> cases x
  case idle.start => exact G.batch_start h _
  case coinCommitted.coinCommitments => exact G.batch_commitments h _
  case coinOpened.coinOpeners => exact G.batch_coin h _
  case bound.bodies => exact G.batch_bodies h _
  case idle.sign => exact G.sign_keeps h _ _ _ _
  case opened.openers => exact G.opened_keeps h _
  case told.values => exact G.told_keeps h _
  all_goals
    intro i g l w _ _ all m _
    have h' : s.bare.run r = (s.run r).bare := rfl
    rw [h] at h'
    simp only [step, thin, h, h', Run.bare]
    exact .pure (.refuse all m)
end Ground
end Graupel.Reshare.Mirror
