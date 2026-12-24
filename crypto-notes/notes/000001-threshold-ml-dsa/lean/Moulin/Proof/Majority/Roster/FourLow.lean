import Common.Tools.Mean
import Moulin.Proof.Chain.WitShut
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Roster.FourPlan
import MoulinUnaided.Proof.Box.DecideTop
open Common Common.Hop Moulin.Proof.Box
noncomputable section
namespace Moulin.Proof.Taken.Lone
open Classical Finset Shared.Games Common MoulinUnaided.Box
open scoped ENNReal
open Moulin.Engine (Task)
open Moulin.Engine.Maj hiding Claim
open _root_.Common (Game Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup}

def Grows (last : Unit → State G → X Bool) : Prop := ∀ O s, fixed O (last () s) true ≤ fixed O (last () (s.but [])) true
theorem mem_but {s : State G} {x} (h : x ∈ s.stored ∨ x ∈ s.reports) : x.2.run ∈ (s.but []).fair :=
  List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_append.2 h), by simp⟩
theorem broken_grows : Grows (G := G) brokenAt := fun O s => by
  simp only [brokenAt, MoulinUnaided.Box.fixed_bind, fixed_matrices, PMF.pure_bind, MoulinUnaided.Box.fixed_pure, show (s.but []).reports = s.reports from rfl]
  have a {x : StoredShare × Mat} (h : x ∈ s.reports.map fun x => (x.2, O (.a x.2.rho))) : x.1.run ∈ (s.but []).fair :=
    let ⟨_, m, e⟩ := List.mem_map.1 h; e ▸ mem_but (.inr m)
  exact true_le (Or.imp (fun ⟨x, m, _, h⟩ => ⟨x, m, a m, h⟩) fun ⟨x, m, y, m', e, _, _, h⟩ => ⟨x, m, y, m', e, a m, a m', h⟩)
theorem unfit_grows : Grows (G := G) unfitAt := fun O s => by
  simp only [unfitAt, MoulinUnaided.Box.fixed_bind, fixed_matrices, PMF.pure_bind, MoulinUnaided.Box.fixed_pure, show (s.but []).stored = s.stored from rfl]
  have a {x : StoredShare × Mat} (h : x ∈ s.stored.map fun x => (x.2, O (.a x.2.rho))) : x.1.run ∈ (s.but []).fair :=
    let ⟨_, m, e⟩ := List.mem_map.1 h; e ▸ mem_but (.inl m)
  exact true_le (Or.imp_right (Or.imp (fun ⟨x, m, _, h⟩ => ⟨x, m, a m, h⟩)
    fun ⟨x, m, y, m', e, _, _, h⟩ => ⟨x, m, y, m', e, a m, a m', h⟩))
theorem on_le {I Q σ α β : Type} {R : Q → Type} (first : X (I × σ)) (host : (x : Q) → σ → X (R x × σ)) {l : α → σ → X Bool}
    {l' : β → σ → X Bool} (f : α → β) (h : ∀ O a s, fixed O (l a s) true ≤ fixed O (l' (f a) s) true) (B : I → Prog Q R α) :
    (Game.on Ora.law first host l).chance B ≤ (Game.on Ora.law first host l').chance fun i => f <$> B i := by
  have := (@fixes _ _ _ _ _ _ _ Ora.law first host l B).2.2 (play first host l B)
    (play first host l' fun i => f <$> B i) (pure false) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top fun O => by
      rw [one_mul, add_zero, play, play, MoulinUnaided.Box.fixed_bind, MoulinUnaided.Box.fixed_bind, bind_true, bind_true]
      refine le_add_right (Common.mean_mono _ fun y _ => ?_)
      rw [serve_map, bind_map_left, MoulinUnaided.Box.fixed_bind, MoulinUnaided.Box.fixed_bind, bind_true, bind_true]
      exact Common.mean_mono _ fun r _ => h O _ _
  simpa only [chance_on, lazy_pure, ENNReal.toReal_one, one_mul, PMF.pure_apply, Bool.true_eq_false, if_false,
    ENNReal.toReal_zero, add_zero] using this

end Moulin.Proof.Taken.Lone
