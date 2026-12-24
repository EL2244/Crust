import Graupel.Moves.Quantum.Proof.WalkCountTop
import Graupel.Moves.Quantum.Proof.WalkEager
import Graupel.Moves.Quantum.Proof.WalkEntries
import Graupel.Moves.Quantum.Proof.WalkJoin
import Graupel.Moves.Quantum.Proof.WalkPointLink
import Graupel.Moves.Quantum.Proof.WalkUnread
/-! # The step on capsules, there and back -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Common Common.Hop
namespace Walk
instance {L : Line} {kem : Kem} : ∀ z, Countable (Both L kem z) | .inl _ => inferInstance | .inr _ => inferInstance
theorem points : Points := fun E L kem F σ B m n u tame z g e d => by
  have x (G back x) (s : St kem n) := law_eval (pull G) (noDraw_booked F (noDraw_slotted F (stage back) z.2) x s)
  have y (G back x) (s : St kem n) := law_eval (ans σ G z) (noDraw_booked F (noDraw_shells F (shown σ z) back) x s)
  constructor
  · obtain ⟨p, p', φ, φ', a, b, c⟩ := both_fixed F σ z g B 2 true false
    rw [a, b]
    refine averaged _ _ _ _ _ p p' φ φ' fun G => (c G).1.trans_le (le_of_le_of_eq ?_ (c G).2.symm)
    exact sim (grows_booked _) (grows_booked _) (fun ρ s t => Tied σ z false ρ s.1 t.1) (fun _ _ _ _ r => (won_iff r.view r.formed r.formed').1)
      (fun ρ v s t o r => (x G false v s.1).symm ▸ (y G false v t.1).symm ▸ .pure (r.step F G d v o)) (tame_fine tame _)
      (s := (_, ())) (t := (_, ())) (tied_first g e)
  · obtain ⟨p, p', φ, φ', a, b, c⟩ := both_fixed F σ z g B 3 false true
    rw [a, b]
    refine averaged _ _ _ _ _ p' p φ' φ fun G => (c G).2.trans_le (le_of_le_of_eq ?_ (c G).1.symm)
    exact sim (grows_booked _) (grows_booked _) (fun ρ t s => Tied σ z true ρ s.1 t.1)
      (fun _ _ _ _ r w => won_seen ((won_iff r.view r.formed r.formed').2 w) _)
      (fun ρ v t s o r => (x G true v s.1).symm ▸ (y G true v t.1).symm ▸ .pure ((r.step F G d v o).imp_left (.imp_left Eq.symm)))
      (tame_fine tame _) (s := (_, ())) (t := (_, ())) (tied_first g e)
end Walk
/-- **The step on capsules**, for players that keep the order and the counts. -/
theorem walks (played : Played) : Walks := Walk.joined played Walk.eager Walk.points Walk.entries Walk.flat Walk.counts Walk.unread
end Graupel.Reshare.Moves.Steady
