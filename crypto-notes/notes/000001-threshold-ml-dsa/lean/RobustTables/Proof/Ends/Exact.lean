import RobustTables.Proof.Ends.Hosts

/-! # The noise off the panels of a member is not read -/
noncomputable section
namespace RobustTables.Ends
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends.Real (low noise_cut send_cut)
open Firm
variable {p : Profile} {X : Firm p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

theorem move_exact {ε : ℝ} (hR : X.R.Ok ε) (x : Wire.Move X.R) (s t) :
    lawWith (low g) (Wire.move C C' Q key x s) t = lawWith (low g) (moveBy (exact C') C C' Q key x s) t := by
  obtain ⟨W, V⟩ := s
  cases x with
  | commit j a =>
    simp only [Wire.move, moveBy]
    split
    · rw [lawWith_seq, lawWith_seq]
      refine congrArg _ (funext fun o => ?_)
      split
      · rw [lawWith_sample_seq, lawWith_sample_seq, exact, noise_cut C' hR, PMF.bind_map]
        refine congrArg _ (funext fun y => ?_)
        simp only [comp_apply, send_cut]
      · rfl
    · rfl
  | _ => rfl

theorem partExact : PartExact := fun p X C C' Q ε key g α A test hR => by
  have e : lowBy (X := X) g C' key (Wire.move C C' Q key) = lowBy g C' key (moveBy (exact C') C C' Q key) := by
    funext x ⟨⟨U, W, V⟩, t⟩
    rcases x with z | x | _ | _ | _ | _ <;> try rfl
    simp only [lowBy, under, lowHost, lowMove_wire]
    split
    · rw [lawWith_map, lawWith_map, move_exact g C C' Q key hR]
    · rfl
  rw [low_game, low_game, e]

end RobustTables.Ends
