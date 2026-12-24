import Refine.Flat.Proof.Keyed
/-! # The frames at 142 bits are one to one -/
noncomputable section
namespace Refine.Flat
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Refine.Aggregate

theorem rounds_le (c : Keyed.In) : rounds.width c ≤ width c := by
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;> first | exact Nat.zero_le _ | exact le_rfl
theorem cells_inj : cells.withStreams.Inj := by
  refine (Framing.Raw.named ⟨frame_length, fun c c' j j' h1 h2 e =>
    frame_inj (h1.trans_le (rounds_le c)) (h2.trans_le (rounds_le c')) e⟩ Keyed.no_list words_lt Subtype.val_injective
    fun c j hc => ?_).inj
  rw [show rounds.frame c j = frame c j from rfl, frame_take (hc.trans_le (rounds_le c))]
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;> simp only [labelOf] <;> decide
theorem cells_width (c : In) : cells.width c ≤ 110 := by
  refine Framing.named_width (by decide) (fun c => (rounds_le c).trans ?_) c
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;> simp only [Refine.Aggregate.width] <;>
    first | omega | (split <;> omega)

theorem framed : Framed := Framing.framed cells_width
theorem apart : cells.withStreams.Apart := cells_inj.apart

end Refine.Flat
