import MoulinCores.Witness.Engine.TagsBeside
import MoulinCores.Witness.Engine.First.Row

/-! # Tags beside the check on the row 13 of 25 -/
noncomputable section
namespace MoulinCores.Run.Rows
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame MoulinCores.Witness Run.Witness
/-- On this row the premises of the first kind hold for rules that send all tags beside the check, and for each signer set some batch sends a tag in the round
after the last one that the check waits for. The proof takes a batch of attempts on carried blocks and rules that read no reply. -/
theorem row_beside : ∃ F : Frame (Tagged.row alone.dev), F.most = 128 ∧ MoulinCores.Wire.First.Ok F.rings (fun _ => univ) (bits 252) ∧
    ∀ (C : Finset _) (C' : Sets _ _), C ⊆ C'.1 → ∃ X : F.Rules C C', First.Tagged (fun _ => univ) X (Common.q ^ 11) ∧ (∀ o, (X.layout o).beside) ∧
      ∀ c, ∃ (o : F.Order) (a : _) (v : _), o.crew = c ∧ o.size ≤ F.most ∧ let P := o.program' (X.layout o); P.Loose (.tagLow a v) ∧ P.round (.tagLow a v) = P.depth + 1 := by
  obtain ⟨F, -, -, -, ⟨most, -⟩, -, hR, -, -, all⟩ := first_row.1
  refine ⟨F, most, hR, fun C C' h => ?_⟩
  obtain ⟨layout, J, -⟩ := (all C C' h).2.2 fun _ _ _ => none
  refine ⟨Beside.placed _ true, ⟨Beside.joined J.1 true, J.2⟩, fun _ => rfl, fun c => ?_⟩
  obtain ⟨v, hv⟩ : ((Tagged.row alone.dev).signers c).Nonempty := card_pos.1 (by have := J.1.profile.sizes.1; have := J.1.profile.sizes.2.2 c; omega)
  let g : F.Dg := Classical.arbitrary _
  let a : F.Index := ⟨0, by omega⟩
  let o : F.Order := { program := .attempts, crew := c, size := 1, turn := 0, nonce _ := (g, a), carried _ _ := some (g, g, a), salt _ := g }
  have t := ((Beside.both _ _ J.1).2 o a v ⟨J.2.1, ⟨rfl, Nat.one_pos⟩, hv⟩ (fun ⟨_, _, n⟩ => nomatch n.2) _ (.inl rfl)).1
  exact ⟨o, a, v, rfl, by show 1 ≤ _; omega, t.1, t.2.1⟩

end MoulinCores.Run.Rows
