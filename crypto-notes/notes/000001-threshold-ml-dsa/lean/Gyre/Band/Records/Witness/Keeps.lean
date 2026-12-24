import Gyre.Band.Records.Witness.Signs
import Gyre.Records.Witness.Keeps
/-! # Witness: with wide masks, the run that signs meets the premises of the claims and the premise of the event on the key -/
noncomputable section
namespace Gyre.Band.Records.Witness
open Common Classical Finset Gyre.Records
open Gyre.Band.Engine (band)
open Gyre.Records.Witness (Fine toy toySeeds toy_fine encodes script script_fair watched_script)
open Gyre.Reshare.Witness (honest)
variable {π : Primitives}

/-- Witness. An adversary that meets `Fair` drives honest parties to a state in which more than `f` of them store a fit name that has moved, and in
which the game counts an attempt. -/
theorem binds {z : Seeds long.N π} (hz : Fine z) (hs : 9 ≤ π.slots) (hs' : π.slots ≤ 2 ^ 40) [Countable π.kem.EK] (ideal : Prop)
    {enc : Text long π → Bytes} (he : enc.Injective) (H E out) : ∃ l, Fair long π enc (script l out) 0 l.length ∧
      0 < chance long.C ideal (watched enc band H E (fun s => ∃ a : Label long π, a.root ≠ a ∧ a.bare.Fit ∧
        a.record.com.f < #{j | (s.stored j a).isSome} ∧ 0 < (s.first.map (·.2.2)).sum) (script l out)) := by
  obtain ⟨l, n, -, h⟩ := signs hz hs ideal enc H E []
  refine ⟨l, script_fair hz (by decide) (by decide) hs' he (n.trans (by decide)) out, ?_⟩
  rw [watched_script]
  refine h.trans_le (Records.Witness.binds.chance_le _ _ _ ?_)
  rintro r ⟨a, ⟨⟨root, R, _, _, _, e, hr, _, hR⟩, fit, _, _, _, _, _, _, st⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pos, _⟩
  refine ⟨a, ?_, fit, ?_, pos⟩
  · rw [e, Label.root, hr]; exact fun x => by simpa [Label.depth] using congrArg Label.depth x
  · rw [show a.record.com = five from e ▸ hR]
    exact (by decide : five.f < #(honest five)).trans_le (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, by rw [st j hj]; rfl⟩)
/-- On the toy primitives, each list of at most 643 moves meets `Fair`, and so does the run that signs. -/
theorem toy_fair : ∃ enc : Text long toy → Bytes, ∀ l out, l.length ≤ 643 → Fair long toy enc (script l out) 0 l.length :=
  let ⟨enc, he⟩ := encodes (p := long) (π := toy)
  ⟨enc, fun _ out n => script_fair (z := toySeeds long.N) (toy_fine (by decide)) (by decide) (by decide) (by decide) he (n.trans (by decide)) out⟩
end Gyre.Band.Records.Witness
