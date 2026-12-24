import Graupel.Keygen.Links.Witness.BuiltSpec
import Graupel.Witness.IdealKeygen.Premise
import MoulinUnaided.Proof.Active.Played
/-! # Committees and caps of the claims on key generation can be met: proofs -/
noncomputable section
namespace Graupel.Keygen.Links.Built
open Classical Function Common Common.Channels MoulinUnaided

set_option exponentiation.threshold 600 in
theorem fitting : Fitting := fun T N C R sized => by
  have card : Nat.card Moulin.Engine.Piece = Nat.card Digest := by
    rw [Nat.card_zmod, Nat.card_fun, Nat.card_fin, Nat.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
    unfold Moulin.Engine.pieces; rfl
  obtain ⟨-, -, -, -, -, ⟨κ, -⟩, -⟩ := Active.Played.meets
  obtain ⟨E, runs, -, -, blind, right⟩ := IdealKeygen.Control.metBlind
  let J : Joint (Program.setup T N C R) := ⟨Moulin.Engine.Piece, .refl _, (Finite.card_eq.1 card).some, 0, fun _ _ => (default, 0), 0, 0, 0⟩
  let σ : Slots := ⟨N, 0, nofun, id, fun _ => rfl, nofun⟩
  let Φ : Rooted J.late := ⟨fun k => Sum.elim (fun _ => 0) (J.late.own k), fun _ _ => rfl⟩
  exact ⟨⟨⟨T, N, C, R, J, fun _ => True, E, ⟨0, fun _ x => x.dist.support_nonempty.some⟩, 1, ⟨0, 0⟩, 0, Key, κ, σ, id, 0, Φ⟩, rfl, runs,
      sized, injective_id, blind, right, le_rfl⟩,
    ⟨⟨T, N, C, R, J, fun _ => True, Keygen.Joins.ledger fun _ => True, 1, ⟨0, 0⟩, 0, Key, κ, σ, id, 0, Φ⟩, rfl, sized, injective_id, nofun, le_rfl⟩⟩
theorem capped : Capped := ⟨fun _ _ => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩,
  fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩,
  fun _ _ _ _ _ _ _ _ _ => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩,
  fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ => trivial, fun _ => trivial⟩⟩
theorem claims : Claims := ⟨fitting, capped⟩
end Graupel.Keygen.Links.Built
