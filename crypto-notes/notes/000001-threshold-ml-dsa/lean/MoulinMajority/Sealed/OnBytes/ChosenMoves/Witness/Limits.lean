import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.LimitsProof
/-! # The theorems on the limits of the game with key runs -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem outside_refused : Outside := Limits.outside
theorem least_committee : Least := ⟨Limits.mixed, ⟨129, by decide⟩, ⟨130, by decide⟩, Limits.mixed_ok, rfl, rfl, Limits.move_ok, fun W w key no msg ts st => Limits.two_excuse W w key no msg ts st⟩
theorem one_start_voids : Voids := fun _ W => ⟨Limits.holds_new W, Limits.takes_any W, Limits.void⟩
theorem opens_batch : OpensBatch := Limits.opens_batch
theorem files_open : Files := Limits.files
theorem keys_agree : Agree := fun _ K pk top o i j ne hi hj h b b' s s' => Limits.keys_agree K pk top o i j ne hi hj h b b' s s'
theorem exposed_met : Exposed := Limits.exposed_met
theorem large_met : Large := ⟨Limits.big, Limits.big_card.1, Limits.big_card.2.1, Limits.big_card.2.2.1, Limits.big_card.2.2.2, rfl, rfl, rfl, rfl, rfl, Limits.big_fits⟩
theorem kem_floor : Floor := ⟨Limits.full, _, rfl, rfl, rfl, rfl, Limits.full_codes, Limits.full_fits, fun K _ win B => Limits.kem_floor K win B⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
