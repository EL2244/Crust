import MoulinMajority.Sealed.OnBytes.Moves.Witness.LimitsProof
/-! # The theorems on the limits of the game with key runs -/
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
theorem outside_refused : Outside := ⟨fun _ pk cx i l p task period seed key a b c => Limits.outside pk cx i l p task period seed key a b c, fun _ pk o W i p parts s key d => Limits.joined pk o W i p parts s key d⟩
theorem least_committee : Least := ⟨Limits.mixed, ⟨129, by decide⟩, ⟨130, by decide⟩, Limits.mixed_ok, rfl, rfl, Limits.move_ok, fun W w key no msg ts st => Limits.two_excuse W w key no msg ts st⟩
theorem one_start_voids : Voids := fun _ W => ⟨Limits.holds_new W, Limits.takes_any W, Limits.void⟩
theorem opens_batch : OpensBatch := fun _ pk cx o S key K name keyed i l p period seed hG => Limits.opens_batch pk cx o S key K name keyed i l p period seed hG
theorem files_open : Files := Limits.files
theorem keys_agree : Agree := fun _ T K pk cx top o i j ne h b b' s s' => Limits.keys_agree T K pk cx top o i j ne h b b' s s'
theorem exposed_met : Exposed := Limits.exposed_met
theorem large_met : Large := ⟨Limits.big, Limits.big_card.1, Limits.big_card.2.1, Limits.big_card.2.2.1, Limits.big_card.2.2.2, rfl, rfl, rfl, rfl, rfl, Limits.big_fits⟩
theorem kem_floor : Floor := ⟨Limits.full, _, rfl, rfl, rfl, rfl, Limits.full_codes, Limits.full_fits, fun K _ win B => Limits.kem_floor K win B⟩
end MoulinMajority.Sealed.OnBytes.Moves.Making
