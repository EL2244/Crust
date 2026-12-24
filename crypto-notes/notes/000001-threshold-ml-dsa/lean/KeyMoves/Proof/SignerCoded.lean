import KeyMoves.Proof.SignerCodedBlind

/-! # Many books in one late game and one simulator -/
namespace ManyBooks
open Common Common.KeyOnly MoulinTables

theorem codedAll : CodedAll := fun ι s rank N ball key D form ok tries calls => by
  obtain ⟨T, countable, only⟩ := exists_books D
  obtain ⟨code, inj⟩ := Set.countable_iff_exists_injOn.1 countable
  let b (i : ι) : Slot (s i).p rank := ⟨code i, (ok i).1.sizes.1, (ok i).1.sizes.2.1, (ok i).2.1⟩
  have inj' : ∀ i ∈ T, ∀ j ∈ T, (b i).c = (b j).c → i = j := fun i hi j hj e => inj hi hj e
  refine ⟨mixed, common rank, coded b D ∅, mixed_ok form, rfl,
    lates_le N ball key b inj' D _ _ _ _ _ only tries calls (Nat.zero_add _).le (Nat.zero_add _).le ?_ nofun fun _ e => (e rfl).elim,
    blinds_le ball key.pub b inj' D _ _ _ only fun i _ => ⟨fun _ => fit_least _, nofun, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  rintro i - t ⟨⟩
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => .rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ e => (e rfl).elim⟩

end ManyBooks
