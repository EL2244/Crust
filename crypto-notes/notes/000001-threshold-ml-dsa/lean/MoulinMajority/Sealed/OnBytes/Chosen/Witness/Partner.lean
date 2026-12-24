import MoulinMajority.Sealed.OnBytes.Chosen.Witness.PartnerProof
/-! # The theorems on the steps toward a corrupt partner -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
theorem start_shows : StartShows := fun _ => Partner.start_shows
theorem greet_names : GreetNames := fun _ => Partner.greet_names
theorem one_send : OneSend := fun _ => Partner.one_send
theorem corrupt_pair : CorruptPair := fun _ T K => ⟨Partner.corrupt_pair T K, Partner.half_on_bytes T⟩
theorem takes_labels : TakesLabels := fun _ => Partner.takes_labels_all
theorem joined_counts : JoinedCounts := fun G T K n M S A => Partner.forger_counts G T K n M S A
end MoulinMajority.Sealed.OnBytes.Chosen.Making
