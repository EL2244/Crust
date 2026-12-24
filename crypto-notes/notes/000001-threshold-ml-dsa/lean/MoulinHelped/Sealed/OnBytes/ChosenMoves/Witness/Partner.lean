import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.PartnerProof
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Main
/-! # The theorems on the steps toward a corrupt partner -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem start_shows : StartShows := fun _ => Partner.start_shows
theorem greet_names : GreetNames := fun _ => Partner.greet_names
theorem one_send : OneSend := fun _ => Partner.one_send
theorem corrupt_pair : CorruptPair := fun _ K => ⟨Partner.corrupt_pair K, Partner.half_on_bytes⟩
theorem joined_counts : JoinedCounts := fun G T K n M S A ok a p =>
  have ⟨_, q, c⟩ := (relay_counts G T K Claim).2.2 n M S A p
  have ⟨u, v, _⟩ := (reduction_counted G K (wire K G) _ _ ok).1 _ (c a) q.1
  ⟨u, v, fun named pk => solvers_counted G K (wire K G) _ named forged _ S _ ok q pk⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
