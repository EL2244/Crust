import Refine.GlazeDealer.Statement.Keys
/-! # What is claimed of the dealer of the crate glaze

The translation Rust/GlazeDealer holds the module dealer, list::entry and params::find. The hashes are
cSHAKE256 and SHAKE256.

A deal from a seed exists at N = T alone, which is 19 of the 81 rows. Outside are the big deal at N > T, the loop over all listed
sets, a new deal after a refusal, the reserve of a key, erasure, and the law and secrecy of a dealt key. -/
namespace Refine.Glaze.Dealer

/-- The groups that parties build, and the public parts that they are built on. -/
def Groups : Prop := GroupsPlain ∧ GroupsListed ∧ Publics
/-- The calls of the dealer compute the text. -/
def Calls : Prop := Entries ∧ Assembles ∧ Deals ∧ DealsListed
/-- The keys are ready, and ready keys meet the premises of Refine.Glaze. -/
def Keys : Prop := AssembledKeys ∧ DealtKeys ∧ Sums ∧ EntriesLoad ∧ ListedLoad ∧ Feeds ∧ Opened

end Refine.Glaze.Dealer
