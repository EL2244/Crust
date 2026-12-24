import Sylvanite.Proof.Impl.Tokens.DeskFeedsWit
/-!
The hypothesis on lists of the game on desk.rs (Spec/Tokens/DeskFeeds.lean) is met by one list for life, and by shipped
lists of one history of an honest publisher that checks each version with mirror.rs at the clients' window; files in date look alike. No assumption on the OPRF. Nothing says that a list
arrives. Not covered: a type that a later version adds, the start of a source, loss of the publisher's state. That the
publisher dates and hands out the version in service, and that it arrives unaltered, is outside the translated code.
-/
namespace Sylvanite.Headline
open Tok.Desk

theorem tokens_feeds : OneListSound ∧ PublishedSound ∧ LawfulAlike ∧ Dates :=
  ⟨oneList_sound, published_sound, fun _ _ _ _ _ _ _ => alike_of, dates⟩

theorem tokens_feeds_witness : Admitted ∧ CheckNeeded := ⟨Wit.admitted, Wit.check_needed⟩

end Sylvanite.Headline
