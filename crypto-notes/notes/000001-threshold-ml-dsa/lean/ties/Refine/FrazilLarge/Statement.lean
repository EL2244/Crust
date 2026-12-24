import Refine.FrazilLarge.Statement.Desk
import Refine.FrazilLarge.Statement.Joined
import Refine.FrazilLarge.Statement.Met
import Refine.FrazilLarge.Statement.Model
/-! # The crate frazil-large computes its specification

The namespace frazil_large holds the translation of the crate, over those of mldsa, moulin-core, seed-engine,
frazil and large-engine. The files of this folder write specs/frazil-large.md as functions on numbers, bytes and the rings of
Refine.LargeEngine. Claims on code say that calls return and give the values of these functions (the reply, the refusal and the new state), or
that they equal a script of calls. The other claims speak of the specification alone. Read Profile, Keys, View, Commit, Stock, List, Sums, Dealer,
Batch, Party, Rules, Coordinator, Desk, Keygen, Joined, Model and Met in this order.

*No game is claimed.* No claim says that anything is hidden or unforgeable, that a batch gives the values that specs/frazil-large.md names, or that an honest
run passes or signs. Modelled joins single functions to the model LargeTables, and Statement.Model lists where the two differ. No claim
carries a bound of the model to the code, and none says that a holder takes a dealt string, that
holders and host agree or that a share belongs to its public key.
*Premises.* Words have 64 bits, and the hashes are the standard ones. A draw returns if its stream holds enough good strings, which is not proved of
the hashes, and the shift of Pick draws on a coin that comes in. Profiles are rows of the table or parts of them, and states are in shape. Counts,
lists and lengths lie under the stated caps, and no claim keeps the caps of the coordinator. Keys in key generation have the terms of the keys whose
digest is kept. The rules on items ask that each batch ends with a digest that the holder has never held, which the holder tests only against the
batches, loads and open lists that it still holds. A batch leaves when its items are spent or at a Drop, which the coordinator can send at any time,
so the premise still rests on fresh bytes and on the hash, and no claim derives it. No claim says that the short names in memory differ. The rules bind
names and not values, speak of one holder and leave loads free. An attempt can come back after its body has left under a chain, and no claim says
that this cover hides it. Join holds while a holder has used under 2^64 - 144 attempts, and the coordinator's caps end at 2^32 batches from new. Fresh bytes (calls refuse only zeros at a salt or in a batch, a salt that repeats at once, the first half of its bytes at join, and the bytes of the start at
the first step of key generation), a party that is never restored, one call for each approval, equal reports to a dealer, one sending of each
string, an authentic record of ML-KEM keys, an authentic digest of the dealer and a full list of stored keys stay duties of the caller.
*The engine.* Batch, Party, Coordinator and Keygen take the calls on programs, runs and relays as they return. Joined shows that they return in
states that are in shape, on the claims of Refine.LargeEngine. The tables in and out are read from the engine's code, and the tables of row 3 from
that of Frazil (specs/frazil.md, section 4). Below repeats the laws that in and out meet, which do not fix them, and the rules that fix the tables of row 3.
*Outside* is the default build on x86-64, which takes
the instruction form of products in K. Also outside are each build with lab or with the feature testing of moulin-core, calls off the stated premises,
which can panic, time, wiping, the erasing of x after Commit and the success of allocation. The feature parts only opens calls. Those with no claim of
their own, such as bits, weighed and lift of the builder, are covered only on the arguments of their callers. The code is read under cfg(lean), which an
ordinary build does not set, where wiped!, clearing! and opened! are their arguments and moulin-core forms its tables where it reads them, and that both forms agree is trusted. The compiler, the translators and the models of Rust's library, of zeroize and of the marks for constant time are trusted.
Refine.MoulinCore ties the models of the oracles of moulin-core to its code. -/
namespace Refine.FrazilLarge

/-- Profiles, sets, bodies of requests, groups and shares. -/
def Profiled : Prop := Rows ∧ Parts ∧ Sets ∧ Bodies ∧ Groups ∧ Shares
/-- Digests, weights, points, items, the stock and sums. -/
def Valued : Prop := Digests ∧ Weights ∧ Points ∧ Noise ∧ Items ∧ Stocks ∧ Turns ∧ Entries
/-- The dealer and key generation. -/
def Keyed : Prop := Deals ∧ Receives ∧ Generation.Programs ∧ Generation.Starts ∧ Generation.Batches ∧ Generation.Lists ∧ Generation.Ends ∧ Generation.Hosts
/-- The programs and the calls of a batch. -/
def Prepared : Prop := Script.Parts ∧ Script.Layouts ∧ Script.Reads ∧ Script.Batches
/-- The rules on items, and two rules of the coordinator. -/
def Ruled : Prop := Holder.OneUse ∧ Holder.Final ∧ Holder.Erased ∧ Holder.Closes ∧ Holder.Overlaps ∧ Holder.Approves ∧ Holder.Tested ∧ Desk.Pairs ∧ Desk.Verifies
/-- Single functions of the model. -/
def Modelled : Prop := Model.Numbers ∧ Model.Commits ∧ Model.Masked ∧ Model.Terms ∧ Model.Keys ∧ Model.Rowed
/-- The claims of the crates below on rings and tables. -/
def Below : Prop := LargeEngine.Lawful ∧ LargeEngine.Pointed ∧ LargeEngine.Laned ∧ Frazil.Tables.Laws ∧ Frazil.Tables.Written
/-- Premises on shapes can be met. -/
def CanHold : Prop := KeysMet ∧ HolderMet ∧ DeskMet ∧ ReleaseMet ∧ KitsMet ∧ FinishMet ∧ LogMet ∧ TestsMet
section
variable [X : frazil.Ext]
/-- Pick, Commit and the steps of a list. -/
def Listing : Prop := Picks ∧ Commits ∧ Sums ∧ Signers ∧ Starts ∧ Numbers ∧ Releases
/-- The calls of a holder. -/
def Holding : Prop := Holder.Starts ∧ Holder.Joins ∧ Holder.Rounds ∧ Holder.Takes ∧ Holder.Signing ∧ Holder.Lives
/-- The calls of the coordinator. -/
def Leading : Prop := Desk.Fields ∧ Desk.Batches ∧ Desk.Drops ∧ Desk.Signing
/-- Plans and the calls on batches return. -/
def Returning : Prop := Joined.Plans ∧ Joined.Accepts ∧ Joined.Holders ∧ Joined.Desks ∧ Joined.Makers
end
/-- All claims. -/
def Claim : Prop := Profiled ∧ Valued ∧ Keyed ∧ Prepared ∧ (∀ [frazil.Ext], Listing ∧ Holding ∧ Leading ∧ Returning) ∧
  Ruled ∧ Modelled ∧ Below ∧ CanHold

end Refine.FrazilLarge
