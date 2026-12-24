import Refine.OutsideTables.Statement.Fitting
import Refine.OutsideTables.Statement.Met
import Refine.OutsideTables.Statement.Model
/-! # The crate outside-tables computes its specification

The namespace outside_tables holds the translation of the crate, over those of mldsa, moulin-core, clmul, seed-engine and
frazil, with firm and sealed on in the engine, and levers, sealed and, for three further calls, parts on in frazil (cargo also turns on inner, which only opens calls). The files of this folder write specs/outside-tables.md as functions on numbers, bytes and the rings of
Refine.SeedEngine. Claims on code say that calls return and give the values of these functions (the reply, the refusal and the new
state), or that they equal a script of calls. The other claims speak of the specification alone. Read Profile, Pairs, Values, Forms, Draw,
Keys, Batch, Hand, Sums, Helper, List, Signer, Rules, Coordinator, Desk, Joined, Fitting, Model and Met in this order.

*No game is claimed.* No claim says that anything is hidden. Any h + 1 helpers hold the key and need no approval, and so do T holders with
the rows of an enrolment. Respond reads no verdict, so one approval gives up to 16 responses, and only the covers, which hash tokens, hide them. A KEM that
sends its secret in the clear meets the premise on ML-KEM. The model OutsideTables plays on ideal keys, batches, streams and
digests, and no theorem carries its bound to the code. Modelled joins the weights modulo P and in K, the terms of signers, the products of
kits, profiles and chains to those of the model. It folds 256 places of the key to 128. It leaves out the book of the signers, shares, pads,
covers, tokens, wraps, all messages, Pick on kid and coin, enrolment, the coordinator's sums, pair keys, key generation, the tests on MACs
and commitments, w*, labels (Witness/Labels shows that those of layer keys and of G differ), the turn, the Galois rings, the weights modulo q and the program of a batch. The error P^-4 in Rowed
is 2^-195.4 and binds no code.
*Premises.* Words have 64 bits. AES-256 and ML-KEM-1024 are outside calls that compute some functions (ML-KEM with keys and ciphertexts of 1,568 bytes), and the hashes are the standard
ones. A draw returns if its stream holds enough good strings. Rich asks this for enrolments, hand-offs, lists and rounds, and Dense for the
engine. Neither is proved of the hashes. Dense is false of a random oracle and plausible of the sponge by a count alone, and RunsOn rests
on it. The witnesses for signers and the coordinator assume Rich. Joined also asks that the call on alignment returns. Keys of the engine
lie on all sets and are plain, which means that they bear no seal. Rows of the base are bare, with no robust form, sealed form or lever. The
start of the run for pair keys, claim, Host.new and the readers of profiles, pair keys and shares refuse other profiles. The programs of
bare rows name no guards, by a claim of the base. Steps asks that the run is not firm, and Joined shows it. Both forms of streams of this
build pass the test of a set-up, so the refusal of whitened streams in section 2 has no claim. No claim joins the keys that the run for pair keys is given for the set-up to a set-up of the engine, or shows that a set-up for firm batches is refused, since both need digests that do not collide. Pair keys that fit hold any digest, and the witnesses past this run set it by hand. Counts lie under the stated caps. The rules
on items ask that each batch which a signer takes has a name that it has never held, and the code tests held batches only. One Spend from the coordinator drops a held batch with no approval, so the test does not stand in for this premise. The rules bind names and not values, and a
repeated salt gives the key (a helper or signer refuses only a salt that equals its newest one, which a new helper or signer does not know). So fresh bytes, a party that is never restored, one call for each approval, the reports and the caps of
2^65 attempts and 2^57 batches stay duties of the caller.
*The engine and the base.* Keys, Batch, Helper and Desk take the calls on runs, relays and key generation as they return. Joined shows
that they return in the states that calls reach. No claim says what the kept and opened values of a run are or that a run passes.
*Honest runs.* Agreed follows the run for pair keys to its end. Fitting shows that honest enrolments and hand-offs pass the tests on their messages (a batch with the short name of a held one is still refused), that rows and
shares add up to the weighed points of the senders for the key, û, λ û and kits, that pads cancel and what the forms give on true values.
It does not show that these points lie on one sharing or join s₁ to the public key, and it leaves out the messages for y and w, covers, tokens, wraps and the MACs on the record. No claim
follows a batch or a list to its end, none shows that an honest run signs, and no run of the translation is played.
*Outside* are the default build on x86-64, which takes the instruction form of clmul for products in K, each build with lab or whitened,
with locks, zeros or any feature of the crates below that is not named above, calls of the crate off the stated premises, which can panic, Keccak on eight lanes,
time, wiping and the success of allocation. The compiler, the translators and the models of Rust's library are trusted. -/
namespace Refine.OutsideTables
variable [X : outside_tables.Ext]

/-- Profiles, requests and pair keys. -/
def Profiled : Prop := Rows ∧ Numbers ∧ Orders ∧ Stored ∧ Paired
/-- Vectors, streams, weights, forms and digests. -/
def Valued : Prop := Vectors ∧ Streams ∧ Oracles ∧ Weights ∧ Forms ∧ Digests ∧ Packs
/-- Records, shares and key generation. -/
def Keyring : Prop := Recorded ∧ Shared ∧ Named ∧ Generates ∧ Hosts
/-- The sources and the calls of a batch. -/
def Prepared : Prop := Draws ∧ Starts ∧ Steps ∧ Finishes
/-- Enrolment, the hand-off, the sums of rows and the calls of a helper. -/
def Helping : Prop := Expands ∧ Hands ∧ Adds ∧ HelperStarts ∧ HelperJoins ∧ HelperHands
/-- The calls of a signer. -/
def Signing : Prop := ListSteps ∧ SignerStarts ∧ SignerTakes ∧ Signs ∧ SignerEnds
/-- The calls of the coordinator. -/
def Leading : Prop := Desk.Fields ∧ Desk.Batches ∧ Desk.Lists
/-- The calls of helpers, of the coordinator and of key generation return in the states that are reached, and draws end on rich streams. -/
def Returning : Prop := Joined.Flows ∧ Joined.RunsOn ∧ Joined.LeadsOn ∧ Joined.MakesOn ∧ Joined.Ends
omit X in
/-- The rules on items, and signatures. -/
def Ruled : Prop := OneUse ∧ Binds ∧ Names ∧ Approves ∧ Desk.Verifies
omit X in
/-- Honest values fit. -/
def Fitting : Prop := Field4 ∧ Agreed ∧ RowsFit ∧ PadsCancel ∧ FormsFit ∧ EnrolFit ∧ HandFit
omit X in
/-- Single functions of the model. -/
def Modelled : Prop := Model.Weighs ∧ Model.Terms ∧ Model.Rowed
omit X in
/-- The premises can be met. -/
def CanHold : Prop := KeysMet ∧ CrewMet ∧ ∀ [outside_tables.Ext], BatchMet ∧ SignerMet ∧ DeskMet
omit X in
/-- All claims. -/
def Claim : Prop := (∀ [outside_tables.Ext], Profiled ∧ Valued ∧ Keyring ∧ Prepared ∧ Helping ∧ Signing ∧ Leading ∧ Returning) ∧
  Ruled ∧ Fitting ∧ Modelled ∧ CanHold

end Refine.OutsideTables
