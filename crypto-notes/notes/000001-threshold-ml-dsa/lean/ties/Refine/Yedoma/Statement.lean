import Refine.Yedoma.Statement.AddersValues
import Refine.Yedoma.Statement.BatchForms
import Refine.Yedoma.Statement.Code
import Refine.Yedoma.Statement.Coordinated
import Refine.Yedoma.Statement.Families
import Refine.Yedoma.Statement.Holds
import Refine.Yedoma.Statement.Import
import Refine.Yedoma.Statement.Joins
import Refine.Yedoma.Statement.KeygenSafe
import Refine.Yedoma.Statement.KeyLines
import Refine.Yedoma.Statement.Linked
import Refine.Yedoma.Statement.Picked
import Refine.Yedoma.Statement.Small
import Refine.Yedoma.Statement.Sealing
import Refine.Yedoma.Statement.StepForms
/-! # The crate yedoma follows its specification

The namespace yedoma holds the translation of the crate. The files of this folder write specs/yedoma.md as functions
and as steps over the calls of the engine on seeds. The claims have three forms. The code *follows* a step: it makes the same calls of
the engine in the same order, and gives the same answer, refusal and state. A step *returns* on all bytes and keeps an invariant, so
that no call panics. And some steps give functions of the model ExactSeeds: the rows of circulant codes, the circuits, the
sorting, the count of hints, nonces and one-hot vectors, the forms that a party gives in a run, the rules on items and the schedule of
a run. The other sums of a batch are stated as formulas, and no claim names the model's batch as a whole.

keep, test_copy, holds, handed, matched and sign_and_tell have claims of their own (Copy, Again, Handed, Release), outside Claim. So have the forms of a run in the model on slots (OnSlots); the forms in Claim are those of the model with one slot.

*No game is claimed.* The model speaks of an ideal engine, and no theorem carries its bound to the code.
*The sealed form.* The crate is read with the feature sealed, over the engine with firm and sealed. Builds without sealed have no
claim. All claims hold for plain and sealed profiles, and the steps name guards, pick senders, seal Low and draw sealed salts as section 10
says. Under Laws each plan of a sealed profile has its guards, a batch or key generation starts on sealed keys alone, and a flat and fixed
run calls Low under the word of its program, which on the engine's code seals these places (SealsLow). A holder tests its caller's list of guards at Join and not at Start. The model has no seals and no guards, so its ties read a sealed profile as one with no round of
approval. On slots the crate refuses such a profile in the plain form. There the model shows Top only after all honest approvers have
started, while the code packs Top among all online parties and leans on the engine's seal on packed places, which no claim here covers.
No claim says what seals hide, that counts differ across the keys of one process, or how many copies a name bears. Shares take keys at each
count and print, so the caller stops a rollback: it makes one process at each start, reads all keys through it, and stores no share under
a name that this process holds or has held. The count begins again at each start, so the 64 fresh bytes of a salt must not repeat across
starts. A holder refuses sealed keys under a plain profile, and no claim shows this of the start of a batch alone, nor that this start or the join of a key generation refuses a salt without the print of the keys.
*Premises.* Words have 64 bits. Keys, plain or sealed, have the form that the engine's calls give on all sets (Either). Shares, new holders, take and Keygen::new refuse keys that name a family (OffFamilies), Keygen::sealed has no such test since the engine seals no such keys, later steps on them are not claimed, and the crate does not test the rest of the form. The programs, runs and relays of the engine are outside calls. The claims that the code follows hold
for all such calls. The claims that steps return, and those on accepted requests, reached states and true replies, need Laws.
Joined.Claim shows that the engine's translated code meets Laws, with AES and alignment as outside calls and on dense streams (Dense, which is
not proved of the hashes and is false of a random oracle). It reads the engine with the limits of Refine.SeedEngine (clmul in software, Keccak on four lanes, the loop of counter mode inside the law on AES,
no depth of recursion), and does not show that the engine takes a program of this crate. Its sight reads no rule and no tie off a plan, so
the claims on panics reach the code and the clauses on values do not. Most claims that play no run take Laws whole, with these premises. Claims on values also
take values that meet the rule of each call (Agree) and, in a batch, hold the lists of lanes that the program fixes, numbers
that add up to their sides (Tied) and sets that entered their sources (Entered). The tests on origins, holders, owners, names and terms compare with the caller's own
arguments, so the caller takes the dealer's key and the holders' ML-KEM keys from its record, names a dealer to the engine by Origin::of on this key, takes the owner's key from the link, and lists the names of all keys that it has stored
or erased. An owner takes the terms from the reports on the named set-up and never from its profile, which no claim covers.
The caller also bounds the batches that a holder joins and
the calls of a coordinator and does not raise its counts, a key generation meets no keys with the digest of its own and another number, and streams
hold enough strings under q and p.
On plain keys a holder refuses only the salt that it gave last, new forgets it, and key generation has no such test.
The caps are 2^31 strings of 2^32 bytes in a list of ML-KEM keys (FewKeys), 2^32 batches at a holder, 2^40 calls of a coordinator, and a size under 2^30 with 2^24 lanes to a vector and 2^28 rounds in a program.
*Not claimed.* That a share admits keys once, which rests on the store and on that list, since a writer of the store can bind a share to
any origin and keys. That the digest of a string or of a stored key, which has no key, stops a writer on the link or of the store. That the coordinator's cap keeps holders under theirs. That keys of a set-up among other holders, of a firm set-up or from a dealer hold another digest of the holders than that of the caller's list, since the test reads one field of the keys. That a name fixes an origin, that digests of shares and keys do not collide, that values are those of replies, that Agree and Tied hold on each net, that an honest run signs or makes a key, and that
nonces are fresh. Senders of places, the rows that a check covers, the pass of a batch and the names of streams have no tie to the model.
No witness shows a split that gives strings.
*Outside.* The counts of kept bits and of rounds in sections 1 and 4, which tests check, the places and payloads of a part that passes
a cap, the features lab and whitened, also of the engine, firm plans of the engine, time, wiping and the success of allocation. The compiler, the translators and the models of Rust's
library are trusted. -/
namespace Refine.Yedoma
open Deal Pieces Keygen Sign

/-- Profiles, sets, codes and shapes. -/
def Settings : Prop := OnProfiles ∧ OnSeals ∧ ProfileOfModel ∧ OnSets ∧ OnShort ∧ OnCodes ∧ Mixes ∧ RowsOfModel ∧ Shapes ∧ Rows
/-- The binary circuits, on any program and on the engine. -/
def Circuits : Prop := MembersFollow ∧ AddersFollow ∧ AddersHold ∧ LinesFollow ∧ LinesHold ∧ LinesTie ∧ SortFollows ∧ SortHolds ∧
  BuilderFollows ∧ BuilderClear ∧ BuilderKeeps
/-- Orders, requests, the pool of items and the public tests. -/
def Items : Prop := OnOrders ∧ OnRequests ∧ StartReads ∧ PoolReads ∧ PoolChanges ∧ PoolKeeps ∧ RulesOfModel ∧ Tables ∧ CountCalls ∧ CountsAsModel
/-- A batch: its dealing, its program, and the steps of a preparer and of the coordinator. -/
def Batches : Prop := OnLanes ∧ DealBuilds ∧ DealPlays ∧ DealLasts ∧ DealBuilt ∧ DealPlayed ∧ PiecesFollow ∧ PiecesReturn ∧
  LayoutFollows ∧ RepliesFollow ∧ LayoutReturns ∧ RepliesReturn ∧ LayoutTrue ∧ BatchFollows ∧ WatchFollows ∧ BatchReturns ∧ WatchReturns ∧
  StartsOwn
/-- What a batch computes on values that meet the rules of its program: lines are the sums of their residues, places and digits take lines of their own, and the
sums of a preparer meet the stated formulas. -/
def Sums : Prop := LinesTied ∧ MixesRows ∧ GatesTied ∧ PicksFresh ∧ NonceForms ∧ RoundingForms ∧ SlotForms ∧ GateForms ∧ StepForms
/-- Stored keys, import and key generation. -/
def Keys : Prop := OnGroups ∧ OnShares ∧ OnImports ∧ ImportCompletes ∧ KeygenFollows ∧ ProgramReturns ∧ KeygenReturns ∧ KeyForms ∧
  KeyLines ∧ JoinsOwn ∧ OffFamilies
/-- The program of a run, and what a party gives in it. -/
def Signing : Prop := ScriptFollows ∧ ScriptReturns ∧ ScriptWaits ∧ ScriptAsModel ∧ GiveFollows ∧ GiveReturns ∧ GivesForms ∧ GivesDots
/-- The holder. -/
def Holders : Prop := PartyFollows ∧ PartyReturns ∧ PartyRuns ∧ StartsAsModel ∧ JoinsAsModel ∧ Readable ∧ ApprovesOnMacs ∧ HeldAsModel ∧
  SealedHolder ∧ Joined.SealsLow ∧ FreshSalts
/-- The coordinator. -/
def Coordinates : Prop := CoordinatorFollows ∧ CoordinatorReturns ∧ CoordinatorRuns ∧ PlansFit ∧ SignsValid ∧ SignsBegun
/-- All claims, with those on the engine's code. -/
def Claim : Prop := Settings ∧ Circuits ∧ Items ∧ Batches ∧ Sums ∧ Keys ∧ Signing ∧ Holders ∧ Coordinates ∧ Joined.Claim

end Refine.Yedoma
