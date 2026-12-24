import Refine.Serac.Statement.Armed
import Refine.Serac.Statement.Attempts
import Refine.Serac.Statement.Book
import Refine.Serac.Statement.Dealer
import Refine.Serac.Statement.Families
import Refine.Serac.Statement.History
import Refine.Serac.Statement.Honest
import Refine.Serac.Statement.Joined
import Refine.Serac.Statement.Keygen
import Refine.Serac.Statement.Kits
import Refine.Serac.Statement.Labels
import Refine.Serac.Statement.Lengths
import Refine.Serac.Statement.Lifts
import Refine.Serac.Statement.Maker
import Refine.Serac.Statement.Nonces
import Refine.Serac.Statement.Once
import Refine.Serac.Statement.Terms.First
import Refine.Serac.Statement.Terms.Second
import Refine.Serac.Statement.Unseeded
/-! # The crate serac computes its specification

The namespace serac holds the translation of the crate, over those of mldsa, clmul, seed-engine, nunatak-cores and moulin-core.
The files of this folder write specs/serac.md as functions on numbers, bytes, the rings of Refine.SeedEngine and the vectors of
FIPS 204. Most claims say that calls of the code return and give the values of these functions: the reply, the refusal and the new state.
Read Profile, Order, Keys, Dealer, View, Noise, Cells, Items, Sign, Answer, the file on seals, Release, Pool, Party and Coordinator in this order, then Tables,
Lifts, Turns, Programs, Nonces, Kits, Attempts, Unseeded, Keygen and Maker for the batches, and Families. Once, Armed, Lengths and Honest speak of these functions alone,
and Labels also reads the model. Sources gives the draws of a release. Kinds, Joined and History follow whole runs, and Passes, which lies
outside Claim, says which programs the engine takes.

*No game is claimed.* The hashes are cSHAKE256, KMACXOF256, SHAKE256 and SHAKE128 themselves, but for the streams of a signer's noise, which are a
field of Ext. The engine is no instance of the model's. Terms and Book compare the messages after the message, and Join, Pass, Fail, drops
and signing at a signer, with MoulinCores. Terms also compares the bytes of deposits (Gives). Rounds of batches and inputs are not matched, and Book matches no deposit.
Terms ties no deviation, lift or coin of the model's profile to the code, and asks of deviation and lift only the bounds of MoulinCores.Profile.Ok. Several
files take the model's tests and tables as they stand.
*The build.* The crate is translated with its feature sealed, over the engine with firm and sealed, and all crates are read under the flag lean, which
ordinary builds do not set: there wipes and marks drop out, and moulin-core forms its tables where it reads them. Builds without sealed have no claim.
*The sealed form.* Profiles and keys are plain or sealed, and the claims read both forms as section 10 gives them. deal and take refuse a sealed profile
and the sealed start refuses dealt keys, while a new holder does not read the origin. The model has no seal, so
Honest and Terms speak of the top and the stages before their seals, and Unseals says that the coordinator reads just these messages, on the
digest and step of the signers. That a share fits one set of keys is shown for plain keys. A salt raises the count of sealed keys, but a share
fits them at each count and print, so only the engine's process stops a rollback, within one start. Callers start one process each time, read all keys
through it, put a clock or a count that no restore rolls back into the bytes for salts, admit the same sets and list all names that the process has held. No claim covers these duties, distinct counts along a run, what a seal
hides or what a copy of a holder can do. Sealed witnesses take marks of zeros and stop at Join, the first request or the top.
*Premises.* Words have 64 bits. Keys lie on all sets. Shares, new holders, take and both starts of key generation refuse keys that name a
family (OffFamilies, TakesString), and holds fails on them (HoldsString). Later steps on such keys are not claimed.
Tests compare with the caller's own arguments, so the caller takes the holders' ML-KEM keys, the key of the set-up's dealer and the digest of the key's dealer from its
record and the link, and lists all stored and erased names. A list of ML-KEM keys has under 2^31 strings of under 2^32 bytes (FewKeys). A dealer takes the terms from the reports on the named set-up and never from its profile, which no claim covers.
No witness shows a deal that ends in strings.
No claim says that keys of a firm set-up or of another list hold another digest of the holders, that a name fixes an origin, or that a stored share is never bound again. A draw below q or P returns if its stream holds enough such strings. Lists and counts lie under the stated
caps. The rules on items speak of names. A holder refuses a last digest that Knows finds in its memory, so no list of items, kits, pools or
attempts holds a name twice (Tidy, which reads no flight). That a spent name stays away while its attempt is open is not claimed along runs in which a digest repeats. A helper keeps no name of a batch of
nonces, nor in the second kind of kits, so it passes such a batch again and, in the first kind, sends its deposit again. One entry of a list to drop, which needs no approval, can make
a digest unknown, and after a holder's refusal the coordinator lists these names itself. That a name which
has left memory stays away lasts as long as no last digest of a batch repeats. At a holder a repeat needs a collision,
a salt whose input repeats (fresh bytes after another salt or another new, and in the sealed form print and count with them) or a party that is restored from a
copy; that fresh salts give new digests is argued in section 5 of proofs/seed-engine.md and not shown in Lean.
A copy or a restore is no step. The coordinator refuses a digest that it knows, which recorded messages give.
Party and Coordinator take the calls of a batch and of the relay as they return, with FitMade, FitNonces, FitKits, Plans, Ended and Sees,
and the keys and blinds of a release with DrawsSecrets. A round of the coordinator needs Armed, which StaysArmed keeps. The files on
batches take the calls of the engine as they return, on turns that do not halt. Joined shows that these premises hold in the states that
calls reach from new on shares, groups, keys and terms that fit. Sources, Kinds, Joined and History take laws on AES and on alignment
(Aes, Aligns). Book leaves the conditions of a pass to Due.
*Not shown.* How a caller answers Used (after take by holds, on the share under the kid that take has formed), and that a batch whose last digest is new to the run meets no such refusal. That Full bounds what a holder holds, and that the lists after a lost message name all that a signer keeps. That the engine takes the programs of nonces and kits on several slots, that the gates of its builder are true (Summing), and
that batches, keys and draws give the points that Honest and Terms take (Shared, Keyed, Marked). That runs keep Trailed, which Trails takes, or that the attempt which Trails gives is the one that Once advances. That the name of a release serves once, or
that f holders lack a piece of its keys. That one table of the model serves a whole run: Terms speaks of one message at a time, and its hand
pads are linear in 128 values for a pool and in 64 for a kit (one of them the pool's), where the model draws 256 and 64 apart. That a run
from new takes a round of a batch, passes one, or starts one on several slots. The rules other than History hold step by step, History
reads names and no values, and callers keep the caps on attempts and releases and the totals of batches.
*Outside.* The features lab and whitened, and firm plans of the engine (no program of this crate is firm),
the product of clmul by the processor's instruction, Keccak on eight lanes, time, wiping and the success of
allocation. The compiler, the translators and the models of Rust's library are trusted. -/
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP serac
variable [X : serac.Ext]

/-- A share shows its group and its number, and a group its key, t, A and tr. -/
def Shows : Prop := ∀ sh : key.Share, key.Share.impl.group sh = .ok sh.group ∧ key.Share.impl.me sh = .ok sh.me ∧
  key.Group.impl.pk sh.group = .ok sh.group.pk.deref ∧ key.Group.impl.t sh.group = .ok sh.group.t ∧ key.Group.matrix sh.group = .ok sh.group.a ∧
  key.Group.impl.tr sh.group = .ok sh.group.tr
/-- Section 2: rows, stored keys, the key test and the dealer. -/
def Stored : Prop := Rows ∧ Crews ∧ InBounds ∧ Shows ∧ Groups ∧ Vectors ∧ Shares ∧ AdmitsKeys ∧ Tests ∧ Deals ∧ TakesString ∧
  HoldsString ∧ HandsDigest ∧ OffFamilies
/-- The layer keys, tests and messages of sections 2, 4, 6 and 10. -/
def Messages : Prop := OnLimits ∧ OnViews ∧ Windows ∧ Cells ∧ Verdicts ∧ Digests ∧ Sends ∧ Checks ∧ Folded ∧ Statistics ∧ Deposits ∧ Answers ∧
  Opens ∧ Releases ∧ Unlocks ∧ Seals
/-- A share whose profile is no row makes no party. -/
def NoRow : Prop := SeedEngine.Words64 → ∀ share keys, ¬ Row share.group.profile → party.Party.new share keys ⦃ r => r = .Err .Order ⦄
/-- The public calls of a holder, and its memory. -/
def Holders : Prop := Orders ∧ Pools ∧ Recalls ∧ Whole ∧ NoRow ∧ Starts ∧ Joins ∧ Rounds ∧ SignsAll ∧ Unseeded ∧ SaltCounts
/-- The public calls of the coordinator. -/
def Coordinators : Prop := Founds ∧ Coordinates ∧ Asking ∧ Hosts ∧ Verified
/-- The batches of sections 3 to 5. -/
def Batches : Prop := RunsTables ∧ DrawsTrue ∧ TablesDraw ∧ LiftsTrue ∧ Noises ∧ Nonces.Starts ∧ Nonces.Steps ∧ Kits.Starts ∧ Kits.Steps ∧
  Attempts.LaysOut ∧ Attempts.Starts ∧ Attempts.Steps ∧ Attempts.Sees
/-- Key generation with no dealer, in both forms. -/
def Generates : Prop := Keygen.LaysOut ∧ Keygen.Starts ∧ Keygen.Steps ∧ Keygen.Hosts ∧ Keygen.TrueValues ∧ Keygen.Begins ∧ Keygen.Ends
/-- The rules on items, and single use. -/
def Rules : Prop := SpentOnce ∧ Leaves ∧ Tidies ∧ StaysTidy ∧ Once ∧ StaysArmed ∧ ServesOnce ∧ Labels
/-- Honest messages fit, and add up. -/
def Honest : Prop := Lengths ∧ Deposited ∧ Agrees ∧ TrueSums ∧ Unseals ∧ ReleaseOpens ∧ AnswerOpens ∧ Finishes
/-- Messages and steps, compared with the model. -/
def Modelled : Prop := (Terms.Meets ∧ Terms.Digits ∧ Terms.Even ∧ Terms.Tables ∧ Terms.Forms ∧ Terms.Second.Sends ∧ Terms.First.Sends ∧
  Terms.First.Checks ∧ Terms.First.Gives) ∧ Model.Joined ∧ Model.Keeps ∧ Model.Drops ∧ Model.Joins ∧ Model.Passes ∧ Model.Signs

def Claim : Prop := (∀ [serac.Ext], Stored ∧ Messages ∧ Holders ∧ Coordinators ∧ Batches ∧ Generates ∧ Sources ∧ Joined ∧ History) ∧
  Rules ∧ Honest ∧ Modelled

end Refine.Serac
