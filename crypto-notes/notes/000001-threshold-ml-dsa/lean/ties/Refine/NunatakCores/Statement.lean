import Refine.NunatakCores.Statement.Armed
import Refine.NunatakCores.Statement.BatchParts
import Refine.NunatakCores.Statement.BatchSafe
import Refine.NunatakCores.Statement.Cores
import Refine.NunatakCores.Statement.Families
import Refine.NunatakCores.Statement.Honest
import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Statement.Joined
import Refine.NunatakCores.Statement.Keygen
import Refine.NunatakCores.Statement.Maker
import Refine.NunatakCores.Statement.Model
import Refine.NunatakCores.Statement.Parts
import Refine.NunatakCores.Statement.Party
import Refine.NunatakCores.Statement.Passes
import Refine.NunatakCores.Statement.Runs
/-! # The crate nunatak-cores computes its specification

The namespace nunatak_cores holds the translation of the crate, over those of mldsa, clmul and seed-engine. The files of this folder
write specs/nunatak-cores.md as functions on numbers, bytes, the rings of Refine.SeedEngine and the vectors of FIPS 204. Each claim
says that calls of the code return and give the values of these functions: the reply, the refusal and the new state. Read Profile,
Cores, Model, Values, View, Keys, Import, Pads, Sign, Items, Pool, Party, Runs, Coordinator, Armed and Honest in this order, and then Circuit, Layout,
Passes, Parts, Forms, Batch, BatchParts, BatchSafe, Joined, KeyProgram, KeyHost, Keygen, Maker and Families, which stand on the statements on Program,
Run and Relay of Refine.SeedEngine.

*No game is claimed, and no correctness.* The games of this signer in NunatakCores, over an ideal functionality, are not joined to these claims. No claim says that a batch or a key generation leaves
true values, that the gates of a program are lawful, that the tests imply those of FIPS 204 or that an honest run ends in a signature.
Verified holds since the coordinator tests each signature. A wrong constant in code and statement alike would meet all claims. Model
compares the chains with MoulinCores.Engine, whose Lemma 3 applies to blocks of the coarse form alone.
*The build.* The crate is translated with its features parts and sealed, over the engine with firm and sealed. Builds without sealed have no claim. This build has no whitened streams, so their refusal in section 2 has no claim.
*The sealed form.* Profiles and keys are plain or sealed, and the claims read both forms as section 9 gives them. A salt raises the count of its
keys, but a share fits its keys at each count and print, so only the engine's process stops a rollback, within one start. Callers start one process
each time, read all keys through it, put a clock or a count that no restore rolls back into the bytes for salts, admit the same sets and store no share under a kid that the process has held. No claim covers these duties, distinct counts
along a run, what a seal hides or what a copy of a holder can do. Sealed witnesses take marks of zeros and stop at Join or the first request.
*Premises.* Words have 64 bits. Keys lie on all sets of f holders, with a name that fits their origin (Either). Shares, new holders, the import and
the start of plain key generation refuse keys that name a family (OffFamilies, TakesString), and later steps on such keys are not claimed. That a share admits keys once rests on the callers of bind and is not claimed. Tests compare with the caller's own
arguments, so the caller takes the public keys of dealer and holders and the digest of the owner from its record and link, and lists all kids that it stored or erased. The tests compare digests, so they tell other keys off a collision. No claim shows that a firm set-up has another digest of the holders.
An owner takes the terms from the reports on the named set-up and never from its profile, which no claim covers.
No witness shows a split that gives strings, an import that gives a share or a batch that reaches its pass, with a known digest or another. A draw below q returns if its stream holds enough such strings. Lists and counts lie under the stated
caps. Calls that run the engine take a cipher as an outside call that computes a fixed function (Aes, Aligns). Party and Coordinator
take the calls of a batch as they return, and Joined puts in those of Batch. Party takes the draw of a salt as it returns, and Salts and Seal.Salts of
Refine.SeedEngine give it on all keys. Single use is shown for names, not for values. At a holder
it lasts as long as each batch ends with a new digest, which fails at a collision, if the input of a salt repeats (fresh bytes after another draw or a new start, and in the
sealed form print and count with them) or if a Party is copied or restored. A pass refuses a digest that memory or the request still names, and
cannot see names that have left. The coordinator can make them leave, by its list in the call for salts and by closing attempts, so this test keeps the form of memory and gives no single use against a lying coordinator.
Join and request test for room within 8,192 entries, each on its own count. That memory then stays within this count along a run, that Join finds room where request did, that the names which the coordinator lists as unknown are the spent ones, that each attempt which leaves the list of those to close was sent its Close, or that the attempt ahead never waits alone is not claimed.
*Outside.* The forms of clmul on the processor's instruction (the default feature instruction), Keccak on eight lanes, the features lab and whitened,
firm plans of the engine (no program of this crate is firm), time, wiping and the success of allocation. The feature parts changes visibility
alone, and two helpers that it shows, weighed and new_items, have no claim of their own. The compiler, the translators and the models of
Rust's library are trusted. -/
namespace Refine.NunatakCores
variable [X : nunatak_cores.Ext]

/-- Section 1 and the slots of section 8, with numbers and their bits. -/
def Profiles : Prop := Rows ∧ ReadsProfile ∧ Numbers ∧ Chains ∧ Slots ∧ OnRoles ∧ Panels ∧ Modelled ∧ CoarseOk ∧ Places ∧ Lanes ∧ Bits ∧
  MakesCores ∧ SizesCores
/-- Section 2 and Algorithm 5. -/
def Stored : Prop := OnSlots ∧ Groups ∧ Shares ∧ AdmitsKeys ∧ Records ∧ Splits ∧ TakesString ∧ Rebuilds ∧ OffFamilies ∧
  (∀ sh, nunatak_cores.key.Share.impl.group sh = .ok sh.group ∧ nunatak_cores.key.Share.impl.me sh = .ok sh.me) ∧
  ∀ g, nunatak_cores.key.Group.impl.pk g = .ok g.pk.deref ∧ nunatak_cores.key.Group.impl.tr g = .ok g.tr ∧
    nunatak_cores.key.Group.matrix g = .ok g.a ∧ nunatak_cores.key.Group.impl.t g = .ok g.t
/-- The tests and messages of section 4. -/
def Steps : Prop := OnLimits ∧ OnViews ∧ Digests ∧ Sends ∧ Lengths ∧ Checks
/-- Requests and memory. -/
def Memories : Prop := Orders ∧ Pools ∧ Whole ∧ Counts ∧ Knowing
/-- The public calls of Party but sign_and_tell. -/
def Holders : Prop := Starts ∧ Joins ∧ Rounds ∧ Signing ∧ Reports ∧ SaltCounts
/-- The public calls of the coordinator. -/
def Coordinators : Prop := Founds ∧ Coordinates ∧ Hosts ∧ Verified ∧
  ∀ c, nunatak_cores.coordinator.Coordinator.impl.approvers c = .ok c.approvers
/-- The rules on items, the order of steps, and single use of names. -/
def Rules : Prop := SpentOnce ∧ Leaves ∧ Once ∧ Stops ∧ InOrder ∧ Logged ∧ StaysArmed ∧ SpendsOnce
/-- The messages of signers and the sums of the coordinator fit one another. -/
def Fitting : Prop := Symmetric ∧ Cancels ∧ Complete ∧ Finding
/-- Algorithm 4, in both forms. -/
def Generates : Prop := Keygen.Programs ∧ Keygen.Starts ∧ Keygen.Hosting ∧ Keygen.Steps ∧ Keygen.Safe ∧ Keygen.Begins ∧ Keygen.Makes
/-- Adders and the program of a batch. -/
def Laid : Prop := RunsCircuits ∧ Adding ∧ LaysOut ∧ RunsParts ∧ Passes
/-- The calls of a batch, and what a pass leaves. -/
def Prepared : Prop := Prep.Starts ∧ Prep.OnWatch ∧ Prep.Steps ∧ Prep.Safe ∧ Prep.Leaves ∧ Prep.Transposes ∧ Prep.Deals ∧ Prep.Places ∧
  Prep.Unseeded

def Claim : Prop := ∀ [nunatak_cores.Ext],
  Profiles ∧ Stored ∧ Steps ∧ Memories ∧ Holders ∧ Coordinators ∧ Rules ∧ Fitting ∧ Generates ∧ Laid ∧ Prepared ∧ Joined

end Refine.NunatakCores
