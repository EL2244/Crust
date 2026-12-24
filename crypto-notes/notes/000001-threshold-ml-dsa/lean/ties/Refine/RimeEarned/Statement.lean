import Refine.RimeEarned.Statement.Credit
import Refine.RimeEarned.Statement.HostCalls
import Refine.RimeEarned.Statement.HostDuties
import Refine.RimeEarned.Statement.HostRuns
import Refine.RimeEarned.Statement.FixedCalls
import Refine.RimeEarned.Statement.PiecesCalls
import Refine.RimeEarned.Statement.GroupsCalls
import Refine.RimeEarned.Statement.GroupsDealCalls
import Refine.RimeEarned.Statement.GroupsRunCalls
import Refine.RimeEarned.Statement.Sums
import Refine.RimeEarned.Statement.Kept
import Refine.RimeEarned.Statement.Seated
import Refine.RimeEarned.Statement.Guards
import Refine.RimeEarned.Statement.Paired
import Refine.RimeEarned.Statement.Runs
import Refine.RimeEarned.Statement.KeyRuns
import Refine.RimeEarned.Statement.ShownAtOpen
import Refine.RimeEarned.Statement.FixedHeld
/-! # The crate rime-earned computes its specification

The crate is translated to Lean by Charon and Aeneas, in the build without the feature trial-rows, which the crate's own tests do not run but code/experiments/earned-without-lab does in part, and with
the macro wiped! read as its body (Rust.RimeEarned and the seven further folders of this name). The claims say that its calls
return and compute the steps of specs/rime-earned.md at its nine rows, whatever functions answer the calls of the hashes and of
ext.rs, if these calls return values of the standard lengths. Incoming bytes are free, but inputs of free length have under 2^31 bytes, lists that a caller fills
have under 2^30 items (2^16 for the keys of a description on small groups), one name of a key has one row (Fit, Fits, rowOf) and, in histories of the host, one did and tr (keyOf),
tallies with the label of a search were counted under its row or are parts of it, and the draws by rejection on small groups find
enough values in their streams. Lean holds games with earned responses for forms with no lever (RimeEarned) and, with
levers, at the rows 1, 2 and 5 (RimeCapped.Levers.Earned), and none at the other six rows. Only their machine of credits
carries over. No claim joins the crate to these games, and no claim here bounds forgery.

To read: Statement/World, Tests, File, Public, Session and Coordinator write sections 2 to 4 and 8, Host writes out host.rs, the
sample host for section 10, with choices that section 10 leaves open, and Fixed, Pieces, Groups, GroupsDeal and GroupsRun write sections 5
to 7. Values and Signer say how the crate's values are read, and the files that end in Calls hold one claim for each call. Credit
ties the calls to the machine of credits, HostBound, HostOnce and HostDuties hold claims on the histories of one host of the
specification, HostHistory carries the counts, the replies and reachability to the translated calls, Bodies says what the hashes
compute, Sums, Guards, Seated, Paired, Kept, Shown, ShownAtOpen and FixedHeld hold facts on sums and on tests in memory (Session has no line for the tests on the set of a state and on the parties of the masks, which pass on states that calls made, none for the check value of a kept rest, which passes on processes that calls made, and none for Paired and Shown, which IsSigner and IsGroup take as passed, so Host has none for the end after a fault at Commit), and Runs, KeyRuns and HostRuns hold the witnesses.

States are values here. That a state is used once outside the sample host, that a process is not copied and takes one call at a
time, that the caller names accounts truly, that marks are tested and kept, that runs and deals are counted, that a run
which comes back from (V2) is dropped after a set time, that replies of a false length are dropped and the others to such a run rationed, that the relay gets only messages of its own run in round 1, and on a fixed set in round 3, that dates and names
of processes never repeat, that rations keep the sum of attempts under 2^44, that limits of a host hold the stock of sessions,
that installs are rationed, that clocks read true, that the first Commit under a key waits for a later second than its date outside
the sample host, that this host gets now from the clock of this date, that a mark is written before each load and start and is taken back only after another result than a fault, that a description which lacks the own public keys of the party or the dealer is refused before this mark, that a fault ends all processes and leaves a mark, that a coordinator ends a session by time, that approvals are the owner's, under a name from the own load on the description that is meant, that stores are filed as section 10 says, that the seed of Rate is drawn after the file came, a file that fails is dropped and the files of one maker are bounded, over restarts too and with makers that the caller admits, and that
fresh bytes, other seeds and host keys are fresh and secret rests on Rust's moves and on the caller, and no claim shows it. A fault of
memory has no place in the model but for three changes in a run on pieces (PiecesCalls), so the tests on held values, guards, second draws and second derivations always pass on what
calls made. Guards shows the first two on other values, for a new rest (FixedHeld on a fixed set) and for a run on small groups, FixedCalls and PiecesCalls show the guards of their runs, Paired shows the test at the head of each step, Seated the test on the set of a state (not on the parties whose masks were added), Kept the test on a kept rest (not that Open hands its fault on), ShownAtOpen the test on the sum shown, and no claim shows that the sample host ends on the faults of the last four, or
that the tests on memory at the end of a load or of the making of a group, the opening of the own box at a certification, the guard of a deal, the tests of gid on the key that each step finds and before a new rest is kept, the second test Paired in Reveal and Sign, the second draws and derivations of a run or a load, or two of the dealer's four tests on its shares, are run. Kinds of refusal are those of the crate, in which a signer names the
coordinator at its own place in (C1) and at a seed that fails its digest in (C3) or (C7), and a reader of a description on pieces names the place of an invalid
key. ExpandA, tr, ML-DSA.Verify of the coordinator and the hashes Hk and H_x run on SHAKE itself, ExpandA and Verify with loops cut at the bounds of the crate
mldsa. No claim
says how often a key check passes or a session signs, that a file serves, that the samplers and Admit are sound, that the
coordinator names no honest party, a signer no honest coordinator and (V4) no honest party, that no message of others brings a fault about (a false description can), or that honest runs end or agree on a key. No witness reaches a pass of Rate, a signature, the end of a host,
or a sure pass of Take, a load, a rest of a loaded store, a Deal or round 3 on small groups, or a whole key generation in ML-DSA-87's format. Outside stay the compiler,
the translators, the models of Rust's library and of num-bigint, ML-KEM-1024 with its four wrappers in ext.rs, the maker of files,
the rows and hooks for tests, the derived Debug and comparisons, allocation, the size of the stack, timing and wiping. -/
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Rust
/-- The claims on heads and files, on the process and on a party in a session. -/
def SessionClaims [rime_earned.Ext] (φ : Fns) (S : States) : Prop := FileClaims φ S.file ∧ ProcessClaims S.proc ∧ EndClaims S ∧
  ∀ y p, S.proc y p → ∀ account, PartyClaims φ S y p account
variable [rime_earned.Ext]
/-- Rows, heads, files, the process, the six steps of a party and Expire. -/
def Signs : Prop := ∀ φ, Computes φ → RowClaims φ ∧ ∃ S, SessionClaims φ S
/-- The coordinator of a session. -/
def Coordinates : Prop := ∀ φ, Computes φ → ∃ B D, FileClaims φ B ∧ NewClaims φ B D
/-- The sample host, whose process is read as in the claims on sessions. -/
def Hosts : Prop := ∀ φ, Computes φ → ∃ S H, SessionClaims φ S ∧ (∀ y h, H y h → HostClaims φ S.proc H y h) ∧
  ∀ machine label (l : rime_earned.host.Limits), rime_earned.host.Host.new machine label l
    ⦃ (H · (.new (bytes machine.val) (bytes label.val) ⟨l.accounts.val, l.sessions.val, l.files.val, l.bytes.val⟩)) ⦄
/-- On the states of these claims, the calls keep the machine of credits. -/
def Earns : Prop := ∀ φ, Computes φ → ∃ S, SessionClaims φ S ∧ CreditClaim S
end Refine.RimeEarned
