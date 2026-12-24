import Refine.MoulinHelpedSealed.Keys.Statement
import Rust.MoulinHelpedFile.Funs
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Statement
/-! # The sealed game of helped Moulin on the code, with key generation and resharing on keys that corrupt members choose

The attacker holds the network, the coordinator and at most f parties of each committee of N ≤ 128, where 1 ≤ f < T and 2 f < N, with the small parameter set. These are corrupt from the start. At honest parties it makes the public calls of
sealed key generation and sealed resharing from T or more parties, each with its tag test, of sealed batches with their deposit, of online phases in four and in six rounds, and of the phase that signs a key file: it names the task, the period and the seed of each draw, copies any process
between two calls, and starts new ones. It gives the bytes of committees: at each start of a key generation those of the committee, at an old party of a resharing those of the new committee, and at a new party both. The keys of corrupt members and
the 96 free bytes are its own, anew at each start, and two honest parties may get different bytes. The code reads these bytes, and refuses another form, equal keys and a partner's key that fails the test of the KEM. A share keeps its committee, and a
store also shows its bytes. The oracles are drawn whole, and a call that does not return is a win, where allocation never fails. A forgery or a found secret costs what it costs in the game on bytes.

*What stands in the goal.* A win counts only while each session has a good party, the caps hold and each new party starts on a public part that an honest party had stored under the name in the task. The good party is an honest party whose calls lie
on one line: a signer in a batch, any member in a key generation, and an old or a new party in a resharing, where an old party takes calls through round 6 alone. Helpers count for nothing in a batch, so at f = T - 1 a batch bears no fork of its one honest signer.
`Borne` takes e forked signers of a batch, e' forked members of a key generation, and e old or e' new parties of a resharing, where f + e < T and f + e' < N in each committee. These conditions range over all sessions of all keys and committees, so the attacker
can void the claims for all keys: by copies, or by two starts on one seed and period that take one first reply, at each party that can be the good one of one session (four steps at one honest signer at f = T - 1), by about 2^24 steps at one honest machine against the cap of 2^23 identifiers of key generation (2 (c + 1) steps at a smaller cap c),
or by one start on a public part that nobody stored. The cap on resharings has no upper premise and need not bind. A second confirm at a restored process is a
fork too, and so is a copy that only drops, once it and another process have taken that step under one identifier. `Unhit/Statement` takes the budget out of the goal
for attackers that copy no process and repeat no draw, and `Unhit/Approved/Statement` the caps and the trust too, for a caller that makes two ideal tests and spends approvals. A message is excused if all honest parties among some T members of a
committee that stores the key approved it, with these signers and one list of attempts, under the same key generation and the same public key. At f = T - 1 this is one approval, also by a member that stored nothing.

*Moves.* A move goes to a committee of the set-up alone and needs no approval there. The crate's call takes any committee, so the refusal of the caller is the whole guard, and at f = T - 1 one honest old party hands the key on. No test relates T or f of two
committees, so each key is as safe as the least committee. Each committee lies within its bound f, targets of moves too, so what an approval of a move guards is not tested. No machine sits in two committees, each refresh spends one of 256 committees, a
key may move back, and old shares are not erased and stay in use. The trust in a public part stands for the key file and for the comparison of keys by the operators, and neither this caller nor the code tests it. `Filed/Statement` derives the refusal of other starts from key files, behind an ideal caller that still reads keys and identifiers from all stores. `Careful/Statement` states the bounds for a caller that makes it an ideal test, so that a refused start does not end them, and `OnBytes/ChosenMoves/Gate` bounds on bytes a store that comes too early. The trust also fixes the
identifiers of the run and of the first key generation and the number of the committee, which no bytes hold and no operator compares, so the caller must get them from the trusted source. An old party hands on a share that it stored, so a misled old party, or one on a planted share, cannot be played.
Once one honest new party has stored, approvals in its committee excuse a message, and those in the old committee still do. A refresh to the same machines is refused. No claim says that a history of the specification with a move is a run of this game.

*The caller* keeps the duties of the game without key runs on tasks, approvals, helpers and failures, and these. It shows all aborts but complaints, and an empty last message, as silence, and refuses strings of 2^60 bytes or more, or 2^58 for a key file.
It calls sign_long at a signer and help_long at a helper, by the task. So the bounds do not read the code's test of the role in six rounds, which
`ChosenMoves/Roles` claims, nor its tests that a phase belongs to the batch, that a share is whole, that a committee has the crate's form at a start, that an
old party has the index of its share, and that the share and the request given for a key file fit the batch (`ChosenMoves/Files` has a claim on these two; the
caller always gives the share of the batch, and one that gives another is outside). A key run starts only on bytes that hold the threshold, the size and the
bound f of the committee in their role (the machine's own, the
old one of the named part, or for an old party a committee of the set-up) and, at the place of each honest member, that member's true key. This test stands for the approval of a description by the operators, and it binds each honest key to one
committee. No party can make it, for T, N, f or the keys of the others, and the code, which finds its own place by its key, answers a start on other bytes. A caller meets it for the keys by a channel that proves each member as the sender of its key. By reading, a machine that starts a
key generation, or hands its share on, beside keys of the attacker alone gives the attacker that key or share, so one lapse loses it. The caller of an old party finds the share by its name and the new committee by these keys. The caller of a new party takes
the public part that the network names: a name of 64 bytes, the old committee, the seed of the matrix and the vector t. Of the old description the keys at corrupt places and the free bytes are the attacker's, and no claim says that it is the stored one.
The caller writes each share that a call returns, reads it back and sends the message, all in one step here. It keeps the identifier of the first key generation beside the share and matches approvals on it, where the crate names the stored sharing.
It gives the last reply of a key run to confirm and says one byte if it passes, gives a key run nothing but replies, drops one that has failed and an old party after its last message in round 6, and shows each abort as silence. It makes the calls named here and no
other on a share, its pair keys, a batch, the seed of the KEM key or the hedge: so no run without the layer, no spend, no call of unsealed, of the inner runs or of pairs::decapsulate, and none of the calls for crates above.
It signs a key file by sign_own_file, in four rounds alone, where the specification and the crate also allow six, and never calls sign_key_file or the calls for a key file in six rounds. The caller picks the batch and gives the share on which this batch started. It forms the report on this share with the old name
from the report that the network names, forms the request from the identifier of the batch, the attempts and this report (by `ChosenMoves/Files`, a caller that passes on the request of the network, and matches its approval on the attempts there, answers as this one or is refused; this step is by hand, up to the chance of that claim and for calls that return), refuses another report, and at a signer asks for the approval of 255 and the hash of the report with these attempts. This approval needs no byte after confirm and excuses a file on any report, and at f = T - 1 one honest approval gives a file. So no claim says that
a file shows a whole sharing, or how many parties stored. No machine reads, writes or shows a key file, none stores or shows a report, and the driver in the
crate's folder support lies outside. An approval names the signing set and the attempts, and not the kind of phase, where
the crate asks for the message and the sharing alone. A caller of the crate's kind meets this if it approves at the first request, at up to twice the steps, so
2^58 steps (by hand). An approval excuses also if no machine acts on it, and none expires. So do approvals on which honest signers began on different batches or
in different kinds, where the games of proofs/resets-moulin-majority.md count a forgery.

*Descriptions.* Many descriptions, key generations and moves may share one set of honest keys, also after a share was stored, and they count against the caps. All share the keys, hedges and places of the honest members, so new honest keys lie in
another committee of the set-up or in another instance of the game. Places are fixed before keys, so a committee ordered by its keys is outside, and a machine never takes a place that copies its key. A corrupt place may list the key of an honest machine
of a third committee, which runs there. No claim says on which description a key was made or moved. The tests on order numbers and on a disk with no share are absent.

*The KEM and the oracles.* Each machine has a uniform seed for its ML-KEM key and a uniform hedge, which serve nothing else. Corrupt machines still get a seed, which no step reads. ML-KEM is not translated code. It has the lengths of ML-KEM-1024 under each
key that passes its test, honest keys pass it, its calls are taken to return on each string and to refuse exactly where the test fails, and so a panic of ML-KEM on a chosen key is outside. The relay, the reduction and the solvers run the test and
encapsulation on strings of the attacker at no counted cost, so the terms are read for a KEM that is cheap on all strings and shows no honest secret there. Its hashes count as apart from H, Hash, XOF and PRF. Hashes, streams and secrets of the code are
hand-written models, allocation never fails, and each stream of ExpandA is full, with no term. The tie weights have an oracle of their own, so an attacker with XOF alone pays two calls for one at their label.

*The terms of the KEM.* With a start at each step they lead beside the key-only term, which is not computed. It is to be read for each key at the work of the
forger, which holds that of the relay, and at 2^23 keys it leads. By the linear rule for lattice attacks in security/margins.md, a heuristic, in the model
Gates with a call as 2^18 gates, it is about 2^-58 for one key and 2^-35 for 2^23 keys at 2^128 classical calls, or 2^-34 and 2^-11 with the blocks of the
relay, where it is void from about 2^139 calls. In the model Core the last three figures are 2^-29.5, 2^-6.5 and 2^134.5. In the model Depth 2^40, whose depth
counts
gates and not layers of calls, it is about 2^-20 for 2^23 keys (2^-17 at eight calls for each call), and void from about 2^124 calls with the relay. The figures
with the relay, and those at the work of the forger and the solvers,
take indexed tables and one pass over each stream, a form that is not written. As written the relay alone takes over 2^47 steps for a call on a stream of a pair or on a
pad, which at one gate a step voids the sum over 2^23 keys from about 2^133 such classical calls and 2^120 in superposition (2^110 and 2^92 at the core-SVP estimates, or
2^133 and 2^115 for one key). The reduction wraps the processes of a machine at each step (`giving`, `Books.mended`), so its work is cubic in the steps, over 2^176 at
2^59 steps. This voids the sum
from about 2^53 steps and the term of one key from about 2^60 at the core-SVP estimate of 181.0 bits, or from 2^47 and 2^55 at 164.3 bits with a quantum sieve
(code/calc/security/resets-moulin-majority-work.py). The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum from about 2^25 steps and
the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls in superposition), with private oracles free. Read as written, the tables of these
oracles void the sum from about 2^79 classical calls and the term of one key from about 2^91, with no step. In the quantum bounds the terms of the KEM lead below about
2^9 keys,
with a start at each step.
The figures for the KEM are by hand, at one challenge to a key for each start, where the game of the solvers allows 2^8 times more, and with private oracles as free. S counts the starts of key runs and has no cap below the 2^59 steps. With a start at each
step, a search for coins at work 2^128 gives about 2^-68 classically and 2^-34 in depth 2^32. The solvers also carry the work of the relay, about 2^151 blocks
at 2^128 calls (the price of calls on a spare table in a circuit; classical calls on the code cost 2^149.4 blocks, or 2^150.3 permutations of SHAKE256, so each
classical figure with the relay is one to two bits smaller here and each such void comes as much later), and with a block as one step these figures become 2^-45
and 2^-11, void
from about 2^171 in calls times depth. The quantum figure takes the depth of the solvers as that of the attacker. The eight layers of their circuits for each layer make it 2^-8, void from about 2^168, and streams filled by prefix sums cost about one bit more. A pass in sequence over the 2^22 words of a stream, at one gate for a word, costs 13 bits in all, which voids the quantum bounds at S = 2^59, from about 2^158 in calls times depth. These bits also move the comparison with the lattice problem toward the search. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. At 2^59 starts and the depth of the attacker the search then gives 2^-38 and 2^-6, or 2^-20 and a void from about 2^145 in calls times depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). The term reads all machines of all committees. At a failure rate of 2^-175 and a spread of 2^-256, failures and repeats cost about 2^-99 among 256 machines and 2^-83 among 2^15. The spread is a heuristic premise that
no claim computes. With the failure rate 2^-174.8 in its place, repeats cost 2^-21.6 and 2^-2.2. The solvers decapsulate past 2^64 times, and the step to one key and one challenge costs a factor 2^75 to 2^82.

*The other terms.* The checks, the tag tests of key runs among them, cost 2^-329 for each run that the caps allow, and lies in four rounds 2^-169, which is charged to all runs, both inside `loss`. A step is charged one run for each machine, up to 256, so this term is at least
2^-102 at 2^59 steps and 256 machines, and it leads among the other terms with a figure in the classical bounds. In the quantum bounds the root term leads from
about 2^148 in calls times layers. Keys cost about 2^-110 at 2^23 keys. With m the count of steps plus the number of machines, verdicts cost m / 2^183 twice,
2^-123 in all at 2^59 steps: for a verdict that passes before all honest signers have spoken on its context, inside the added term, and for the tests of
verdicts that the reduction makes in the game below. The late pads of key runs and the pads of the deposit and of four rounds share their label and their keys, and the term for collisions pays for a context that equals an identifier. The relay counts n + 5 M
calls, and four calls for each call in the quantum bounds. Against a classical attacker the masks on two bytes of hashes and the collisions cost about 2^-239 at 2^128 calls and are void from about 2^247. In the quantum bounds the masks cost about 2^-106
at 2^128 calls in superposition, and the term for collisions on 496 bits is at least 2^-103 at 2^128 classical calls and void from about 2^162. The root term is at least 2^-45 at 2^128 calls in 2^32 layers, so each chance up to about 2^-90 meets these bounds there. A generic search among the 2^225 challenges of ML-DSA-65 gives the key-only term about 2^-34 at these counts and 2^23 keys, and 1 at 2^194 in calls times layers (all by hand).

*What the goals name.* A key counts once an honest party has stored a share of it. It opens to the coordinator in round 26 of key generation, before its test, and is stored after the reply to round 31, so no claim covers a run in which a reply to rounds 26 to 31 is withheld or spoiled. A share
modulo P is its 2,816 values for the key and a share modulo q its 1,280 values for s1, and it counts only whole. The autocorrelation, the random element, the tag key and the tags (3,096 of 5,912 values modulo P and 1,328 of 2,608 modulo q) are not named, although a move
hands them on and the tag key is as secret as the signing key, nor are pair keys. From the reply to round 6 of a move on, copies of new parties can store one share under several names, and no claim says that new parties agree on a name. No claim shows that stored tags are true,
that the key is valid, that stored shares fit each other, hold the true key or are not torn by a move, that the byte after confirm means any of this, or that one identifier gives one public key.

*Outside.* Approvals of key runs, the reading of key files, the output of reports, erasure of memory, the clock, the coordinator's code and strong forgery. A failed verdict keeps the batch, a helper keeps its term in the game where the code erases it, and no claim shows that the values in
contexts, the erasure of a batch, of session keys or of pair keys after round 6 of a move protect anything. Corruption is static, so KEM keys of a failed
committee that open the pads of a move are outside. The term for a SampleInBall that needs more than 256 bytes of H, 2^-182 at 2^128 classical calls and 2^-146
in depth 2^32, below the root term at each depth, is not joined. The limits of `OnBytes/ChosenMoves/Game` and
`OnBytes/ChosenMoves/Statement` hold here too: at most 2^59 steps less the number of machines, H cut at 256 bytes, a verifier on decoded signatures, a forger
that sees all of t, and no count of work. `ChosenMoves/Algorithm` names the circuits in the quantum bounds.
`ChosenMoves/WitnessRun` has one degenerate run within the premise on counts, with no move, which wins both goals at chosen tables. `ChosenMoves/WitnessAfter` has one that moves a key and signs at the new committee, outside this premise. No run within this premise is shown to move a key, and no run forks.
Each whole move starts from all members of a committee with T = N = 3, so one honest old party that hands the key on is shown to its first message alone. In
these moves all dealt values are 0, so the tag test reads no block and no tag. The byte after confirm is reached after a move, and the last message of an old
party in no claim. The search for coins leaves out the lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge
to one key, each classical figure of the search loses 11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void
comes as many bits sooner (3.4 bits at the core-SVP estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's
rough setting). In depth 2^32 the search still leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All
keys together take up to 2^8 times more challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from
security/margins.md). -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open MoulinHelped.Sessions (types holding)
open Refine.Helped (Tables Rest upper slice Laid part)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α : Type}

/-- Calls of the oracles, a read of the directory of keys, and a command or a bid at machine i. -/
inductive Call (G : Setup) | ora (z : Ora) | fn (f : Fun) | key (j : Party G) | step (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Bid)
abbrev Call.Reply : Call G → Type | .ora z => z.Ans | .fn f => f.Ans | .key _ => Bytes | .step .. => Option (Said G)
def Call.isOra : Call G → Bool | .ora _ | .fn _ => true | _ => false
def Call.makes : Call G → Bool | .step _ _ (.inr (.open _ task ..)) => part task 1 ∈ [[1], [3]] | _ => false
/-- The attacker gets the seeds and the hedges of corrupt machines. -/
abbrev Adversary (G : Setup) (α : Type) := (Party G → Option (Dig × Dig)) → Prog (Call G) Call.Reply α

/-- The strings of a bid have less than 2^60 bytes, or 2^58 for a key file, and a new party is given a name of 64 bytes. -/
def Short : Command (types G Unit) ⊕ Bid → Prop
  | .inr (.open _ y _ _ joins old new) => y.length < 2 ^ 60 ∧ (joins.isSome → (part y 5).length = 64) ∧ old.length < 2 ^ 60 ∧ new.length < 2 ^ 60
  | .inr (.feed p y) => MoulinHelpedSealed.Short (G := G) (V := Unit) (.inr (.feed p y))
  | .inr (.file _ _ report y) => report.length < 2 ^ 58 ∧ y.length < 2 ^ 58
  | _ => True

/-! ## A machine -/
/-- A key generation or a resharing that runs or waits for its last reply, with its identifier and the count of its calls, or a batch, its phases or a process that is gone, with the share of the batch. -/
inductive Seat (G : Setup)
  | making (s : moulin_helped.sealed.KeyGen) (stored : Bool) (rid : Option Dig) (age : ℕ)
  | moving (s : moulin_helped.sealed.Reshare) (t : MoulinHelped.Task G) (stored : Bool) (rid : Option Dig) (age : ℕ) | using (e : MoulinHelpedSealed.Seat G) (kept : Option committee.Share)
structure Bench (G : Setup) where
  (armed : List (Request (types G Unit)) := []) (shares : List (KeyInfo × committee.Share) := []) (procs : ℕ → Option (Seat G) := fun _ => none)
/-- The public part of a share of committee ρ that the run rid made, under the number no of its key generation. -/
def keyOf (ρ : ℕ) (rid : Dig) (no : ℕ) (s : committee.Share) : KeyInfo :=
  ⟨code rid, no, ρ, block 32 (bytes s.public.key.bytes.val) 0, fun n => ((s.public.key.t.val.map (·.val)).getD n 0 : ℕ)⟩
variable (X : Tables) (pk : Party G → Bytes) (i : Party G) (seed hedge : Dig) (d : Bench G)
/-- Committee ρ with the bytes y, as the game without key runs reads it. -/
def setting (ρ : ℕ) (y : Bytes) : Setting G Unit := ⟨.ret ((), fun _ => false), (formOf (wire X.K G)).level, ρ, y, fun _ => []⟩
/-- The bytes y hold the threshold, the size and the bound f of committee ρ, and the true key of each honest member. -/
def Approved (y : Bytes) (ρ : ℕ) : Prop := let S := G.members ρ
  S.Nonempty ∧ y.take 2 = [G.threshold ρ, #S].map (.ofNat 256) ∧ y.getD 3 0 = .ofNat 256 (G.f ρ) ∧ ∀ j ∈ S \ G.corrupt, Making.keyAt y j = pk j
/-- The code reads the bytes y of committee ρ. If this call refuses bytes that list the committee with different keys, the attacker wins. A refusal by a later call is silence. -/
def reading {β : Type} (y : Bytes) (ρ : ℕ) (refused : Option β) (f : committee.Committee → Option β) : Option β :=
  if ¬ Approved pk y ρ then refused else after (moulin_helped.committee.read (slice y)) fun
  | none => if Lists pk y ρ ∧ Set.InjOn (Making.keyAt (G := G) y) (G.members ρ) then none else refused
  | some c => f c
/-- The public part of a sharing, from its name, its committee and its key. -/
def sharing {β : Type} (named : Bytes) (c : committee.Committee) (key : KeyInfo) (f : committee.Shared → Option β) : Option β := letI := X.core
  after (moulin_core.fips.Matrix.expand (arr _ key.rho)) fun A =>
    after (moulin_core.fips.PublicKey.new A (.from (List.ofFn fun n => ⟨BitVec.ofNat _ (key.t n).val⟩) (by rw [List.length_ofFn]; scalar_tac))) fun k =>
      f ⟨arr _ (block 64 named 0), c, k⟩
/-- The first message of a key run. -/
def greets (m : alloc.vec.Vec U8) : Said G := let y := bytes m.val
  { word := .nonce (block 64 y 0), cts := (List.range ((y.length - 64) / 1568)).map (block 1568 (y.drop 64)) }
/-- The first call. If the code starts on a task that the game on bytes does not read, or sends a first message of another length than a nonce and a ciphertext for each party
with which it makes a key, the attacker wins. -/
def opens (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (u : Dig) (joins : Option KeyInfo) (old new : Bytes) : Option (Said G × Bench G) := letI := X.ext
  let refused := some (({} : Said G), d); let own := G.committee i; let named := part task 5
  let shape (ρ ρ' : ℕ) := (decodeParts task).bind (shape (G := G) · ρ ρ'); let put (s : Seat G) := { d with procs := update d.procs p (some s) }
  let moves (key : KeyInfo) (ρ' : ℕ) (r : Result (core.result.Result (moulin_helped.sealed.Reshare × alloc.vec.Vec U8) Abort)) := after r fun
    | .Ok (s, m) => match shape key.committee ρ' with
      | some (.reshare S _ _, _) => if m.val.length = 64 + 1568 * #(mates i (.reshare S key ρ')) then
          some ({ greets m with trusts := joins.map (named, ·) }, put (.moving s (.reshare S key ρ') false none 0)) else none
      | _ => none
    | .Err _ => refused
  if d.procs p ≠ none then refused else after (sealed.Source.new (arr _ u) (arr _ hedge) ⟨BitVec.ofFin period⟩) fun source =>
    match joins with
    | some key => if part task 1 = [3] then reading pk new own refused fun c => reading pk old key.committee refused fun c' => sharing X named c' key fun shared =>
        moves key own (moulin_helped.sealed.Reshare.take shared c (arr _ seed) (slice task) source) else refused
    | none => if part task 1 = [1] then reading pk old own refused fun c => after (moulin_helped.sealed.KeyGen.start c (arr _ seed) (slice task) source) fun
        | .Ok (s, m) => if shape own own = some (.keygen own, []) ∧ m.val.length = 64 + 1568 * #(mates i (.keygen own)) then some (greets m, put (.making s false none 0)) else none
        | .Err _ => refused
      else match d.shares.find? fun x => bytes x.2.public.name.val = named with
        | none => refused
        | some (key, share) => if part task 1 = [3] then
            (univ.filter fun j => Approved pk new (G.committee j)).min.elim refused fun j =>
              reading pk new (G.committee j) refused fun c => moves key (G.committee j) (moulin_helped.sealed.Reshare.give share c (arr _ seed) (slice task) source)
          else after (moulin_helped.sealed.Prepare.start share (slice task) source) fun
            | .Ok (s, m) => match shape own own with
              | some (.batch S _ K, _) => if m.val.length = 64 then some ({ word := .nonce (block 64 (bytes m.val) 0) }, put (.using ⟨.batch S key K, none, 0, .batch s⟩ (some share))) else none
              | _ => none
            | .Err _ => refused
/-- The caller says one byte if confirm has passed. -/
def verdict : core.result.Result Unit Abort → Word G | .Ok _ => .octets [1] | .Err _ => .nothing
/-- A later call on process p. -/
def feeds (p : ℕ) : Seat G → Feed → Option (Said G × Bench G) := letI := X.ext
  let put (s : Seat G) := { d with procs := update d.procs p (some s) }
  let ends (t : MoulinHelped.Task G) (w : Word G) (rid : Option Dig) (age : ℕ) :=
    some ({ word := w, mark := rid.map (t, ·, age) }, put (.using ⟨t, rid, if rid.isSome then age + 1 else 0, .dropped⟩ none))
  let stores (t : MoulinHelped.Task G) (m : alloc.vec.Vec U8) (id : Dig) (age no : ℕ) (x : committee.Share) (s : Seat G) :=
    after (committee.Share.write x) fun w => after (moulin_helped.committee.read_share (slice (bytes w.val))) <| Option.map fun x => let key := keyOf (G.committee i) id no x
      ({ word := .octets (bytes m.val), mark := some (t, id, age), stored := some key, «name» := bytes x.public.name.val
         about := bytes x.public.committee.bytes.val }, { put s with shares := d.shares ++ [(key, x)] })
  fun
  | .making s stored rid age, .reply y => let t := MoulinHelped.Task.keygen (G.committee i)
    if stored then after (moulin_helped.sealed.KeyGen.confirm s (slice y)) fun r => ends t (verdict r) rid age else after (moulin_helped.sealed.KeyGen.round s (slice y)) fun (r, s) =>
      let id := Refine.HelpedLayer.digest s.inner.inner.ch.session
      match r with
      | .Ok (.Send m) => some ({ word := .octets (bytes m.val), mark := some (t, id, age) }, put (.making s false (some id) (age + 1)))
      | .Ok (.Done x m) => stores t m id age (code id) x (.making s true (some id) (age + 1))
      | .Err _ => ends t .nothing rid age
  | .moving s t stored rid age, .reply y =>
    if stored then after (moulin_helped.sealed.Reshare.confirm s (slice y)) fun r => ends t (verdict r) rid age else after (moulin_helped.sealed.Reshare.round s (slice y)) fun (r, s) =>
      let id := Refine.HelpedLayer.digest s.inner.ch.session
      match r with
      | .Ok (.Send m) => some ({ word := .octets (bytes m.val), mark := some (t, id, age) }, put (.moving s t false (some id) (age + 1)))
      | .Ok (.Done none m) => ends t (.octets (bytes m.val)) (some id) age
      | .Ok (.Done (some x) m) => stores t m id age ((keyIn t).elim 0 (·.keyNo)) x (.moving s t true (some id) (age + 1))
      | .Err _ => ends t .nothing rid age
  | .using e kept, y => (MoulinHelpedSealed.feeds (setting X (G.committee i) []) X i (((keyIn e.t).toList.map (i, ·, 0)), 0, 0) ⟨d.armed, fun _ => some e⟩ p e y).map fun z =>
      ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map (.using · kept)) })
  | _, _ => some ({}, d)
/-- The request for a phase of this kind on the batch b, these attempts and the string m. -/
def fileRequest (b : moulin_helped.deposit.Ready) (numbers m : Bytes) (kind : Fin 256) : Bytes :=
  encode [bytes b.batch.ch.session.val, .ofNat 256 numbers.length :: numbers, m, [kind]]
/-- The call that signs a key file in phase k, on the share of the batch. A signer needs the approval of the message with these attempts. The caller takes the old name from the report that the network names, and refuses
another report than its own. -/
def files (p k : ℕ) (report numbers : Bytes) : Seat G → Option (Said G × Bench G) := letI := X.ext; let refused := some (({} : Said G), d); fun
  | .using e (some share) => match e.stands, e.t.afterCommit with
    | .ready b phases, .batch _ key _ => let old := slice (part report 5); let put (s : MoulinHelpedSealed.Seat G) := { d with procs := update d.procs p (some (.using s (some share))) }
      after (key_file.report share.public old) fun own => if bytes own.val ≠ report then refused else after (key_file.message (slice report)) fun m =>
        if phases k = none ∧ (i ∈ e.t.signers → ⟨holding G Unit (formOf (wire X.K G)).level (keyIn e.t).toList key, e.t.signers, bytes m.val, .attempts (numbers.map (·.val))⟩ ∈ d.armed) then
          after (moulin_helped.deposit.Ready.sign_own_file b (slice (fileRequest b numbers (bytes m.val) 1)) share old) fun
          | (.Ok (s, w), b) => some ({ word := .octets (bytes w.val), mark := e.rid.map (e.t, ·, e.age) },
              put ⟨e.t, e.rid, if e.rid.isSome then e.age + 1 else 0, .ready b (update phases k (some (some (.short s))))⟩)
          | (.Err _, b) => some ({}, put { e with stands := .ready b phases })
        else refused
    | _, _ => refused
  | _ => refused
/-- One step of the machine, or none if a call does not return. -/
def step : Command (types G Unit) ⊕ Bid → Option (Said G × Bench G)
  | .inl (.sign r) => some ({}, { d with armed := r :: d.armed })
  | .inl _ => some ({}, d)
  | .inr (.open p task period u joins old new) => opens X pk i seed hedge d p task period u joins old new
  | .inr (.copy p p') => some ({}, if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.feed p y) => (d.procs p).elim (some ({}, d)) fun e => feeds X i d p e y
  | .inr (.file p k report y) => (d.procs p).elim (some ({}, d)) (files X i d p k report y)

/-! ## The game -/
/-- The record of commands, answers and corruptions as the goals read it, the seeds and hedges, and the machines. -/
structure World (K : MoulinHelped.Kem) (G : Setup) where
  (log : Log (layered (wire K G))) (seed hedge : Party G → Dig) (bench : Party G → Bench G := fun _ => {}) (broke : Bool := false)
variable {K : MoulinHelped.Kem}
def World.move : (x : Call G) → World K G → x.Reply × World K G
  | .ora z, w => (X.ora z, w)
  | .fn f, w => (X.fn f, w)
  | .key j, w => ((X.K.gen (w.seed j)).1, w)
  | .step i run x, w => if Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      match step X (fun j => (X.K.gen (w.seed j)).1) i (w.seed i) (w.hedge i) (w.bench i) x with
      | some y => (some y.1, { w with log := w.log.add (.step i run (x.map id fun _ => .copy 0 0) y.1 []), bench := update w.bench i y.2 })
      | none => (none, { w with broke := true })
    else (none, w)
/-- The state as the goals read it: the record, and the points of each stored share. -/
def World.read (w : World K G) : Config (layered (wire K G)) :=
  ⟨w.log, fun i => ((0, 0), { named := (w.bench i).shares.map fun x => (bytes x.2.public.name.val, x.1, pointsOf x.2, ⟨fun _ => none, ∅⟩) }), {}⟩
/-- The goals call H and ExpandA alone. -/
def table : (z : Oracle G) → Oracle.Ans G z | .inl (.inl z) => X.ora z | z => (Oracle.law G z).support_nonempty.some
def play (win : Goal (layered (wire K G)) α) (A : Adversary G α) : PMF Prop :=
  (unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).bind fun seed =>
    (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World K G)).bind fun e =>
    (fixed (table X) (win e.1 e.2.read)).map fun b => e.2.broke ∨ b
/-- The chance that a call does not return, or that the goal is reached. -/
def chance (K : MoulinHelped.Kem) (r : Rest) (win : Goal (layered (wire K G)) α) (A : Adversary G α) : ℝ := upper fun d => play (tablesOf K r d) win A True

/-! ## The claims -/
/-- Each call passes on to the game on bytes. -/
def lift (K : MoulinHelped.Kem) (G : Setup) (α : Type) :
    Common.Layer (Party G → Option (Dig × Dig)) (Call.Reply (G := G)) α (Making.Start K G) (Threshold.Move.Reply (S := onBytes K G)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (fun i => (y.2 i).map fun s => (s.1.2.seed, s.1.1.1.2), ())
  host
    | .ora z, s => .ask (.inl (.oracle (.inl z))) fun y => .ret (y, s)
    | .fn f, s => .ask (.inl (.oracle (.inr (.inl f)))) fun y => .ret (y, s)
    | .key j, s => .ask (.inl (.ideal none j)) fun y => .ret (y.getD [], s)
    | .step i run x, s => if Short x then .ask (.inl (.step i run x)) fun y => .ret (y.map (·.1), s) else pure (none, s)
  last a _ := pure a
/-- Each committee has the indices 1 to n, the KEM has the lengths of ML-KEM-1024 and its keys pass their test, and words have 64 bits. -/
structure Suits (G : Setup) (K : MoulinHelped.Kem) : Prop where
  (laid : Laid G) (sized : Refine.Helped.Sized K) (valid : ∀ x, K.key (K.gen x).1) (wide : System.Platform.numBits = 64)
/-- What is won on the code is won on bytes. -/
def Transfer : Prop := ∀ (G : Setup) K r, Suits G K →
  (∀ A, chance K r forged A ≤ reach K forged ((lift K G _).run A)) ∧
  ∀ A, chance K r (RealKem.exposed (wire K G)) A ≤ reach K (RealKem.exposed (wire K G)) ((lift K G _).run A)
/-- The oracles of the game on bytes at these tables and the spare tables e and e'. -/
def spared (X : Tables) (e : (x : Spot G) → x.Ans) (e' : (x : More G) → x.Ans) : (z : Making.Octet G) → Making.Octet.Ans G z
  | .inl z => X.ora z | .inr (.inl f) => X.fn f | .inr (.inr (.inl x)) => e x | .inr (.inr (.inr x)) => e' x
/-- At all tables, spare tables, seeds, hedges and spare keys, and for each set S: the chance that a call does not return, or that the attacker's output and the record of all words lie in S, is at
most the chance on bytes that they lie in S or that an honest machine makes one ciphertext to an honest party with two secrets or reads two values for the first bytes under one name.
So where that event has no chance, each call returns and the two laws are one. -/
def Says : Prop := ∀ (G : Setup) (α : Type) (X : Tables) e e' (seed hedge : Party G → Dig) (spare : Party G × Party G → Dig) (A : Adversary G α) (S : Set (α × Log (layered (wire X.K G)))),
  Suits G X.K → let pk := RealKem.publicKeys X.K seed
  let state (i : Party G) : (onBytes X.K G).State := ((((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seed i, pk := pk }), [], [])
  (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).toOuterMeasure {r | r.2.broke ∨ (r.1, r.2.log) ∈ S} ≤
    (fixed (spared X e e') (((lift X.K G α).run A (([], ()), fun i => if i ∈ G.corrupt then some (state i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, state, pk⟩)).toOuterMeasure
      {r | (r.1, (RealKem.plain (asRead r.2)).log) ∈ S ∨ RealKem.Twice X.K (wire X.K G) (asRead r.2) ∨ Split r.2}
/-- With at most e honest signers that fork in each batch, e' honest members in each key generation, and e honest old or e' honest new parties in each resharing of all keys, where the committees bear these counts, a forgery or a right secret on the code
within the caps and the trust costs no more than the win on bytes, which is one within the budget and the caps, or one ciphertext to an honest party with two secrets, or two values under one name. -/
def Borne : Prop := ∀ (G : Setup) K r (e e' : ℕ → ℕ), Suits G K → Bears G e e' →
  (∀ A, chance K r (fun (f : Claim) g => do
    pure ((← (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Forked g.log e e' ∧ Capped g.log)) A ≤
      reach K forged ((lift K G _).run A)) ∧
  ∀ A, chance K r (fun a g => do pure ((← found a g) ∧ Forked g.log e e' ∧ Capped g.log)) A ≤ reach K (RealKem.exposed (wire K G)) ((lift K G _).run A)
/-- At most M steps and reads of the directory together, of which at most S ask to start a key run, refused ones included. -/
def Paced (A : Adversary G α) (M S : ℕ) : Prop := Sends Call.isOra A M ∧ ∀ i, Law.Calls Call.makes (A i) S
/-- Forgery on the code, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run A)
  chance K r forged A ≤ m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run A.shadow)
  Near (chance K r forged A.shadow) (m / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run A)
  chance K r (RealKem.exposed (wire K G)) A ≤ m / 2 ^ 183 + loss G (fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.counted n) M
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run A.shadow)
  Near (chance K r (RealKem.exposed (wire K G)) A.shadow) (m / 2 ^ 183 + loss G fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
end Refine.MoulinHelpedSealed.ChosenMoves
