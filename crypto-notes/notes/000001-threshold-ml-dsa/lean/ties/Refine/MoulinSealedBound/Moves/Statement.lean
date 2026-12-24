import Refine.MoulinSealedBound.Keys.Statement
import Rust.MoulinMajorityFile.Funs
import MoulinMajority.Sealed.OnBytes.Moves.Statement
/-! # The sealed game on the code, with key generation and resharing

The game of `Keys/Statement` for all committees, where honest parties also make the public calls of sealed resharing, as old and as new parties. The limits and the duties of the caller in that
file hold for each committee, but for those on resharing, key files and the silence after confirm, and the figures. A forgery or a found secret costs what it costs in the game on bytes. A win counts only while each session has a good party, the caps hold and each new party
starts on a stored public part. These three stand in the goal and range over all sessions of all keys and committees, so the attacker can void the claims for all keys. A move goes to a committee of the set-up alone and needs no approval there.
The crate's call takes any committee, so the refusal of the caller is the whole guard. The approvals of each committee that stores a share of the key excuse a message, so each key is as safe as the least committee.

*The caller* of an old party finds the share by its name and the new committee by its hash among the fixed descriptions. The caller of a new party takes the public part that the network names: a name of
64 bytes, the old committee, the seed of the matrix and the vector t. A run counts only if an honest party had stored this part under this name, which stands for the operator's trust in it and for the test of the old key file. Neither the caller nor the code tests this, and one start on another part voids the claims for all keys. The
trusted part also holds the identifiers of the run and of the first key generation, which no operator compares. That the name fixes them up to a collision is a step by hand. The caller
writes and reads back the share of a new party, keeps the identifier of the first key generation beside it, gives the last reply to confirm and says one byte if it passes, gives a resharing nothing but replies,
drops a resharing that has failed and an old party after its last message, and shows each abort as silence. It makes the calls named here and no other on a
share, its pair keys, a batch, the seed of the KEM key or the hedge. Old shares are not erased and stay in use. The write, the read and the echo after them are
one step, so a crash between them is not played, and the old name that specs/moulin-majority-bytes.md stores beside a share is absent.
A party signs a key file on a ready batch with the share of that batch, once the message is approved like any other. The caller takes the old name from the report that the network names, where the crate has it from the approval. The crate also asks that confirm has passed. The network sees this outcome and gives the approvals, and this caller does not test it.
An approval excuses a file on any report, so neither the test of the report nor the tests of the call on the form, the set and the pair keys bear on a bound.
No key file is read in this game. `Moves/Filed` derives the refusal of other starts from key files, at three bounds, behind an ideal caller that still reads keys and identifiers from all stores. No claim says that a history of the specification with a move is a run of this game, and no run on the code signs a key file to the end.

*Committees.* Each fixed committee lies within its bound on corrupt members, targets of moves too. So no move to a committee that the attacker holds can be named, and what an approval of a move guards is not tested.
No machine sits in two committees, and each refresh spends one of the 256 descriptions. The tests on order numbers and on a disk with no share are absent, and a key may move back. `Borne` counts forks in the old committee alone, and the budget also takes a good new party. All KEM keys, those of corrupt members too,
come from the honest generation. Hashes, streams and secrets are hand-written models, and streams of ExpandA are full, as in the game without key runs.

*The terms that lead*, by hand but for the floor. S has no cap below the 2^59 steps. With a start at each step, a search for coins at work 2^128 gives about 2^-68 classically and 2^-34 in depth 2^32, and the quantum bounds are void once its work
times its depth reaches 2^194. The solvers also carry the work of the relay, 2^151.3 blocks at 2^128 calls (the price of calls on a spare table in a circuit;
classical calls on the code cost 2^149.4 blocks, or 2^150.3 permutations of SHAKE256, so each classical figure with the relay is one to two bits smaller here
and each such void comes as much later), and with a block as one step these figures become 2^-45 and 2^-11, void from about 2^171 in calls times depth. The quantum figure takes the depth of the solvers as that of the attacker. The six layers of their circuits for each layer make it 2^-8, void from about 2^168, and streams filled by prefix sums cost about one bit more. A pass in sequence over the 2^22 words of a stream, at one gate for a word, costs 13 bits in all, which voids the quantum bounds at S = 2^59, from about 2^158 in calls times depth. These bits also move the comparison with the lattice problem toward the search. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. At 2^59 starts and the depth of the attacker the search then gives 2^-38 and 2^-6, or 2^-20 and a void from about 2^145 in calls times depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). The term
of the KEM reads all machines of all committees, and among 2^15 machines it is at least 2^-84 for each KEM, and 2^-112 at 2^31 starts. At a failure rate of
2^-175 and a spread of 2^-256, failures and repeats
cost about 2^-99 among 256 machines and 2^-83 among 2^15. The solvers decapsulate past 2^64 times, the step to one key and one challenge costs a factor 2^75 to 2^82, and 2^23 keys cost 2^-110. The term for the mask is about 2^-241 at 2^128
classical calls, void from 2^248, and 2^-107 in the quantum bounds. Each chance up to about 2^-90 meets the quantum bounds at 2^128 calls in 2^32 layers.
Read at one key of ML-KEM and at the work of the solvers, the search gives 2^-29 among 256 machines and 2^-22 among 2^15
classically, and the quantum bounds are then void in depth 2^32, or 2^-23 to 2^-16 at 2^31 starts (2^-20 to 2^-13 in six layers for each layer, and 2^-10 to 2^-3 with the pass in sequence). The key-only term is not computed. It is to be read for each
key at the work of the forger, which holds that of the relay, and at 2^23 keys it leads. By the linear rule for lattice attacks in security/margins.md, a
heuristic, in the model Gates with a call as 2^18 gates, it is about 2^-58 for one key and 2^-35 for 2^23 keys at 2^128 classical calls, or 2^-34 and 2^-11 with
the 2^151.3 blocks of the relay. Over 2^23 keys it is void from about 2^162 calls, or 2^139 with the relay. In the model Core these four figures over 2^23 keys
are 2^-30, 2^-6.5, 2^157 and 2^134. In the model Depth 2^40, whose depth counts gates and not layers of calls, it is about 2^-20 for 2^23 keys (2^-17 at six
calls for each call), and void from about 2^147 calls, or 2^124 with the relay. These figures, and those at the work of the solvers, take indexed tables and one
pass over each stream, a form that is not written. As written the relay alone takes over 2^47 steps for a call on a stream of a pair, which at one gate a step
voids the sum over 2^23 keys from about 2^133 such classical calls and 2^120 in superposition (2^110 and 2^92 at the core-SVP estimates, or 2^133 and 2^115 for one key).
The reduction wraps its processes and scans its lists at each step like that of `OnBytes/Reduction`, which takes over 2^176 steps at 2^59 steps of the attacker, by hand,
and so voids such a sum from about 2^53 steps at the core-SVP estimate of 181.0 bits and from about 2^47 at 164.3 bits with a quantum sieve. The counts of steps take no
call. At 2^128 calls the scans of its lists alone void the sum from about 2^25 steps and the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls
in superposition), with private oracles free. Read as written, the tables of these oracles void the sum from about 2^79 classical calls and the term of one key from about
2^91, with no step. A
generic search alone gives about 2^-34.6 for the key-only term over 2^23 keys in depth 2^32, at six
calls in six layers for each call and with no start needed, void once calls times layers reach about 2^194.7, and 2^-72 classically. The spread is a heuristic
premise on ML-KEM, which neither IND-CCA2 nor FIPS 203
gives, and 2^-256 is its least value. With the failure rate 2^-174.8 in its place, repeats cost 2^-21.6 among 256 machines and 2^-2.2 among 2^15, or 2^-30 there at 2^31 starts (all by hand).

*Outside.* Approvals of a move, a second description of a committee, a machine in two committees, the output of reports, claims on torn or unequal shares, the clock, the coordinator's code and strong forgery. The limits of
`OnBytes/Moves/Game` and `OnBytes/Moves/Statement` hold here too: at most 256 committees and 2^59 steps, a term for a mask on two bytes of the hash of a task, and quantum bounds whose number terms are empty once calls
times layers reach about 2^250 or from about 2^164 calls. `Moves/Algorithm` names the circuits in the quantum bounds. `Moves/Witness` has one run that makes a
key and moves it, outside the premises on counts, and none with a batch, a signature or a corrupt machine. `Moves/Filed/RunsStatement` adds runs to the byte
after confirm, and through a batch to the first message for a key file. The search for coins leaves out the lattice problem of ML-KEM-1024, which leads against
classical work. With one advantage for each challenge to one key, each classical figure of the search loses 11.7 bits at the estimate of 262.3 bits in gates,
with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at the core-SVP estimate of 252.6 bits, with a call or block as one
unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the search still leads, by 2.5 bits at the estimate of 245.5 bits for a
quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times more challenges, which costs up to 8 further bits and can put the
lattice problem ahead there too (by hand, from security/margins.md). Read at one key among 2^15 machines, the terms of the KEM then meet the key-only terms. -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open Refine.MoulinSealedBound.Keys (pointsOf)
open MoulinMajority.Sessions (types holding)
open Refine.Moulin (Tables Rest upper slice Laid part)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α : Type} (T : Site)

/-- Calls of the oracles, a read of the directory of keys, and a command or a bid at machine i. -/
inductive Call (G : Setup) | ora (z : Ora) | fn (f : Fun) | key (j : Party G) | step (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Bid)
abbrev Call.Reply : Call G → Type | .ora z => z.Ans | .fn f => f.Ans | .key _ => Bytes | .step .. => Option (Said G)
def Call.isOra : Call G → Bool | .ora _ | .fn _ => true | _ => false
def Call.makes : Call G → Bool | .step _ _ (.inr (.open _ task ..)) => part task 1 ∈ [[1], [3]] | _ => false
/-- The attacker gets the seeds and the hedges of corrupt machines. -/
abbrev Adversary (G : Setup) (α : Type) := (Party G → Option (Dig × Dig)) → Prog (Call G) Call.Reply α

/-- The strings of a bid have less than 2^60 bytes, or 2^58 for a key file, and a new party is given a name of 64 bytes. -/
def Short : Command (types G Unit) ⊕ Bid → Prop
  | .inr (.open _ y _ _ joins) => y.length < 2 ^ 60 ∧ (joins.isSome → (part y 5).length = 64)
  | .inr (.feed p y) => MoulinSealedBound.Short (G := G) (V := Unit) (.inr (.feed p y))
  | .inr (.file _ _ report y) => report.length < 2 ^ 58 ∧ y.length < 2 ^ 58
  | _ => True

/-! ## A machine -/
/-- A key generation or a resharing that runs or waits for its last reply, with its identifier and the count of its calls, or a batch, its phases or a process that is gone, with the share of the batch. -/
inductive Seat (G : Setup)
  | making (s : sealed.party.KeyGen) (stored : Bool) (rid : Option Dig) (age : ℕ)
  | moving (s : sealed.party.Reshare) (t : MoulinMajority.Task G) (stored : Bool) (rid : Option Dig) (age : ℕ) | using (e : MoulinSealedBound.Seat G) (kept : Option committee.Share)
structure Bench (G : Setup) where
  (armed : List (Request (types G Unit)) := []) (shares : List (KeyInfo × committee.Share) := []) (procs : ℕ → Option (Seat G) := fun _ => none)
/-- The public part of a share of committee ρ that the run rid made, under the number no of its key generation. -/
def keyOf (ρ : ℕ) (rid : Dig) (no : ℕ) (s : committee.Share) : KeyInfo :=
  ⟨code rid, no, ρ, block 32 (bytes s.public.key.bytes.val) 0, fun n => ((s.public.key.t.val.map (·.val)).getD n 0 : ℕ)⟩
variable (X : Tables) (pk : Party G → Bytes) (i : Party G) (seed hedge : Dig) (d : Bench G)
/-- Committee ρ as the game without key runs reads it. -/
def setting (ρ : ℕ) : Setting G Unit := ⟨.ret ((), fun _ => false), (formOf (wire G)).level, ρ, T.bytes pk ρ, fun _ => []⟩
/-- The code reads committee ρ. If it refuses one that has members whose keys differ, the attacker wins. -/
def reading {β : Type} (ρ : ℕ) (refused : Option β) (f : committee.Committee → Option β) : Option β :=
  after (committee.Committee.read (slice (T.bytes pk ρ))) fun
  | none => if (G.members ρ).Nonempty ∧ Set.InjOn pk (G.members ρ) then none else refused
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
def opens (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (u : Dig) (joins : Option KeyInfo) : Option (Said G × Bench G) := letI := X.ext
  let refused := some (({} : Said G), d); let own := G.committee i; let named := part task 5
  let shape (ρ ρ' : ℕ) := (decodeParts task).bind (shape (G := G) · ρ ρ'); let put (s : Seat G) := { d with procs := update d.procs p (some s) }
  let moves (key : KeyInfo) (ρ' : ℕ) (r : Result (core.result.Result (sealed.party.Reshare × alloc.vec.Vec U8) Abort)) := after r fun
    | .Ok (s, m) => match shape key.committee ρ' with
      | some (.reshare S _ _, _) => if m.val.length = 64 + 1568 * #(mates i (.reshare S key ρ')) then
          some ({ greets m with trusts := joins.map (named, ·) }, put (.moving s (.reshare S key ρ') false none 0)) else none
      | _ => none
    | .Err _ => refused
  if d.procs p ≠ none then refused else reading T pk own refused fun c => after (sealed.Source.new (arr _ u) (arr _ hedge) ⟨BitVec.ofFin period⟩) fun source =>
    match joins with
    | some key => if part task 1 = [3] then reading T pk key.committee refused fun old => sharing X named old key fun shared =>
        moves key own (sealed.party.Reshare.take shared c (arr _ seed) (slice task) source) else refused
    | none => if part task 1 = [1] then after (sealed.party.KeyGen.start c (arr _ seed) (slice task) source) fun
        | .Ok (s, m) => if shape own own = some (.keygen own, []) ∧ m.val.length = 64 + 1568 * #(mates i (.keygen own)) then some (greets m, put (.making s false none 0)) else none
        | .Err _ => refused
      else match d.shares.find? fun x => bytes x.2.public.name.val = named with
        | none => refused
        | some (key, share) => if part task 1 = [3] then
            (univ.filter fun j => List.ofFn (X.hashOf "cohort" [T.bytes pk (G.committee j)]) = part task 6).min.elim refused fun j =>
              reading T pk (G.committee j) refused fun new => moves key (G.committee j) (sealed.party.Reshare.give share new (arr _ seed) (slice task) source)
          else after (sealed.party.PrepareEither.start share (slice task) source) fun
            | .Ok (s, m) => match shape own own with
              | some (.batch S _ K, _) => if m.val.length = 64 then some ({ word := .nonce (block 64 (bytes m.val) 0) }, put (.using ⟨.batch S key K, none, 0, .batch s⟩ (some share))) else none
              | _ => none
            | .Err _ => refused
/-- The caller says one byte if confirm has passed. -/
def verdict : core.result.Result Unit Abort → Word G | .Ok _ => .octets [1] | .Err _ => .nothing
/-- A later call on process p. -/
def feeds (p : ℕ) : Seat G → Feed → Option (Said G × Bench G) := letI := X.ext
  let put (s : Seat G) := { d with procs := update d.procs p (some s) }
  let ends (t : MoulinMajority.Task G) (w : Word G) (rid : Option Dig) (age : ℕ) :=
    some ({ word := w, mark := rid.map (t, ·, age) }, put (.using ⟨t, rid, if rid.isSome then age + 1 else 0, .dropped⟩ none))
  let stores (t : MoulinMajority.Task G) (m : alloc.vec.Vec U8) (id : Dig) (age no : ℕ) (x : committee.Share) (s : Seat G) :=
    after (committee.Share.write x) fun w => after (committee.Share.read (slice (bytes w.val))) <| Option.map fun x => let key := keyOf (G.committee i) id no x
      ({ word := .octets (bytes m.val), mark := some (t, id, age), stored := some key, «name» := bytes x.public.name.val }, { put s with shares := d.shares ++ [(key, x)] })
  fun
  | .making s stored rid age, .reply y => let t := MoulinMajority.Task.keygen (G.committee i)
    if stored then after (sealed.party.KeyGen.confirm s (slice y)) fun r => ends t (verdict r) rid age else after (sealed.party.KeyGen.round s (slice y)) fun (r, s) =>
      let id := Refine.MoulinSealed.digest s.inner.ch.session
      match r with
      | .Ok (.Send m) => some ({ word := .octets (bytes m.val), mark := some (t, id, age) }, put (.making s false (some id) (age + 1)))
      | .Ok (.Done x m) => stores t m id age (code id) x (.making s true (some id) (age + 1))
      | .Err _ => ends t .nothing rid age
  | .moving s t stored rid age, .reply y =>
    if stored then after (sealed.party.Reshare.confirm s (slice y)) fun r => ends t (verdict r) rid age else after (sealed.party.Reshare.round s (slice y)) fun (r, s) =>
      let id := Refine.MoulinSealed.digest s.inner.ch.session
      match r with
      | .Ok (.Send m) => some ({ word := .octets (bytes m.val), mark := some (t, id, age) }, put (.moving s t false (some id) (age + 1)))
      | .Ok (.Done none m) => ends t (.octets (bytes m.val)) (some id) age
      | .Ok (.Done (some x) m) => stores t m id age ((keyIn t).elim 0 (·.keyNo)) x (.moving s t true (some id) (age + 1))
      | .Err _ => ends t .nothing rid age
  | .using e kept, y => (MoulinSealedBound.feeds (setting T pk (G.committee i)) X (((keyIn e.t).toList.map (i, ·, 0)), 0, 0) ⟨d.armed, fun _ => some e⟩ p e y).map fun z =>
      ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map (.using · kept)) })
  | _, _ => some ({}, d)
/-- The call that signs a key file in phase k, on the share of the batch, once the message is approved. The caller takes the old name from the report that the network names, and refuses another report than its own. -/
def files (p k : ℕ) (report y : Bytes) : Seat G → Option (Said G × Bench G) := letI := X.ext; let refused := some (({} : Said G), d); fun
  | .using e (some share) => match e.stands, e.t.afterCommit with
    | .ready b phases, .batch S key _ => let old := slice (part report 5); let put (s : MoulinSealedBound.Seat G) := { d with procs := update d.procs p (some (.using s (some share))) }
      if phases k = none ∧ ⟨holding G Unit (formOf (wire G)).level (keyIn e.t).toList key, S, part y 2, .attempts ((part y 1).tail.map (·.val))⟩ ∈ d.armed then
        after (key_file.report share.public old) fun own => if bytes own.val ≠ report then refused else after (key_file.sign b share old (slice y)) fun
          | (.Ok (s, m), b) => some ({ word := .octets (bytes m.val), mark := e.rid.map (e.t, ·, e.age) },
              put ⟨e.t, e.rid, if e.rid.isSome then e.age + 1 else 0, .ready b (update phases k (some (some s)))⟩)
          | (.Err _, b) => some ({}, put { e with stands := .ready b phases })
      else refused
    | _, _ => refused
  | _ => refused
/-- One step of the machine, or none if a call does not return. -/
def step : Command (types G Unit) ⊕ Bid → Option (Said G × Bench G)
  | .inl (.sign r) => some ({}, { d with armed := r :: d.armed })
  | .inl _ => some ({}, d)
  | .inr (.open p task period u joins) => opens T X pk i seed hedge d p task period u joins
  | .inr (.copy p p') => some ({}, if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.feed p y) => (d.procs p).elim (some ({}, d)) fun e => feeds T X pk i d p e y
  | .inr (.file p k report y) => (d.procs p).elim (some ({}, d)) (files X d p k report y)

/-! ## The game -/
/-- The record of commands, answers and corruptions as the goals read it, the seeds and hedges, and the machines. -/
structure World (G : Setup) where
  (log : Log (layered (wire G))) (seed hedge : Party G → Dig) (bench : Party G → Bench G := fun _ => {}) (broke : Bool := false)
def World.move : (x : Call G) → World G → x.Reply × World G
  | .ora z, w => (X.ora z, w)
  | .fn f, w => (X.fn f, w)
  | .key j, w => ((X.K.gen (w.seed j)).1, w)
  | .step i run x, w => if Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      match step T X (fun j => (X.K.gen (w.seed j)).1) i (w.seed i) (w.hedge i) (w.bench i) x with
      | some y => (some y.1, { w with log := w.log.add (.step i run (x.map id fun _ => .copy 0 0) y.1 []), bench := update w.bench i y.2 })
      | none => (none, { w with broke := true })
    else (none, w)
/-- The state as the goals read it: the record, and the points of each stored share. -/
def World.read (w : World G) : Config (layered (wire G)) :=
  ⟨w.log, fun i => ((0, 0), { named := (w.bench i).shares.map fun x => (bytes x.2.public.name.val, x.1, pointsOf x.2, ⟨fun _ => none, ∅⟩) }), {}⟩
/-- The goals call H and ExpandA alone. -/
def table : (z : Oracle G) → Oracle.Ans G z | .inl (.inl z) => X.ora z | z => (Oracle.law G z).support_nonempty.some
def play (win : Goal (layered (wire G)) α) (A : Adversary G α) : PMF Prop :=
  (unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).bind fun seed =>
    (lawWith (fun x w => .pure (World.move T X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World G)).bind fun e =>
    (fixed (table X) (win e.1 e.2.read)).map fun b => e.2.broke ∨ b
/-- The chance that a call does not return, or that the goal is reached. -/
def chance (K : MoulinMajority.Kem) (r : Rest) (win : Goal (layered (wire G)) α) (A : Adversary G α) : ℝ := upper fun d => play T (tablesOf K r d) win A True

/-! ## The claims -/
/-- Each call passes on to the game on bytes, but for bids that Short refuses. -/
def lift (K : MoulinMajority.Kem) (G : Setup) (α : Type) :
    Common.Layer (Party G → Option (Dig × Dig)) (Call.Reply (G := G)) α (Making.Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α where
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
/-- Each committee has the indices 1 to n and 96 free bytes, the KEM has the lengths of ML-KEM-1024 and its keys pass their test, and words have 64 bits. -/
structure Suits (G : Setup) (K : MoulinMajority.Kem) : Prop where
  (laid : Laid G) (context : ∀ ρ, (T.context ρ).length = 96) (sized : Refine.Moulin.Sized K) (valid : ∀ x, K.key (K.gen x).1) (wide : System.Platform.numBits = 64)
/-- What is won on the code is won on bytes. -/
def Transfer : Prop := ∀ (G : Setup) (T : Site) K r, Suits T G K →
  (∀ A, chance T K r forged A ≤ reach T K forged ((lift T K G _).run A)) ∧ (∀ A, chance T K r forgedHere A ≤ reach T K forgedHere ((lift T K G _).run A)) ∧
  ∀ A, chance T K r (RealKem.exposed (wire G)) A ≤ reach T K (RealKem.exposed (wire G)) ((lift T K G _).run A)
/-- The oracles of the game on bytes at these tables and the spare tables e and e'. -/
def spared (X : Tables) (e : (x : Spot G) → x.Ans) (e' : (x : More G) → x.Ans) : (z : Making.Octet G) → Making.Octet.Ans G z
  | .inl z => X.ora z | .inr (.inl f) => X.fn f | .inr (.inr (.inl x)) => e x | .inr (.inr (.inr x)) => e' x
/-- At all tables, spare tables, seeds, hedges and spare keys, and for each set S: the chance that a call does not return, or that the attacker's output and the record of all words lie in S, is at
most the chance on bytes that they lie in S or that an honest machine makes one ciphertext with two secrets or reads two values for the first bytes under one name.
So where that event has no chance, each call returns and the two laws are one. -/
def Says : Prop := ∀ (G : Setup) (α : Type) (T : Site) (X : Tables) e e' (seed hedge : Party G → Dig) (spare : Party G × Party G → Dig) (A : Adversary G α) (S : Set (α × Log (layered (wire G)))),
  Suits T G X.K → let pk := RealKem.publicKeys X.K seed
  let state (i : Party G) : (onBytes T X.K G).State := ((((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seed i, pk := pk }), [])
  (lawWith (fun x w => .pure (World.move T X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World G)).toOuterMeasure {r | r.2.broke ∨ (r.1, r.2.log) ∈ S} ≤
    (fixed (spared X e e') (((lift T X.K G α).run A (([], ()), fun i => if i ∈ G.corrupt then some (state i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, state, pk⟩)).toOuterMeasure
      {r | (r.1, (RealKem.plain (asRead r.2)).log) ∈ S ∨ RealKem.Twice X.K (wire G) (asRead r.2) ∨ Split r.2}
/-- With at most e honest parties that fork in each session of all keys, among its signers or, in a key run, its first committee, where f + e is below the threshold, a forgery or a right secret on the code
within the caps and the trust costs no more than the win on bytes, which is one within the budget and the caps, or one ciphertext with two secrets, or two values under one name. -/
def Borne : Prop := ∀ (G : Setup) (T : Site) K r (e : ℕ → ℕ), Suits T G K → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, chance T K r (fun (f : Claim) g => do
    pure ((← (layered (wire G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤
      reach T K forgedHere ((lift T K G _).run A)) ∧
  ∀ A, chance T K r (fun a g => do pure ((← found a g) ∧ Forked g.log e ∧ Capped g.log)) A ≤ reach T K (RealKem.exposed (wire G)) ((lift T K G _).run A)
/-- At most M steps and reads of the directory together, of which at most S ask to start a key run, refused ones included. -/
def Paced (A : Adversary G α) (M S : ℕ) : Prop := Sends Call.isOra A M ∧ ∀ i, Law.Calls Call.makes (A i) S
/-- Forgery on the code under the key's own approvals, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits T G K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r forgedHere A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) forgedHere m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits T G K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  Near (chance T K r forgedHere A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire G) forgedHere m S B + byteTerm K G (.quantum n d h) M)
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits T G K → T.Codes G → Fits G (n + 4 * M + G.n) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r (RealKem.exposed (wire G)) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) (RealKem.exposed (wire G)) m S B + byteTerm K G (.counted n) M
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits T G K → T.Codes G →
  Fits G (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  Near (chance T K r (RealKem.exposed (wire G)) A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire G) (RealKem.exposed (wire G)) m S B + byteTerm K G (.quantum n d h) M)
end Refine.MoulinSealedBound.Moves
