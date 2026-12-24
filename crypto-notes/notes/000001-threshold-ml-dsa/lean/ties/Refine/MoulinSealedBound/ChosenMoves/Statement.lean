import Refine.MoulinSealedBound.Keys.Statement
import Rust.MoulinMajorityFile.Funs
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Statement
/-! # The sealed game on the code, with key generation and resharing on keys that corrupt members choose

The game of `MoulinSealedBound/Moves/Statement`, where the attacker gives the bytes of committees, as in `MoulinSealedBound/Chosen/Statement`: at each start of a key generation those of the committee, at an old
party of a resharing those of the new committee, and at a new party both. The keys of corrupt members and the 96 free bytes are its own, anew at each start, and two honest parties may get different bytes. The code reads these
bytes, and refuses another form, equal keys and a partner's key that fails the test of the KEM. A share keeps its committee, and a store also shows its bytes. Corrupt machines still get a seed, which no step reads.

*The caller* keeps the duties of those files. A key run starts only on bytes that hold the threshold and the size of the committee in their role (the machine's own, the old one of the named part, or for an old party a committee of
the set-up) and, at the place of each honest member, that member's true key. This test of the caller stands for the approval of a description by the operators, and it binds each honest key to one committee. Batches start with no approval. No party can make this test, and the code, which finds its own place by its key, answers a start on other bytes (`Answers`, `GuardIsCaller`). A caller meets it for the keys by a channel that proves
each member as the sender of its key. By reading, threshold, size and places come from the operators, and the old description from the key file. By reading, a machine that starts a key generation, or hands its share on, beside keys of the attacker alone gives the attacker that key or share, so one lapse loses it. The caller of an old
party finds the new committee by these keys. Of the old description at a new party the keys at corrupt places and the free bytes are the attacker's, the rest is an ideal test that stands for the key file, and no claim on the code says that it is the stored one. The caller gives the last reply of a key run to confirm and says one byte if it passes.

*Descriptions.* Many descriptions, key generations and moves may share one set of honest keys, also after a share was stored, and they count against the caps. All share the keys, hedges and places of the honest members,
so new honest keys lie in another committee of the set-up or in another instance of the game. Places are fixed before keys, so a committee ordered by its keys is outside, and a machine never takes a place that copies its key. A corrupt place may list the key of an honest machine of a third committee, which runs there. No claim says on which description a key was made or moved.

*The KEM* has the lengths of ML-KEM-1024 under each key that passes its test, honest keys pass it, its calls are taken to return on each string and to refuse exactly where the test fails, and so a panic of ML-KEM on a chosen key is outside.
The relay, the reduction and the solvers run the test and encapsulation on strings of the attacker at no counted cost, so the terms are read for a KEM that is cheap on all strings and shows no honest secret there.
The limits, terms and figures of `OnBytes/ChosenMoves/Game` and `OnBytes/ChosenMoves/Statement` go first: against a classical attacker masks and collisions cost about 2^-239 at 2^128 calls and are void from about 2^247. In the
quantum bounds the masks cost about 2^-106 at 2^128 calls in superposition, and the term for collisions on 496 bits is at least 2^-103 at 2^128 classical calls and void from about 2^162. The key-only term leads at 2^23 keys, with the figures that `MoulinSealedBound/Moves/Statement` gives by the rule for lattice attacks. A generic search alone gives about 2^-33.8 for the key-only term over 2^23 keys at 2^128 calls in depth 2^32, at eight calls in eight layers for each call, void once calls times layers reach about 2^193.9 (all by hand). The others are those of `MoulinSealedBound/Moves/Statement`, but for its limits on chosen keys, on one description and on runs beside a corrupt machine. Its rounded figures on coins in six layers for each layer stand for the eight here. Starts are not capped
below 2^59 steps, and the caps, the budget and the trust stand in the goal. By hand, at a failure rate of 2^-175 and a spread of 2^-256, failures and repeats of the KEM leave no margin above about 2^-99 among 256 machines and 2^-83 among 2^15 at a start
in each step, and the two advantages in IND-CCA2 are larger.
No run within the premises of the bounds is shown to store a share, no run signs, and the goal on forgery is not shown won. -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Refine.MoulinSealedBound.Keys (pointsOf)
open MoulinMajority.Sessions (types holding)
open Refine.Moulin (Tables Rest upper slice Laid part)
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
/-- Committee ρ with the bytes y, as the game without key runs reads it. -/
def setting (ρ : ℕ) (y : Bytes) : Setting G Unit := ⟨.ret ((), fun _ => false), (formOf (wire X.K G)).level, ρ, y, fun _ => []⟩
/-- The bytes y hold the threshold and the size of committee ρ, and the true key of each honest member. -/
def Approved (y : Bytes) (ρ : ℕ) : Prop := let S := G.members ρ
  S.Nonempty ∧ y.take 2 = [G.threshold ρ, #S].map (.ofNat 256) ∧ ∀ j ∈ S \ G.corrupt, Making.keyAt y j = pk j
/-- The code reads the bytes y of committee ρ. If this call refuses bytes that list the committee with different keys, the attacker wins. A refusal by a later call is silence. -/
def reading {β : Type} (y : Bytes) (ρ : ℕ) (refused : Option β) (f : committee.Committee → Option β) : Option β :=
  if ¬ Approved pk y ρ then refused else after (committee.Committee.read (slice y)) fun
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
  let moves (key : KeyInfo) (ρ' : ℕ) (r : Result (core.result.Result (sealed.party.Reshare × alloc.vec.Vec U8) Abort)) := after r fun
    | .Ok (s, m) => match shape key.committee ρ' with
      | some (.reshare S _ _, _) => if m.val.length = 64 + 1568 * #(mates i (.reshare S key ρ')) then
          some ({ greets m with trusts := joins.map (named, ·) }, put (.moving s (.reshare S key ρ') false none 0)) else none
      | _ => none
    | .Err _ => refused
  if d.procs p ≠ none then refused else after (sealed.Source.new (arr _ u) (arr _ hedge) ⟨BitVec.ofFin period⟩) fun source =>
    match joins with
    | some key => if part task 1 = [3] then reading pk new own refused fun c => reading pk old key.committee refused fun c' => sharing X named c' key fun shared =>
        moves key own (sealed.party.Reshare.take shared c (arr _ seed) (slice task) source) else refused
    | none => if part task 1 = [1] then reading pk old own refused fun c => after (sealed.party.KeyGen.start c (arr _ seed) (slice task) source) fun
        | .Ok (s, m) => if shape own own = some (.keygen own, []) ∧ m.val.length = 64 + 1568 * #(mates i (.keygen own)) then some (greets m, put (.making s false none 0)) else none
        | .Err _ => refused
      else match d.shares.find? fun x => bytes x.2.public.name.val = named with
        | none => refused
        | some (key, share) => if part task 1 = [3] then
            (univ.filter fun j => Approved pk new (G.committee j)).min.elim refused fun j =>
              reading pk new (G.committee j) refused fun c => moves key (G.committee j) (sealed.party.Reshare.give share c (arr _ seed) (slice task) source)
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
      ({ word := .octets (bytes m.val), mark := some (t, id, age), stored := some key, «name» := bytes x.public.name.val
         about := bytes x.public.committee.bytes.val }, { put s with shares := d.shares ++ [(key, x)] })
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
  | .using e kept, y => (MoulinSealedBound.feeds (setting X (G.committee i) []) X (((keyIn e.t).toList.map (i, ·, 0)), 0, 0) ⟨d.armed, fun _ => some e⟩ p e y).map fun z =>
      ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map (.using · kept)) })
  | _, _ => some ({}, d)
/-- The call that signs a key file in phase k, on the share of the batch, once the message is approved. The caller takes the old name from the report that the network names, and refuses another report than its own. -/
def files (p k : ℕ) (report y : Bytes) : Seat G → Option (Said G × Bench G) := letI := X.ext; let refused := some (({} : Said G), d); fun
  | .using e (some share) => match e.stands, e.t.afterCommit with
    | .ready b phases, .batch S key _ => let old := slice (part report 5); let put (s : MoulinSealedBound.Seat G) := { d with procs := update d.procs p (some (.using s (some share))) }
      if phases k = none ∧ ⟨holding G Unit (formOf (wire X.K G)).level (keyIn e.t).toList key, S, part y 2, .attempts ((part y 1).tail.map (·.val))⟩ ∈ d.armed then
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
  | .inr (.open p task period u joins old new) => opens X pk i seed hedge d p task period u joins old new
  | .inr (.copy p p') => some ({}, if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.feed p y) => (d.procs p).elim (some ({}, d)) fun e => feeds X i d p e y
  | .inr (.file p k report y) => (d.procs p).elim (some ({}, d)) (files X d p k report y)

/-! ## The game -/
/-- The record of commands, answers and corruptions as the goals read it, the seeds and hedges, and the machines. -/
structure World (K : MoulinMajority.Kem) (G : Setup) where
  (log : Log (layered (wire K G))) (seed hedge : Party G → Dig) (bench : Party G → Bench G := fun _ => {}) (broke : Bool := false)
variable {K : MoulinMajority.Kem}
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
def chance (K : MoulinMajority.Kem) (r : Rest) (win : Goal (layered (wire K G)) α) (A : Adversary G α) : ℝ := upper fun d => play (tablesOf K r d) win A True

/-! ## The claims -/
/-- Each call passes on to the game on bytes, but for bids that Short refuses. -/
def lift (K : MoulinMajority.Kem) (G : Setup) (α : Type) :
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
structure Suits (G : Setup) (K : MoulinMajority.Kem) : Prop where
  (laid : Laid G) (sized : Refine.Moulin.Sized K) (valid : ∀ x, K.key (K.gen x).1) (wide : System.Platform.numBits = 64)
/-- What is won on the code is won on bytes. -/
def Transfer : Prop := ∀ (G : Setup) K r, Suits G K →
  (∀ A, chance K r forged A ≤ reach K forged ((lift K G _).run A)) ∧ (∀ A, chance K r forgedHere A ≤ reach K forgedHere ((lift K G _).run A)) ∧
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
/-- With at most e honest parties that fork in each session of all keys, among its signers or, in a key run, its first committee, where f + e is below the threshold, a forgery or a right secret on the code
within the caps and the trust costs no more than the win on bytes, which is one within the budget and the caps, or one ciphertext to an honest party with two secrets, or two values under one name. -/
def Borne : Prop := ∀ (G : Setup) K r (e : ℕ → ℕ), Suits G K → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, chance K r (fun (f : Claim) g => do
    pure ((← (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤
      reach K forgedHere ((lift K G _).run A)) ∧
  ∀ A, chance K r (fun a g => do pure ((← found a g) ∧ Forked g.log e ∧ Capped g.log)) A ≤ reach K (RealKem.exposed (wire K G)) ((lift K G _).run A)
/-- At most M steps and reads of the directory together, of which at most S ask to start a key run, refused ones included. -/
def Paced (A : Adversary G α) (M S : ℕ) : Prop := Sends Call.isOra A M ∧ ∀ i, Law.Calls Call.makes (A i) S
/-- Forgery on the code under the key's own approvals, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run A)
  chance K r forgedHere A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) forgedHere m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run A.shadow)
  Near (chance K r forgedHere A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) forgedHere m S B + byteTerm K G (.quantum n d h) M)
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits G K → T.Codes G → Fits G (n + 5 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run ((lift K G _).run A)
  chance K r (RealKem.exposed (wire K G)) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 5 * M)) G (own G m) m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.counted n) M
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run A.shadow)
  Near (chance K r (RealKem.exposed (wire K G)) A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
end Refine.MoulinSealedBound.ChosenMoves
