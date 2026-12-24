import Graupel.Adaptive.Game
import Graupel.Adaptive.Whole.Statement.Masks
import Graupel.Adaptive.Whole.Statement.Sums
/-! # Graupel under adaptive corruption: requests on single attempts

An honest party answers one request for each step of each attempt. A corruption is a short sequence of requests: mark
gives the share, unseal opens the party's commitments, settle fixes w for views on which all other signers have sent,
sync fixes the party's pads on one input, and finish gives the keys. The file gives the requests and the rules under
which they are answered (Code.serve). The rules hold public data alone. The games of the proof and the layer imitate
share them and differ in a Code. Some tests range over all strings, batches or handles. Each is a lookup in a table with
finitely many entries, and it reads no secret. The lists of values μ, the test frees and the flags bad serve the games of
the proof: no reply depends on them. -/
noncomputable section
namespace Graupel.Falls.Wide
export Graupel.Proof.Sign (Name Top Public Output raised)
export Graupel.Proof.Up (Stem Pads Seeds seals handle)
export Graupel.Falls.Sums (Place)
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
variable {Z σ β : Type} {R : Z → Type} {E : Evaluator}

/-! ## Public data -/
/-- The hash, the threshold n, the number N of parties and the table. -/
structure Setting (E : Evaluator) where (F : Primitives E) (n N : ℕ) (T : Table)
/-- What a party fixes when it binds to a batch: the task, the commitments to the coin, the coin and the blocks. -/
structure Fixed (E : Evaluator) where (t : Task) (L : ByParty Digest) (coin : Digest) (blocks : List E.Block)
/-- What a party has seen at step W1: the batch, the bodies, the attempts and μ. -/
structure Content (E : Evaluator) extends Fixed E where (x : Bodies) (I : Finset Attempt) (μ : Bytes)
/-- What fixes the name of a pad: the view so far, the attempt, and the ciphertexts that the name hashes. -/
inductive Input (E : Evaluator)
  | w (B : Fixed E) (a : Attempt)
  | value (W : Content E) (o : Seeds) (a : Attempt) (ct : Ciphertext)
  | lock (W : Content E) (o : Seeds) (v' : ByAttempt (Fin P4)) (a : Attempt) (ct : Ciphertext) (halves : Fin 5 → RQ)
  | response (W : Content E) (o : Seeds) (v' : ByAttempt (Fin P4)) (a : Attempt) (ct : Ciphertext)
variable (P : Setting E)
/-- The digests that a party computes. -/
def Setting.handle : Digest := P.F.hash (.sharing P.T.toPublished P.n P.N)
def Setting.tid (t : Task) : Digest := P.F.hash (.task P.handle t)
def Fixed.rid (B : Fixed E) : Digest :=
  P.F.hash (.blocks (P.F.hash (.batch (P.tid B.t) B.L B.coin)) (B.blocks.map fun b => P.F.hash (.block b)))
def Content.view (W : Content E) : Digest := P.F.hash (.request (P.F.hash (.bodies (W.rid P) W.x)) W.I W.μ)
def Content.told (W : Content E) (o : Seeds) : Digest := P.F.hash (.openers (W.view P) o)
def Content.last (W : Content E) (o : Seeds) (v' : ByAttempt (Fin P4)) : Digest := P.F.hash (.values (W.told P o) v')
/-- The batch, the attempt, the masked value and the context of an input. -/
def Input.batch : Input E → Fixed E | w B _ => B | value W .. | lock W .. | response W .. => W.toFixed
def Input.attempt : Input E → Attempt | w _ a | value _ _ a _ | lock _ _ _ a .. | response _ _ _ a _ => a
def Input.masked : Input E → Masked | w .. => .w | value .. => .value | lock .. => .lock | response .. => .response
def Input.context : Input E → Context
  | w B a => ⟨B.rid P, a, 0⟩
  | value W o a ct => ⟨W.told P o, a, P.F.hash (.ciphertext ct)⟩
  | lock W o v' a ct halves => ⟨W.last P o v', a, P.F.hash (.lock (P.F.hash (.ciphertext ct)) fun k => P.F.hash (.half (halves k)))⟩
  | response W o v' a ct => ⟨W.last P o v', a, P.F.hash (.ciphertext ct)⟩
/-- The name at which the pads are read, and the signers. -/
def Input.name (x : Input E) : Masked × Context := (x.masked, x.context P)
def Input.set (x : Input E) : Finset Party := x.batch.t.signers
/-- One attempt at one party: the party, its string, the batch, the attempt and its block. -/
structure At (E : Evaluator) where (j : Party) (s : Seed) (B : Fixed E) (a : Attempt) (b : E.Block)
/-- The same after step W2, with the view, the openers and the pick. -/
structure Live (E : Evaluator) extends At E where (W : Content E) (o : Seeds) (pick : Pick)
/-- The inputs on which this party sends, as its build forms them. -/
def Live.onValue (y : Live E) : Input E := .value y.W y.o y.a (E.valueAt y.j P.T y.b y.a.position y.pick.2)
def Live.products (y : Live E) (l' : Fin P4) (k : Fin 5) : Ciphertext :=
  E.switch y.j P.T k (E.lockInput y.j P.T y.b y.a.position y.pick.2 l' k)
def Live.onLock (y : Live E) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : Input E :=
  .lock y.W y.o v' y.a (E.valueAt y.j P.T y.b y.a.position y.pick.2) fun k => (y.products P l' k).2
def Live.onResponse (y : Live E) (v' : ByAttempt (Fin P4)) : Input E := .response y.W y.o v' y.a (P.T.ctResponse y.pick.2)

/-! ## The rules' memory -/
/-- A batch that a party began: the task, the number of its first block, the commitment to the coin, the list on which
it was opened, and what the coin gave. -/
structure Slot (E : Evaluator) where (t : Task) (no : ℕ) (c : Digest) (L : Option (ByParty Digest)) (B : Option (Fixed E))
/-- The steps that a party took on an attempt: the block with the commitment, the view with the message, whether the
message of W1 went out, the openers with the pick, whether v was sent, and the reported values. -/
structure Try (E : Evaluator) where
  (fixed : Option (E.Block × Digest)) (asked : Option (Content E × Bytes)) (sent : Bool) (steered : Option (Seeds × Option Pick))
  (told : Bool) (closed : Option (ByAttempt (Fin P4) × Fin P4))
/-- The name of an honest commitment. -/
abbrev Handle := Commit.Handle (seals caps engine)
/-- The blocks begun so far, the batches, the string of each bound batch, the attempts, the honest signers of each
attempt whose w was fixed and the number of these attempts, the openers that are known, the commitments that were opened, the tasks, the
lists on which a coin was opened, the record on pads, the party whose corruption is under way, the keys shown, the
values μ of opened and of released messages, and a flag for two tasks with one hash. -/
structure Memory (E : Evaluator) where
  (next : ℕ) (slot : Party → Seed → Option (Slot E)) (bound : Party → Fixed E → Option Seed)
  (tries : Party → Fixed E → Attempt → Try E) (settled : Fixed E → Attempt → Option (Finset Party)) (count : ℕ)
  (opener : Handle → Option Opener) (opened : Handle → Bool) (tasks : List Task) (listed : List (Task × ByParty Digest))
  (book : Book (Input E)) (falling : Option Party) (keys : Party × Party → Option Key) (mus freed : List Bytes) (bad : Bool)
/-- The empty memory. -/
def Memory.start : Memory E := ⟨0, fun _ _ => none, fun _ _ => none, fun _ _ _ => ⟨none, none, false, none, false, none⟩,
  fun _ _ => none, 0, fun _ => none, fun _ => false, [], [], .start, none, fun _ => none, [], [], false⟩
namespace Memory
variable (m : Memory E)
/-- The record of an attempt after a step. -/
def put (j : Party) (B : Fixed E) (a : Attempt) (y : Try E) : Memory E :=
  { m with tries := update m.tries j (update (m.tries j) B (update (m.tries j B) a y)) }
/-- Party j may take a step: it is not corrupted, and no corruption is under way. -/
def Free (j : Party) : Prop := m.falling = none ∧ j ∉ m.book.marked
/-- The data of an attempt on which j has committed, with the handle and the commitment. -/
def at' (j : Party) (B : Fixed E) (a : Attempt) : Option (At E × Handle × Digest) := do
  let s ← m.bound j B; let y ← m.slot j s; let f ← (m.tries j B a).fixed; let h ← handle (some a.position) (y.no + a / 7)
  pure (⟨j, s, B, a, f.1⟩, h, f.2)
/-- The same once a challenge is picked. -/
def live (j : Party) (B : Fixed E) (a : Attempt) : Option (Live E) := do
  let u ← m.at' j B a; let w ← (m.tries j B a).asked; let o ← (m.tries j B a).steered; let p ← o.2
  pure ⟨u.1, w.1, o.1, p⟩
/-- The input of kind k on which j sent in this attempt. For w it is the attempt itself. -/
def input (j : Party) (B : Fixed E) (a : Attempt) : Masked → Option (Input E)
  | .w => some (.w B a)
  | .value => (m.live j B a).map (·.onValue P)
  | .lock => do let y ← m.live j B a; let v ← (m.tries j B a).closed; pure (y.onLock P v.1 v.2)
  | .response => do let y ← m.live j B a; let v ← (m.tries j B a).closed; pure (y.onResponse P v.1)
/-- All commitments of i are opened. -/
def Bare (i : Party) : Prop := (∀ s, ∀ y ∈ m.slot i s, ∀ h ∈ handle none y.no, m.opened h) ∧ ∀ B a, ∀ u ∈ m.at' i B a, m.opened u.2.1
/-- The commitment whose opener is read at the point z, if any. -/
def owner (z : Place) : Option Handle := (m.slot z.j z.string).bind fun y => match z.u with
  | .coinOpener => if z.x = ⟨P.tid y.t, 0, 0⟩ then handle none y.no else none
  | .wOpener => y.B.bind fun B => (m.at' z.j B z.x.attempt).bind fun u =>
      if u.1.s = z.string ∧ z.x = ⟨B.rid P, z.x.attempt, 0⟩ then some u.2.1 else none
  | _ => none
end Memory

/-! ## Requests and rules -/
/-- The requests. A batch is named by the party's string until it is bound, and then by its data B. -/
inductive Call (E : Evaluator)
  | ora (z : Query) | coin (j : Party) (s : Seed) (t : Task) | reveal (j : Party) (s : Seed) (L : ByParty Digest)
  | toss (j : Party) (s : Seed) (o : ByParty Opener) | bind (j : Party) (s : Seed) | fix (j : Party) (B : Fixed E) (a : Attempt)
  | ask (j : Party) (B : Fixed E) (x : Bodies) (I : Finset Attempt) (msg : Bytes) | settle (W : Content E) (a : Attempt)
  | bare (j : Party) (s : Seed) | unseal (j : Party) (B : Fixed E) (a : Attempt) | emit (j : Party) (W : Content E)
  | steer (j : Party) (B : Fixed E) (a : Attempt) (o : Seeds) | tell (j : Party) (B : Fixed E) (a : Attempt)
  | close (j : Party) (B : Fixed E) (a : Attempt) (v' : ByAttempt (Fin P4))
  | mark (i : Party) | sync (j : Party) (B : Fixed E) (a : Attempt) (k : Masked) | finish
/-- The replies, where none is a refusal or a failed test. -/
abbrev Call.Reply : Call E → Type
  | ora z => z.Ans | coin .. => Option Digest | reveal .. => Option Opener | toss .. => Option (Fixed E) | bind .. => Unit
  | fix .. => Option (Digest × Rounded) | ask .. => Option Bytes | settle .. | bare .. | .unseal .. | sync .. => Unit
  | emit .. => Option (ByAttempt Opener × ByParty Key) | steer .. => Option (Option Pick) | tell .. => Option ValueShare
  | close .. => Option (LockShare × ResponseShare) | mark _ => Option RQ | finish => Option (Party → Key)
/-- Marks oracle calls. -/
def Call.isOra : Call E → Bool | ora _ => true | _ => false
/-- The parts in which the games and the layer differ, with a state σ of their own. Some read the memory before the step. -/
structure Code (R : Z → Type) (E : Evaluator) (σ : Type) where
  /-- The oracles below, the commitment oracle, the coin's oracle and the gate's oracle. -/
  (up : (z : Top) → Prog Z R (z.Ans engine)) (commit : Stem → Opener → σ → Prog Z R (Digest × Digest × Rounded))
  (coin : Memory E → Digest → ByParty Digest → List Digest → σ → Prog Z R (Digest × σ))
  (gate : Digest → Party → Key → Attempt → σ → Prog Z R Opener)
  /-- The PRF under a key that was not shown for the pair that the input names, and under the shown key: a pad, a gate value or coins. key gives the key of a pair at a corruption. -/
  (other : Key → (x : PrfInput) → Prog Z R x.Ans) (edge : (k : Masked) → Context → Party → Party → σ → Prog Z R (k.Pad × σ))
  (value : Gate.Edge → σ → Prog Z R (Key × σ)) (look : (z : Place) → Prog Z R z.Ans) (key : Party × Party → Prog Z R Key)
  /-- Commits to a piece of the coin or to w, opens such a commitment, and tests an opener. -/
  (lot : Handle → Party → Seed → Digest → σ → Prog Z R (Digest × σ)) (fix : Handle → At E → σ → Prog Z R ((Digest × Rounded) × σ))
  (bare : Handle → Party → Seed → Digest → σ → Prog Z R (Opener × σ)) («unseal» : Handle → At E → σ → Prog Z R (Opener × σ))
  (test : Stem → Digest → Opener → σ → Prog Z R (Option (Digest × Rounded) × σ))
  /-- The steps of signing. -/
  (settle : Memory E → Content E → Attempt → σ → Prog Z R σ) (free : Digest → Party → Attempt → Opener → σ → Prog Z R σ)
  (emit : Party → Seed → Content E → σ → Prog Z R ((ByAttempt Opener × ByParty Key) × σ))
  (tell : Memory E → Live E → σ → Prog Z R (ValueShare × σ))
  (close : Memory E → Live E → ByAttempt (Fin P4) → Fin P4 → σ → Prog Z R ((LockShare × ResponseShare) × σ))
  /-- A corruption: the share, and the pads of i on one input. -/
  (mark : Party → σ → Prog Z R (RQ × σ)) (sync : Memory E → Input E → Party → σ → Prog Z R σ)
  /-- The test for a release at one party. Only the games of the proof read it. -/
  frees : Live E → Fin P4 → Prop
/-- The pair whose key an input of the PRF names. -/
def pair : PrfInput → Party × Party | .pad i j .. | .gate i j .. => (i, j) | .coins i .. => (i, i)
variable (c : Code R E σ)
/-- The PRF under the shown key of the pair that x names. A point that gave an opener gives it again. -/
def Code.shown (m : Memory E) (s : σ) : (x : PrfInput) → Prog Z R (x.Ans × Memory E × σ)
  | .pad i j k x => (fun r => (r.1, { m with book := m.book.edge (Input.name P) Input.set (k, x) i j }, r.2)) <$> c.edge k x i j s
  | .gate i j d k => (fun r => (r.1, m, r.2)) <$> c.value ((i, j), d, k) s
  | .coins i string .coinOpener x => (·, m, s) <$> ((m.owner P ⟨i, string, .coinOpener, x⟩).elim
      (c.look ⟨i, string, .coinOpener, x⟩) fun h => pure ((m.opener h).getD 0))
  | .coins i string .wOpener x => (·, m, s) <$> ((m.owner P ⟨i, string, .wOpener, x⟩).elim
      (c.look ⟨i, string, .wOpener, x⟩) fun h => pure ((m.opener h).getD 0))
  | .coins i string u x => (·, m, s) <$> c.look ⟨i, string, u, x⟩
/-- The oracles of the game. -/
def Code.oracle (m : Memory E) (s : σ) : (z : Query) → Prog Z R (z.Ans × Memory E × σ)
  | .inl (.H x) => (·, m, s) <$> c.up (.inl (.inl (.inl (.h x))))
  | .inl (.expandA ρ) => (·, m, s) <$> c.up (.inr (.a ρ))
  | .inl (.halvesSk seed) => (·, m, s) <$> c.up (.inr (.main seed))
  | .inl (.halvesOk seed) => (·, m, s) <$> c.up (.inr (.sub seed))
  | .inl (.coinCommit tid i o) => (fun y => ((y.1, y.2.1), m, s)) <$> c.commit (.coin tid i) o s
  | .inl (.coin tid L pieces) => (fun r => (r.1, m, r.2)) <$> c.coin m tid L pieces s
  | .inl (.blockId coin b) => (·, m, s) <$> c.up (.inl (.inr (.name coin b)))
  | .inl (.streams id) => (·, m, s) <$> c.up (.inl (.inr (.gen id)))
  | .inl (.wCommit rid a i o) => (fun y => ((y.1, y.2.2), m, s)) <$> c.commit (.w rid a i) o s
  | .inl (.gate view i κ a) => (·, m, s) <$> c.gate view i κ a s
  | .inl (.lockMatrix rid a ct tag) => (·, m, s) <$> c.up (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))
  | .inl (.zMask rid a i uk) => (·, m, s) <$> c.up (.inl (.inl (.inl (.hide (rid, a) i uk))))
  | .inr (k, x) => if m.keys (pair x) = some k then c.shown P m s x else (·, m, s) <$> c.other k x
/-- Tests the openers o of the parties of l against the list L, and gives the streams of the tests that pass. -/
def Code.tests (stem : Party → Stem) (L : ByParty Digest) (o : ByParty Opener) :
    List Party → σ → Prog Z R (ByParty (Digest × Rounded) × σ)
  | [], s => pure (fun _ => none, s)
  | k :: l, s => c.test (stem k) ((L k).getD 0) ((o k).getD 0) s >>= fun r =>
      (fun t => (update t.1 k r.1, t.2)) <$> Code.tests stem L o l r.2
/-- The memory once the honest signers H have sent the lock of attempt a of B at the value l': μ is listed if the test holds at each of them. -/
def Code.note (m : Memory E) (B : Fixed E) (a : Attempt) (H : Finset Party) (μ : Bytes) (l' : Fin P4) : Memory E :=
  if ∀ k ∈ H, ∃ y ∈ m.live k B a, c.frees y l' then { m with freed := μ :: m.freed } else m
/-- The rules. Each step of a batch or an attempt comes once and in order, at a party that may step. A refusal changes
nothing. -/
def Code.serve : (x : Call E) → Memory E × σ → Prog Z R (x.Reply × Memory E × σ)
  | .ora z, (m, s) => c.oracle P m s z
  -- B1 and B2. Before it opens, the party names the entries of the list by one test each.
  | .coin j string t, (m, s) => match handle none m.next with
    | some h => if m.Free j ∧ m.slot j string = none ∧ j ∈ t.signers ∧ P.n ≤ #t.signers ∧ m.next + t.extra < caps.blocks then
        (fun r => (some r.1, { m with
          next := m.next + t.extra + 1, slot := update m.slot j (update (m.slot j) string (some ⟨t, m.next, r.1, none, none⟩))
          tasks := t :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ t ∧ P.tid t' = P.tid t) }, r.2)) <$>
          c.lot h j string (P.tid t) s
      else pure (none, m, s)
    | none => pure (none, m, s)
  | .reveal j string L, (m, s) => match m.slot j string with
    | some y => match handle none y.no with
      | some h => if m.Free j ∧ y.L = none ∧ ¬ m.opened h ∧ On (· ∈ y.t.signers) L ∧ L j = some y.c then do
          let t ← c.tests (.coin (P.tid y.t)) L (fun _ => none) y.t.signers.sort s; let r ← c.bare h j string (P.tid y.t) t.2
          pure (some r.1, { m with
            slot := update m.slot j (update (m.slot j) string (some { y with L := some L })), listed := (y.t, L) :: m.listed
            opener := update m.opener h (some r.1), opened := update m.opened h true }, r.2)
        else pure (none, m, s)
      | none => pure (none, m, s)
    | none => pure (none, m, s)
  -- B3 and B4.
  | .toss j string o, (m, s) => match m.slot j string with
    | some ⟨t, no, own, some L, none⟩ => if m.Free j then do
        let r ← c.tests (.coin (P.tid t)) L o t.signers.sort s
        if ∀ k ∈ t.signers, (r.1 k).isSome then do
          let coin ← c.coin m (P.tid t) L (t.signers.sort.map fun k => ((r.1 k).getD 0).1) r.2
          let α ← Up.streams c.up coin.1 t.extra
          let B : Fixed E := ⟨t, L, coin.1, List.ofFn fun b => E.eval P.T (α b)⟩
          pure (some B, { m with slot := update m.slot j (update (m.slot j) string (some ⟨t, no, own, some L, some B⟩)) }, coin.2)
        else pure (none, m, r.2)
      else pure (none, m, s)
    | _ => pure (none, m, s)
  | .bind j string, (m, s) => pure ((), ((m.slot j string).bind (·.B)).elim m fun B =>
      if m.Free j ∧ (∀ b ∈ B.blocks, E.passes b) ∧ ∀ B', (m.bound j B').isSome → B'.rid P ≠ B.rid P then
        { m with bound := update m.bound j (update (m.bound j) B (some string)) } else m, s)
  | .fix j B a, (m, s) => match (do
      let string ← m.bound j B; let y ← m.slot j string; let b ← B.blocks[a.val / 7]?
      let h ← handle (some a.position) (y.no + a / 7); pure ((⟨j, string, B, a, b⟩ : At E), h)) with
    | some u => if m.Free j ∧ (m.tries j B a).fixed = none then (fun r => (some r.1,
        m.put j B a { m.tries j B a with fixed := some (u.1.b, r.1.1) }, r.2)) <$> c.fix u.2 u.1 s else pure (none, m, s)
    | none => pure (none, m, s)
  -- W1: take the attempts, fix w once all honest signers have taken them on one view, open, and send.
  | .ask j B x I msg, (m, s) => if m.Free j ∧ I.Nonempty ∧ ∀ a ∈ I, (m.tries j B a).asked = none ∧
        On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2 then
      (fun μ => (some μ, { m with tries := update m.tries j (update (m.tries j) B fun a => if a ∈ I then
        { m.tries j B a with asked := some (⟨B, x, I, μ⟩, msg) } else m.tries j B a) }, s)) <$> digest (Up.hashing c.up) P.T.pk msg
    else pure (none, m, s)
  | .settle W a, (m, s) => let H := W.t.signers \ m.book.marked
    if a ∈ W.I ∧ m.settled W.toFixed a = none ∧ H.Nonempty ∧ (∀ k ∈ H, (m.tries k W.toFixed a).asked.map (·.1) = some W) ∧
        (∀ i ∈ m.falling, m.Bare i) ∧ m.count < caps.tries then
      (fun s => ((), { m with
        settled := update m.settled W.toFixed (update (m.settled W.toFixed) a (some H)), count := m.count + 1
        book := m.book.all (Input.name P) Input.set (.w W.toFixed a), mus := W.μ :: m.mus }, s)) <$> c.settle m W a s
    else pure ((), m, s)
  | .bare j string, (m, s) => match (do let y ← m.slot j string; let h ← handle none y.no; pure (y, h)) with
    | some (y, h) => if m.falling = some j ∧ ¬ m.opened h then (fun r => ((), { m with
        opener := update m.opener h (some r.1), opened := update m.opened h true }, r.2)) <$> c.bare h j string (P.tid y.t) s
      else pure ((), m, s)
    | none => pure ((), m, s)
  | .unseal j B a, (m, s) => match m.at' j B a with
    | some (u, h, _) => let H := (m.settled B a).getD ∅
      if ¬ m.opened h ∧ (j ∈ H ∨ m.falling = some j) then do
        let r ← (m.opener h).elim (c.unseal h u s) fun o => pure (o, s)
        let s ← (m.tries j B a).asked.elim (pure r.2) fun w => c.free (w.1.view P) j a r.1 r.2
        pure ((), { m with
          opener := update m.opener h (some r.1), opened := update m.opened h true
          book := if j ∈ H then m.book else (B.t.signers.erase j).sort.foldl
            (fun b k => b.edge (Input.name P) Input.set (.w, ⟨B.rid P, a, 0⟩) (min j k) (max j k)) m.book }, s)
      else pure ((), m, s)
    | none => pure ((), m, s)
  | .emit j W, (m, s) => match m.bound j W.toFixed with
    | some string => if m.Free j ∧ W.I.Nonempty ∧
          ∀ a ∈ W.I, (m.tries j W.toFixed a).asked.map (·.1) = some W ∧ ¬ (m.tries j W.toFixed a).sent then
        (fun r => (some r.1, { m with tries := update m.tries j (update (m.tries j) W.toFixed fun a => if a ∈ W.I then
          { m.tries j W.toFixed a with sent := true } else m.tries j W.toFixed a) }, r.2)) <$> c.emit j string W s
      else pure (none, m, s)
    | none => pure (none, m, s)
  -- W2. If the party's own commitment is not opened, its opener is fetched only if the given one passes the test.
  | .steer j B a o, (m, s) => match m.at' j B a, (m.tries j B a).asked with
    | some (u, h, own), some (W, _) => if m.Free j ∧ (m.tries j B a).sent ∧ (m.tries j B a).steered = none then do
        let t ← c.tests (.w (B.rid P) a) (W.x a).2 (o a) B.t.signers.sort s
        if ∀ k ∈ B.t.signers, (t.1 k).isSome then do
          let r ← (m.opener h).elim (c.unseal h u t.2) fun r => pure (r, t.2)
          let m := { m with opener := update m.opener h (some r.1) }
          if o a j = some r.1 ∧ (W.x a).2 j = some own then
            (fun p => (some p, m.put j B a { m.tries j B a with steered := some (o, p) }, r.2)) <$>
              Up.steer c.up P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, ((t.1 k).getD 0).2)
          else pure (none, m, r.2)
        else pure (none, m, t.2)
      else pure (none, m, s)
    | _, _ => pure (none, m, s)
  | .tell j B a, (m, s) => match m.live j B a with
    | some y => if m.Free j ∧ ¬ (m.tries j B a).told then (fun r => (some r.1, { m.put j B a { m.tries j B a with told := true } with
        book := m.book.send (Input.name P) Input.set (y.onValue P) j }, r.2)) <$> c.tell m y s else pure (none, m, s)
    | none => pure (none, m, s)
  -- W3. The input on z comes before that on the lock.
  | .close j B a v', (m, s) => match m.live j B a, v' a with
    | some y, some l' => if m.Free j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none then
        let x := y.onLock P v' l'
        let b := (m.book.send (Input.name P) Input.set (y.onResponse P v') j).send (Input.name P) Input.set x j
        let m' := { m.put j B a { m.tries j B a with closed := some (v', l') } with book := b }
        (fun r => (some r.1, if b.Last Input.set x j then c.note m' B a (b.honest Input.set x) y.W.μ l' else m', r.2)) <$>
          c.close m y v' l' s
      else pure (none, m, s)
    | _, _ => pure (none, m, s)
  -- A corruption.
  | .mark i, (m, s) => if m.Free i ∧ #m.book.marked + 1 < P.n then
      (fun r => (some r.1, { m with book := m.book.mark i, falling := some i }, r.2)) <$> c.mark i s else pure (none, m, s)
  | .sync j B a k, (m, s) => match m.falling, m.input P j B a k with
    | some i, some x => let H := m.book.honest Input.set x
      if x ∈ m.book.seen ∧ i ∈ H ∧ (H.erase i).Nonempty ∧ (k = .lock → ∀ z ∈ m.input P j B a .response, i ∉ m.book.honest Input.set z) then
        let m' := { m with book := m.book.drop Input.set x i }
        (fun s => ((), match x with
          | .lock W _ v' .. => if i ∉ m.book.sent x ∧ m.book.Last Input.set x i then
              c.note m' B a (H.erase i) W.μ ((v' a).getD 0) else m'
          | _ => m', s)) <$> c.sync m x i s
      else pure ((), m, s)
    | _, _ => pure ((), m, s)
  | .finish, (m, s) => match m.falling with
    | some i => if m.Bare i ∧ ∀ x ∈ m.book.seen, i ∉ m.book.honest Input.set x then
        (fun K => (some K, { m with
          falling := none, keys := fun p => if p.1 = i ∧ i ≤ p.2 then some (K p.2) else if p.2 = i ∧ p.1 ≤ i then some (K p.1) else m.keys p }, s)) <$>
          each 128 fun j => (m.keys (min i j, max i j)).elim (c.key (min i j, max i j)) pure
      else pure (none, m, s)
    | none => pure (none, m, s)
end Graupel.Falls.Wide
