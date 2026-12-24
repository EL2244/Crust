import Refine.MoulinMajorityFull.Proof.AbsTables
/-! # The host of a process, the line of a run, and a chain that waits

These are the models of what lies behind link/line.rs and participant/host.rs, where the translation stops. They name
no translated type.

*Host.* A host is what a process has from its machine: a random source, a disk and the seed of its ML-KEM host key. In
the game on code the attacker names the hedge of the source at a restart. Before each call it names the count of the
source and the faults: whether the source fails, whether the disk can tell that a file is missing, and whether a write
takes place and is confirmed, which is also the disk's answer on a mark. The source's bytes come from a tape, in order, and files change only by this process's
own writes.

*Left out.* A real host can do more: a write by another process, a write that lands late, copies of a disk or of a
running process, a read that fails or is damaged, a source that panics, a poisoned mutex and a call cut short. The
model has none of these, so the runs that end or lose a stored share in these ways are not among its runs, and the
claims say nothing of them.

*Line.* A line is what one run holds of the world. A run is replayed: at each step it runs again from its start, and
its calls take the answers of its earlier steps in order. Once these are used up, a call on the host is made on the
host and its answer is noted, and a trade notes its message and stops the line. A stopped line answers no call, and
the translated trade then gives the error that ends the run's code.

*Chain.* A chain is a run or signing session that waits. Its step is the trusted reading of the executor of
link/line.rs: an async run that waits at a trade and goes on with the answer behaves as its code run from the start on
the same answers, since the code is a function of its inputs and of these answers. Rust also tests after each step
that no guard has tripped and no draw has spent its stream. The model does neither. A tripped guard makes it fail, and
the claims on a run's code are made only where no stream that a draw reads can run out (Proof.LocalBase). -/
open Common MoulinMajority
namespace Refine.MoulinMajorityFull
open Classical Shared.Games

/-- What a process has from its machine: the seed of its host key, a random source and a disk, with their faults. -/
structure Host where
  /-- The seed of the ML-KEM host key. -/
  (seed : Dig)
  /-- The bytes that G mixes into each stream of the source. -/
  (hedge : Bytes)
  /-- The least count that the next read of the source may take, below 2^64. -/
  (calls : ℕ)
  /-- The 64 bytes of each read of the source, in order. -/
  (tape : ℕ → Fin 64 → Fin 256)
  /-- The number of reads of the source that still succeed. -/
  (lasts : ℕ)
  /-- False once the source has failed. -/
  (sound : Bool)
  /-- The bytes of the stored shares, each under the hash of its committee. -/
  (files : Dig → Option Bytes)
  /-- What works, where true means no fault: the disk can tell that a file is missing (0), a write takes place (1), and a
  write is confirmed (2). The last is also the disk's answer on a mark, which files does not hold. -/
  (fault : Fin 3 → Bool)
namespace Host
variable (X : Tables) (h : Host)
/-- The host with its count moved up to the purpose p, as Stream::fresh moves it before a read. Main.Calls shows that the
translated counts of hash.rs moves it in the same way. -/
def aim (p : ℕ) : Host := { h with calls := upTo p h.calls % 2 ^ 64 }
/-- The next read succeeds: the source has not failed, does not fail now, and gives 64 bytes that are not all 0. The test
on zeros is that of fill in signer/values.rs, in which Signer wraps the source. The code below Signer makes no such
test, so the model reads a process as Signer starts it. -/
def Gives : Prop := h.sound = true ∧ 0 < h.lasts ∧ ∃ i, h.tape 0 i ≠ 0
instance : Decidable h.Gives := by unfold Gives; infer_instance
/-- A read of the source: the input of G at "source", made of the new bytes, the hedge and the count, or none if the read
fails, which marks the source as failed. The count goes up in both cases. A run keeps the input and not the stream, so
that a replay also forms the bytes past the end of the game's stream. -/
def fresh : Option Bytes × Host :=
  let h' := { h with calls := (h.calls + 1) % 2 ^ 64, tape := fun n => h.tape (n + 1) }
  if h.Gives then (some (encode [List.ofFn (h.tape 0), h.hedge, le 8 h.calls]), { h' with lasts := h.lasts - 1 })
  else (none, { h' with sound := false })
/-- The host with its source marked as failed. -/
def fail : Host := { h with sound := false }
/-- No file lies under the hash a, and the disk can tell. -/
def lacks (a : Dig) : Bool := (h.files a).isNone && h.fault 0
/-- Writes x under the hash a if no file lies there and the write takes place, and says whether the write is confirmed. So
a write can last and still give false, and no write replaces a file. -/
def create (a : Dig) (x : Bytes) : Bool × Host :=
  if (h.files a).isNone ∧ h.fault 1 = true then (h.fault 2, { h with files := Function.update h.files a (some x) }) else (false, h)
/-- The public host key as bytes. -/
def ek : Bytes := (X.K.gen h.seed).1
/-- The secret that the ciphertext ct carries under the host key. -/
def dec (ct : Bytes) : Coins := X.K.dec (X.K.gen h.seed).2 ct
end Host

/-- The stream of G at "source" on the encoded input y. -/
noncomputable def Tables.source (X : Tables) (y : Bytes) : MoulinMajority.Stream := X.call (.g (label "source") y)

/-- A reply as a run takes it: the broadcast part, the private part and the number of the round that it closes. none is
the coordinator's End, which aborts the run. -/
abbrev Got := Option (Bytes × Bytes × ℕ)
/-- An answer that a run has had: a reply, the input of G for a stream of the source (none if the read failed), the
answers of lacks and create, whether the source was sound after the test of a key of draws, or a decapsulated secret. -/
inductive Answer | got (r : Got) | fresh (y : Option Bytes) | lacks (b : Bool) | create (b : Bool) | sound (b : Bool) | dec (k : Coins)
/-- What one run holds of the world during a step. -/
structure Line where
  /-- The answers of earlier steps that wait to be replayed. -/
  (past : List Answer)
  /-- The host, or none in the coordinator's replay of a party. -/
  (host : Option Host)
  /-- The answers that the host gave in this step. -/
  (made : List Answer := [])
  /-- The message of the trade at which the line stopped, if it stopped at one. -/
  (out : Option (Option Bytes) := none)
  /-- The last message (a disclosure or a complaint) that the run left for its caller. -/
  (left : Option (Option Bytes) := none)
  /-- Set once the line answers no more calls. -/
  (stopped : Bool := false)
namespace Line
variable (X : Tables) (l : Line)
/-- Sends a message, or none in a round in which the run has no field, and takes the next answer if it is a reply. With
no answer left it notes the message and stops the line, and at an answer of another kind it stops the line. Taking a
reply or noting a message clears what the run left for its caller, since the code's port has one slot for both. -/
def trade (m : Option Bytes) : Option Got × Line :=
  if l.stopped then (none, l) else match l.past with
  | .got r :: rest => (some r, { l with past := rest, left := none })
  | [] => (none, { l with out := some m, stopped := true, left := none })
  | _ :: _ => (none, { l with stopped := true })
/-- Leaves a last message for the caller, a disclosure or a complaint, unless the line has stopped. -/
def leave (m : Option Bytes) : Line := if l.stopped then l else { l with left := some m }
/-- A call on the host, where is tells the answers of this call's kind. It takes the next answer if it is of that kind,
and with no answer left it makes the call on the host and notes the answer. It stops the line at an answer of another
kind, or if it needs a host and has none. -/
def onHost (is : Answer → Bool) (make : Host → Answer × Host) : Option Answer × Line :=
  if l.stopped then (none, l) else match l.past with
  | a :: rest => if is a then (some a, { l with past := rest }) else (none, { l with stopped := true })
  | [] => match l.host with
    | some h => let y := make h; (some y.1, { l with host := some y.2, made := l.made ++ [y.1] })
    | none => (none, { l with stopped := true })
/-- A read of the source for the purpose p: 0 for coins of ML-KEM, 1 for the nonce of key generation and resharing, 2 for
a batch, and 3 for the wide masks. -/
def fresh (p : ℕ) : Option Answer × Line :=
  l.onHost (fun | .fresh _ => true | _ => false) fun h => (.fresh (h.aim p).fresh.1, (h.aim p).fresh.2)
/-- Asks whether the disk is known to hold no file under the hash a. -/
def lacks (a : Dig) : Option Answer × Line := l.onHost (fun | .lacks _ => true | _ => false) fun h => (.lacks (h.lacks a), h)
/-- Writes x under the hash a. -/
def create (a : Dig) (x : Bytes) : Option Answer × Line :=
  l.onHost (fun | .create _ => true | _ => false) fun h => (.create (h.create a x).1, (h.create a x).2)
/-- The test of a key of draws. If a half of the key is zero (empty), the source is marked as failed. The answer says
whether the source is sound, and another run of the process may have failed it too. -/
def filled (empty : Bool) : Option Answer × Line :=
  l.onHost (fun | .sound _ => true | _ => false) fun h => let h' := if empty then h.fail else h; (.sound h'.sound, h')
/-- Decapsulates ct under the host key. -/
def dec (ct : Bytes) : Option Answer × Line := l.onHost (fun | .dec _ => true | _ => false) fun h => (.dec (h.dec X ct), h)
end Line

/-- A run or signing session that waits between steps. -/
structure Chain (D : Type) where
  /-- What the run's code reads beside its line. -/
  (duty : D)
  /-- The answers that the run's line has had, in order. -/
  (tape : List Answer := [])
  /-- The last message (a disclosure or a complaint) that the run left at its last step. -/
  (left : Option (Option Bytes) := none)
/-- Where a chain stands after a step: it waits at a trade with its message, or its code ended with a value or with an
error. -/
inductive Stood (O E : Type) | waiting (m : Option Bytes) | done (o : O) | ended (e : E)
/-- One step on the host h, with the answer to the last trade (none at the first step). It runs the code run from its
start on the chain's answers and the new one, adds the answers that the host gave, and fails if the code fails. The
chain waits if the line stopped at a trade, and else it stands at the result of the code. -/
def Chain.step {D O E : Type} (run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line)) (c : Chain D)
    (h : Host) (got : Option Got) : Aeneas.Std.Result (Stood O E × Chain D × Host) := do
  let past := c.tape ++ (got.map Answer.got).toList
  let (r, l) ← run c.duty ⟨past, some h, [], none, none, false⟩
  let c' : Chain D := { c with tape := past ++ l.made, left := l.left }
  pure (match l.out, r with
    | some m, _ => (.waiting m, c', l.host.getD h)
    | none, .Ok o => (.done o, c', l.host.getD h)
    | none, .Err e => (.ended e, c', l.host.getD h))
end Refine.MoulinMajorityFull
