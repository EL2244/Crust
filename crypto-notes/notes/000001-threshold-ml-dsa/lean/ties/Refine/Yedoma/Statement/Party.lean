import Refine.Yedoma.Statement.Admit
import Refine.Yedoma.Statement.Batch
import Refine.Yedoma.Statement.Give
/-! # A holder

Sections 6, 7 and 10 of specs/yedoma.md from the side of a holder. Each call gives an answer or a refusal, and the next state.
If the engine refuses a program after the tests have passed, Join forgets the salt and locks nothing, and Start leaves its attempts
ready and its gates free. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Keys name.Salt Abort)
open Refine.SeedEngine (Matches Words64 Either degreeOf orElse)
open Common (Bytes)
open Sign (Script)
variable [X : Engine]

/-- A batch in work, and a run in work, which may wait for the sum of the MACs of approval. -/
structure Work where (batch : Option Batch) (order : Order)
structure Flight where (request : Request) («name» : Tag) (script : Script) (run : X.Run) (asks : Bool)
/-- approved holds the name and request of the run whose round of approval the holder has passed, joined counts batches and their
attempts, guards lists the sets of guards that the caller has admitted in its last list, and last is the last salt that the holder gave. -/
structure Holder where
  (share : Share) (keys : keys.Keys) (limits : rule.Limits) (salt : Option name.Salt) (work : Option Work) (pool : Pool)
  (flight : Option Flight) (approved : Option (Tag × Request)) (joined : ℕ × ℕ) (guards : List U32) (last : Option Tag)
/-- The items of an attempt, at its place and that of its K. -/
def Pool.held (P : Pool) (x : ℕ × ℕ) : Option Sign.Held := do
  let a ← P.attempts[x.1]?
  pure ⟨a.low, (← P.parts[x.2]?).item, a.fresh⟩

namespace Holder
/-- An answer or a refusal, and the next state. -/
abbrev Move := Except Abort Bytes × Holder
/-- Order unless the share has admitted these keys. -/
def new (s : Share) (k : keys.Keys) : Except Abort Holder :=
  if s.Fits k then .ok ⟨s, k, rule.Limits.ALL, none, none, .empty, none, none, (0, 0), [], none⟩ else .error .Order
variable (h : Holder)
abbrev G : Group := h.share.group
abbrev p : Profile := h.share.group.profile
abbrev me : ℕ := h.share.me
/-- The run in work closes, and it closes if it has lost an attempt or an item. -/
def close : Holder := { h with flight := none, pool := h.pool.closeRun }
def mend : Holder := if h.pool.broken then h.close else h

/-! ## Batches -/
/-- The salt from fresh bytes, and the keys after the draw. A sealed salt reads the digest that ends the stored share, and a plain one
differs from the last salt. -/
def nextSalt (fresh : Tag) : Except Abort (name.Salt × keys.Keys) :=
  if h.keys.«seal».isSome then sealedSalt h.keys h.G.kid h.share.setup (bytes fresh.val)
  else if h.last = some (drawSalt h.keys h.G.kid fresh).bytes then .error .Used else .ok (drawSalt h.keys h.G.kid fresh, h.keys)
/-- Drops the listed items and draws a salt. Sealed keys refuse at their last count and plain keys on the last salt, after the drop. -/
def draw (fresh : Tag) (dropped : Bytes) : Move :=
  if h.work.isSome then (.error .Order, h) else if ¬ (10 ∣ dropped.length ∧ dropped.length ≤ 40960) then (.error .Malformed, h) else
    let h' := mend { h with pool := h.pool.dropAll dropped }
    match h.nextSalt fresh with
    | .error e => (.error e, h')
    | .ok (s, k) => (.ok (bytes s.bytes.val), { h' with keys := k, salt := some s, last := some s.bytes })
/-- Forgets the salt, locks the carried parts, counts the batch and gives the message of Join. A refusal of the tests changes nothing. -/
def join (b : Bytes) : Option Move :=
  match h.salt, h.work with
  | some s, none => match admit h.p h.keys h.guards s h.pool b with
    | .error e => pure (.error e, h)
    | .ok (q, o, places) => do
      match ← Batch.start h.G h.keys s q o (h.pool.at places) with
      | .error e => pure (.error e, { h with salt := none })
      | .ok (batch, out) => Points.given (h.joined.1 < 2 ^ 32 ∧ h.joined.2 < 2 ^ 40) (.ok out,
          { mend { h with salt := none, pool := h.pool.lock places } with
            joined := (h.joined.1 + 1, h.joined.2 + o.attempts.length), work := some ⟨some batch, o⟩ })
  | _, _ => pure (.error .Order, h)
def abandon : Holder := { h with work := none, pool := h.pool.fail }
/-- A reply of the batch in work. A refusal fails the batch. -/
def step (reply : Slice U8) : Option Move :=
  match h.work with
  | some ⟨some batch, o⟩ => do
    let (out, batch) ← Batch.step h.G h.keys reply batch
    pure (out, if out.isOk then { h with work := some ⟨some batch, o⟩ } else h.abandon)
  | _ => pure (.error .Order, h)
def waits : Option Bool := match h.work with
  | some ⟨some batch, _⟩ => batch.waits
  | _ => pure false
/-- The reply to Verdict. At a pass the holder takes the new items and attempts, unless it knows a name in this batch. Else the batch
fails. -/
def verdict (reply : Slice U8) : Option Move :=
  match h.work with
  | some ⟨some batch, o⟩ => do
    match ← batch.finish reply with
    | .error e => pure (.error e, h.abandon)
    | .ok made => if h.pool.Knows made.digest then pure (.error .Used, h.abandon) else
      Points.given (o.Formed ∧ made.attempts.length ≤ o.attempts.length ∧ made.kept.length < lanes ∧ made.fresh.length < lanes ∧
        made.gates.length < lanes ∧ h.pool.size < 2 ^ 62) (.ok [], { h with work := none, pool := h.pool.pass o made })
  | _ => pure (.error .Order, { h with work := none })
def withdraw : Holder := close { h with approved := none }
def discard : Holder := { h with work := none, pool := .empty, flight := none, approved := none }

/-! ## Runs -/
/-- The place of the present gate, once a check 1 has begun. -/
def present (f : Flight) : Option (Option ℕ) :=
  if 0 < f.script.begun then (f.request.gates[f.script.begun - 1]?).map (Pool.find h.pool.gates) else some none
/-- Marks the present gate if the next message spends it, and gives what this message reads. -/
def give (f : Flight) (places : List (ℕ × ℕ)) : Option (Pool × X.Run) := do
  let g ← h.present f
  let P := if f.script.spendGate then g.elim h.pool h.pool.spendGate else h.pool
  let gate := (g.bind (P.gates[·]?)).elim [] (·.item.m)
  let held ← places.mapM P.held
  Points.given (Sign.Supplied h.share (degreeOf h.keys.terms) f.script held gate) ()
  pure (P, (← Sign.give h.share (degreeOf h.keys.terms) f.script held gate f.run).2)
/-- Marks what the next message spends, gives what it reads, and sends it. Release closes the run and ends its approval. -/
def send (f : Flight) : Option Move :=
  let places := h.pool.places f.request.attempts
  let h := { h with pool := h.pool.spend places f.script.spend }
  if places.length < f.request.attempts.length then pure (.error .Used, h) else do
    let (P, run) ← h.give f places
    let h := { h with pool := P }
    match ← Play.send h.keys run with
    | (.error e, _) => pure (.error e, h)
    | (.ok m, run) => pure (.ok m, if f.script.stage = .release then h.withdraw else { h with flight := some { f with run } })
/-- The run on a request that has passed its tests. -/
def «open» (r : Request) (places : List ℕ) : Option (Except Abort Flight) :=
  match places.mapM h.pool.facts with
  | none => pure (.error .Used)
  | some facts => do
    let g := tagOf (r.runName h.G.kid h.keys.name)
    match ← Script.new h.p h.keys.terms r.online r.approvers (bytes r.mu.val) r.gates.length facts h.limits with
    | .error e => pure (.error e)
    | .ok (s, P) => (·.map (⟨r, g, s, ·, h.p.approval && r.approved.isNone⟩)) <$> Play.open h.keys g (facts.map (·.streams)) P
/-- Start: after all tests the attempts leave ready and the gates are locked. An approver sends its MACs if a round of approval is due. -/
def start (a : Option Approval) (b : Bytes) : Option Move :=
  match readStart h.p h.me h.pool h.approved b with
  | .error e => pure (.error e, h)
  | .ok (r, places, locks) => if ¬ Approves h.G.kid (tagOf h.G.tr) h.me a r then pure (.error .Order, h) else do
    match ← h.open r places with
    | .error e => pure (.error e, h)
    | .ok f =>
      let h := { h with pool := h.pool.claim places locks }
      let macs := if r.approvers.val.testBit h.me then macsFrom h.keys f.name r.online else []
      if f.asks then Points.given (r.online.val < 2 ^ h.p.n) (.ok macs, { h with flight := some f }) else h.send f
/-- Takes the reply to a round, and the longer plan if there is one. Test if the run closes. -/
def advance (f : Flight) (reply : Slice U8) : Option (Except Abort Flight) := do
  match ← Play.take h.keys reply f.run with
  | (.error e, _) => pure (.error e)
  | (.ok _, run) => do
    Points.given f.script.Plain ()
    match ← Script.next (replies run) h.G.t f.script with
    | (.error e, _) => pure (.error e)
    | (.ok (.send none), script) => pure (.ok { f with script, run })
    | (.ok (.send (some P)), script) => (fun x => x.1.map fun _ => { f with script, run := x.2 }) <$> Play.grow h.keys P run
    | (.ok _, _) => pure (.error .Test)
/-- A reply: the sum of the MACs of approval, or the reply to a round. -/
def reply (a : Option Approval) (m : Slice U8) : Option Move :=
  match h.flight with
  | none => pure (.error .Order, h)
  | some f =>
    let h := { h with flight := none }
    if ¬ Approves h.G.kid (tagOf h.G.tr) h.me a f.request then pure (.error .Order, h) else if f.asks then do
      Points.given (f.request.approvers.val < 2 ^ h.p.n) ()
      if m.val.length ≠ 33 then pure (.error .Malformed, h)
      else if (bytes m.val).tail ≠ macsTo h.keys f.name f.request.approvers then pure (.error .Test, h)
      else send { h with approved := some (f.name, f.request) } { f with asks := false }
    else do
      match ← h.advance f (slice m.val.tail) with
      | .error e => pure (.error e, h)
      | .ok f => h.send f
/-- A message of signing. Start and Close close the run in work first, and so does each refusal. -/
def sign (a : Option Approval) (m : Slice U8) : Option Move :=
  (fun x => (x.1, if x.1.isOk then x.2 else x.2.close)) <$> match kindOf (bytes m.val) with
    | .error e => pure (.error e, h)
    | .ok 1 => h.reply a m
    | .ok 2 => pure (.ok [], h.close)
    | .ok _ => h.close.start a (bytes m.val)
/-- The share has its shape and has admitted the keys, which have theirs. -/
def Fixed : Prop := h.share.Formed ∧ Either h.keys ∧ h.share.Fits h.keys
end Holder

/-! ## The calls of the code -/
def IsWork (c : party.Work) (w : Work) : Prop := Option.Rel IsBatch c.batch w.batch ∧ Order.of c.order = w.order
def Flight.of (f : party.Flight) : Flight := ⟨.of f.request, f.name, .of f.script, f.run, f.asks⟩
/-- The state of the code is h. -/
structure IsHolder (c : party.Party) (h : Holder) : Prop where
  fixed : GroupSound c.share.group ∧ Share.of c.share = h.share ∧ c.keys = h.keys ∧ c.limits = h.limits ∧ c.guards.val = h.guards
  batch : (c.salt = h.salt ∧ c.last = h.last) ∧ Option.Rel IsWork c.work h.work ∧ nats c.joined.val = [h.joined.1, h.joined.2]
  run : Pool.of c.pool = h.pool ∧ c.flight.map .of = h.flight ∧ c.approved.map (fun y => (y.1, Request.of y.2)) = h.approved

/-- The calls that change a holder, but sign_and_tell, whose claim lies in Statement.Release. -/
inductive Ask
  | salt (fresh : Tag) (dropped : Slice U8) | join (request : Slice U8) | step (reply : Slice U8) | verdict (reply : Slice U8)
  | abandon | withdraw | discard | sign (approval : Option party.Approval) (message : Slice U8) | admits (sets : Slice U32)
namespace Ask
/-- The call of the code, where a call with no answer gives the empty one. -/
def call (c : party.Party) : Ask → Result (Outcome (alloc.vec.Vec U8) × party.Party)
  | salt fresh dropped => party.Party.impl.salt c fresh dropped
  | join b => party.Party.join c b
  | step b => party.Party.step c b
  | verdict b => do
    let (o, c) ← party.Party.verdict c b
    .ok (match o with | .Ok _ => .Ok (.new _) | .Err e => .Err e, c)
  | abandon => do let c ← party.Party.abandon c; .ok (.Ok (.new _), c)
  | withdraw => do let c ← party.Party.withdraw c; .ok (.Ok (.new _), c)
  | discard => do let c ← party.Party.discard c; .ok (.Ok (.new _), c)
  | sign a m => party.Party.sign c a m
  | admits l => do let c ← party.Party.admit_guards c l; .ok (.Ok (.new _), c)
/-- The step of the specification. -/
def move (h : Holder) : Ask → Option Holder.Move
  | salt fresh dropped => h.draw fresh (bytes dropped.val)
  | join b => h.join (bytes b.val)
  | step b => h.step b
  | verdict b => h.verdict b
  | abandon => pure (.ok [], h.abandon)
  | withdraw => pure (.ok [], h.withdraw)
  | discard => pure (.ok [], h.discard)
  | sign a m => h.sign (a.map .of) m
  | admits l => pure (.ok [], { h with guards := l.val })
end Ask

/-- **The code follows these steps.** new and the calls that only read are part of the claim. -/
def PartyFollows : Prop := Words64 → ∀ [Engine],
  (∀ x s k, IsShare x s → Either k → party.Party.new x k ⦃ r => Matches IsHolder r (Holder.new s k) ⦄) ∧
  ∀ c h, IsHolder c h → h.Fixed →
    (∀ x : Ask, Follows (x.call c) (x.move h) (Matches (bytes ·.val = ·)) fun c' h' => IsHolder c' h' ∧ h'.Fixed) ∧
    Tells (party.Party.waits_for_verdict c) h.waits Eq ∧ party.Party.group c ⦃ g => IsGroup g h.G ⦄ ∧
    party.Party.held c ⦃ r => nats r.val = [h.pool.parts.length, h.pool.gates.length, h.pool.attempts.length] ⦄ ∧
    party.Party.impl.joined c ⦃ r => nats r.val = [h.joined.1, h.joined.2] ⦄ ∧
    (h.pool.Sound h.p → h.pool.size < 2 ^ 41 → party.Party.held_bytes c ⦃ n => n.val = h.pool.bits / 8 ⦄)

end Refine.Yedoma
