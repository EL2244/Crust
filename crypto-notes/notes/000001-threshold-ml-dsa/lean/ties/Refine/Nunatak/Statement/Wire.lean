import Refine.Nunatak.Statement.Steps
import Refine.Mldsa.Statement.Samplers
/-!
# A party's signing calls, over the model's steps

A call of src/party.rs takes a list of items, and each item is one step of the model. This file writes the calls out as
programs that keep the public part of each party's state (its marks, its session and the transcripts), test lengths, MACs
and ranges, and ask Protocol.parties for each step. They hold no piece, tag key or key share. So they serve twice: as the
specification of the calls (Statement.Party), and as the reduction from the game on the code to the model's game
(Statement.Game). They hold the keys of the links, and note a MAC that passes on bytes for which no honest signer made one.
-/
noncomputable section
namespace Refine.Nunatak.Wire
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak (Abort)

/-- SHAKE256 in place of H, and the matrix of ExpandA, with zeros where the sampler passes its bound. -/
abbrev world : World := .plain H fun rho => Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho))
/-- A program that asks the model's parties. -/
abbrev Below := Prog (world.Q ⊕ Protocol.Ask etaMac) (Two world.R Protocol.Ask.Reply)

/-! ## What is noted -/

/-- A nonce or an attempt is named by its batch and its number there. -/
abbrev Name := Bytes × ℕ
structure NonceNote where (id : Name) (roles : nunatak.Roles) (spent busy : Bool)
structure AttemptNote where (batch number nonce : ℕ) (used : Bool)
  deriving Inhabited
/-- An attempt of a session, by its place in the party's list, with its transcript. -/
inductive Stage
  | started (t : ℕ) (log : Bytes) | opened (t : ℕ) (log : Bytes) (hi : Vec 6 (Fin (2 ^ 16)))
  | answered (t : ℕ) (log : Bytes) | done
def Stage.attempt : Stage → Option ℕ
  | .started t _ | .opened t _ _ | .answered t _ => some t
  | .done => none
structure Session where (msg : Bytes) (width : ℕ) (roles : nunatak.Roles) (steps : List Stage) (released : Bool)
/-- A batch in work: the nonces that take no start meanwhile, the plan whose old nonces it drops if it ends now, whether
forgetting waits for it, and its roles. -/
structure Work where (names : List Name) (drops : Option nunatak.engine.Plan) (waits : Bool) (roles : nunatak.Roles)
/-- The public part of a party's state. -/
structure Note where
  (batches : List (Bytes × nunatak.Roles)) (nonces : List NonceNote) (attempts : List AttemptNote) (session : Option Session)
  (made : ℕ) (working : Option Work)
/-- The names of the model's batches, nonces and attempts, in its order, and the plans of the batches. -/
structure Names where
  (batches : List Bytes) (nonces : List (Name × Roles)) (attempts : List Name) (plans : List (Roles × nunatak.engine.Plan))
/-- The model's numbers of a batch, a nonce and an attempt. -/
def Names.batch (M : Names) (sid : Bytes) : ℕ := M.batches.idxOf sid
def Names.nonce (M : Names) (id : Name) : ℕ := (M.nonces.map (·.1)).idxOf id
def Names.attempt (M : Names) (id : Name) : ℕ := M.attempts.idxOf id
/-- The notes of all parties, their approvals (the message with its roles, and whether it released), the names, the key of each batch's
link, the MACs that honest signers made, whether another one passed, and the batches that each party has finished. -/
structure Notes where
  (party : Party → Note) (approvals : Party → List ((Bytes × nunatak.Roles) × Bool)) (names : Names) (link : Bytes → Bytes)
  (sealed : List (Bytes × String × Bytes)) (forged : Bool) (kept : List (Bytes × Party))
/-- A call over asks Q, which keeps its notes when it aborts. -/
abbrev RunOn (Q : Type) (R : Q → Type) := ExceptT Abort (StateT Notes (Prog Q R))
abbrev Run := RunOn (world.Q ⊕ Protocol.Ask etaMac) (Two world.R Protocol.Ask.Reply)
/-- What the calls ask of the program below them: the model's steps, and a tag or a test of the link of the batch sid, whose
key the notes give as key. -/
class Base (Q : Type) (R : Q → Type) where
  ask : (x : Protocol.Ask etaMac) → Prog Q R x.Reply
  tag : Mac → (key sid : Bytes) → (purpose : String) → (data : Bytes) → Prog Q R Bytes
  test : Mac → (key sid : Bytes) → (purpose : String) → (data tag : Bytes) → Prog Q R Bool
/-- The calls ask the model, and compute each MAC under the key in the notes. Statement.Link gives them another base. -/
@[default_instance] instance : Base (world.Q ⊕ Protocol.Ask etaMac) (Two world.R Protocol.Ask.Reply) where
  ask x := call (R := Two world.R Protocol.Ask.Reply) (Sum.inr x)
  tag mac key _ purpose data := pure (Link.tag ⟨mac, key⟩ purpose data)
  test mac key _ purpose data y := pure (decide (y = Link.tag ⟨mac, key⟩ purpose data))
def Note.id (n : Note) (t : ℕ) : Name := ((n.batches[n.attempts[t]!.batch]?).elim [] (·.1), n.attempts[t]!.number)
def Note.roles (n : Note) (t : ℕ) : Option nunatak.Roles := (n.batches[n.attempts[t]!.batch]?).map (·.2)
def Note.spent (n : Note) (t : ℕ) : Bool := (n.nonces[n.attempts[t]!.nonce]?).elim true (·.spent)
def Note.busy (n : Note) (t : ℕ) : Bool := (n.nonces[n.attempts[t]!.nonce]?).elim true (·.busy)
/-- The batch in work names the nonce of attempt t. -/
def Note.Named (n : Note) (t : ℕ) : Prop := ∃ l ∈ n.working, ∃ m ∈ n.nonces[n.attempts[t]!.nonce]?, m.id ∈ l.names
/-- With no session, and no batch in work for which forgetting waits, the party forgets spent nonces, used attempts and those on
spent nonces, and batches with no other attempt. -/
def Note.forget (n : Note) : Note := if n.session.isSome ∨ n.working.any (·.waits) then n else
  let live := n.attempts.filter fun a => !a.used && (n.nonces[a.nonce]?).elim false (!·.spent)
  let kept (b : ℕ) : Bool := live.any (·.batch = b)
  { n with
    batches := (n.batches.zipIdx.filter (kept ·.2)).map (·.1)
    nonces := n.nonces.filter (!·.spent)
    attempts := live.map fun a =>
      { a with batch := (List.range a.batch).countP kept, nonce := (n.nonces.take a.nonce).countP (!·.spent) } }

/-! ## Framing -/

structure Item where (kind pos : ℕ) (id : Option Name) (body : Bytes)
/-- n bytes and the rest. -/
def cut (n : ℕ) (x : Bytes) : Option (Bytes × Bytes) := if n ≤ x.length then some (x.take n, x.drop n) else none
/-- One item: its kind (start 0, open 1, close 2 from E₁; answer 3, release 4, reject 5, skip 6 from E₂), the attempt's name
for a start and else its position, and its body after its length. -/
def readItem (fromFirst : Bool) (x : Bytes) : Option (Item × Bytes) := do
  let (k, x) ← cut 1 x
  let kind := number k
  if ¬ (if fromFirst then kind ≤ 2 else 3 ≤ kind ∧ kind ≤ 6) then none else
  let (head, x) ← cut (if kind = 0 then 68 else 4) x
  let (len, x) ← cut 4 x
  let (body, x) ← cut (number len) x
  pure (if kind = 0 then ⟨0, 0, some (head.take 64, number (head.drop 64)), body⟩ else ⟨kind, number head, none, body⟩, x)
def readMany (fromFirst : Bool) : ℕ → Bytes → Option (List Item)
  | 0, x => if x = [] then some [] else none
  | n + 1, x => do let (i, x) ← readItem fromFirst x; pure (i :: (← readMany fromFirst n x))
/-- A message: a byte that says whether it begins a session, which only E₁ does, the count of items, at most
64, and the items. A message of E₁ that begins no session has an item. -/
def readItems (fromFirst : Bool) (x : Bytes) : Option (List Item) := do
  let (new, x) ← cut 1 x
  let (count, x) ← cut 4 x
  if fromFirst.toNat < number new ∨ 64 < number count ∨ (fromFirst ∧ number new = 0 ∧ number count = 0) then none
  else readMany fromFirst (number count) x
def item (kind : Fin 256) (pos : ℕ) (body : Bytes) : Bytes := kind :: (le 4 pos ++ le 4 body.length ++ body)
def frame (new : Fin 256) (items : List Bytes) : Bytes := new :: (le 4 items.length ++ items.flatten)
/-- The formatted message of FIPS 204. -/
def formatted (ctx msg : Bytes) : Bytes := 0 :: .ofNat 256 ctx.length :: (ctx ++ msg)
def Valid (r : nunatak.Roles) : Prop := r.dealer.val < 3 ∧ r.first.val < 3 ∧ r.second.val < 3 ∧
  r.dealer ≠ r.first ∧ r.dealer ≠ r.second ∧ r.first ≠ r.second

/-! ## Marks, the link and the model's steps -/

variable {Q : Type} {R : Q → Type} [Base Q R] (mac : Mac) (c : Corruption) (p : Party)
def ask (x : Protocol.Ask etaMac) : RunOn Q R x.Reply := monadLift (Base.ask x : Prog Q R x.Reply)
def me : RunOn Q R Note := do pure ((← get).party p)
def change (f : Note → Note) : RunOn Q R Unit := modify fun N => { N with party := update N.party p (f (N.party p)) }
def inSession (f : Session → Session) : RunOn Q R Unit := change p fun n => { n with session := n.session.map f }
/-- Marks the nonce of attempt t. -/
def mark (t : ℕ) (f : NonceNote → NonceNote) : RunOn Q R Unit :=
  change p fun n => { n with nonces := n.nonces.modify n.attempts[t]!.nonce f }
def dropNonce (t : ℕ) : RunOn Q R Unit := mark p t ({ · with spent := true, busy := false })
def fail {α : Type} (t : ℕ) (e : Abort) : RunOn Q R α := do dropNonce p t; throw e
def dropStage (s : Stage) : RunOn Q R Unit := s.attempt.elim (pure ()) (dropNonce p)
/-- Marks attempt t used and its nonce busy. -/
def use (t : ℕ) : RunOn Q R Unit := do
  change p fun n => { n with attempts := n.attempts.modify t ({ · with used := true }) }
  mark p t ({ · with busy := true })
/-- The session ends, and drops the nonces of its attempts in flight. -/
def endSession : RunOn Q R Unit := do
  ((← me p).session.elim [] (·.steps)).forM (dropStage p)
  change p ({ · with session := none })
  ask (.abandon p)
/-- The model's number of attempt t. -/
def index (t : ℕ) : RunOn Q R ℕ := do pure ((← get).names.attempt ((← me p).id t))
/-- The MAC of this signer over data. -/
def tagOf (t : ℕ) (purpose : String) (data : Bytes) : RunOn Q R Bytes := do
  let sid := ((← me p).id t).1
  modify fun N => { N with sealed := (sid, purpose, data) :: N.sealed }
  monadLift (Base.tag mac ((← get).link sid) sid purpose data : Prog Q R Bytes)
def send (t : ℕ) (purpose : String) (log body : Bytes) : RunOn Q R Bytes := do pure (body ++ (← tagOf mac p t purpose (log ++ body)))
/-- Tests the length of x and its MAC over the transcript and the bytes before it, and else stops. A MAC that passes, in a
batch of two honest signers, on data for which no signer made one is a forgery. -/
def check (stop : Abort → RunOn Q R Unit) (t : ℕ) (purpose : String) (length : ℕ) (log x : Bytes) : RunOn Q R Unit := do
  let n ← me p; let N ← get
  let sid := (n.id t).1
  let data := log ++ x.take (length - 32)
  if x.length ≠ length then stop .Malformed else
  let passes ← monadLift (Base.test mac (N.link sid) sid purpose data (x.drop (length - 32)) : Prog Q R Bool)
  if passes = false then stop .Mac
  else if (∃ r ∈ n.roles t, c.active = true → r.dealer.val = c.party) ∧ (sid, purpose, data) ∉ N.sealed then
    set { N with forged := true }
/-- The same test for an attempt in flight, which drops its nonce if it fails. -/
def receive (t : ℕ) : String → ℕ → Bytes → Bytes → RunOn Q R Unit := check mac c p (fail p t) t
/-- Takes the step at a position, and leaves it done. -/
def takeStep (pos : ℕ) : RunOn Q R Stage := do
  match ((← me p).session.elim [] (·.steps))[pos]? with
  | none => throw .Order
  | some s => inSession p fun z => { z with steps := z.steps.set pos .done }; pure s
/-- An abort ends the session. -/
def orEnd {α : Type} (x : RunOn Q R α) : RunOn Q R α := tryCatch x fun e => do endSession p; throw e
/-- The call ends by forgetting. -/
def thenForget {α : Type} (x : RunOn Q R α) : RunOn Q R α := do
  let r ← tryCatch x fun e => do change p Note.forget; throw e
  change p Note.forget
  pure r

/-! ## E₁ -/

/-- The first width attempts, in order, that are unused, under the session's roles, on idle, unspent and distinct nonces that
the batch in work does not name. -/
def picks (n : Note) (s : Session) : List ℕ := (List.range n.attempts.length).foldl (fun picked t =>
  if picked.length < s.width ∧ n.attempts[t]!.used = false ∧ n.spent t = false ∧ n.busy t = false ∧ ¬ n.Named t ∧
    n.roles t = some s.roles ∧ ∀ u ∈ picked, n.attempts[u]!.nonce ≠ n.attempts[t]!.nonce then picked ++ [t] else picked) []
def startOne (msg : Bytes) (t : ℕ) : RunOn Q R Bytes := do
  use p t
  change p fun n => { n with made := min (n.made + 1) (2 ^ 64 - 1) }
  let (sid, number) := (← me p).id t
  match ← ask (.step1 (← index p t) msg) with
  | none => fail p t .Malformed
  | some m =>
    let x ← send mac p t "1" (header sid number msg) (body1 m)
    inSession p fun z => { z with steps := z.steps ++ [.started t (header sid number msg ++ x)] }
    pure (0 :: (sid ++ le 4 number ++ le 4 x.length ++ x))
/-- A whole set of parallel attempts, or none. -/
def startSet : RunOn Q R (List Bytes) := do
  let n ← me p
  match n.session with
  | none => pure []
  | some s => if (picks n s).length < s.width then pure [] else (picks n s).mapM (startOne mac p s.msg)
def sign (roles : nunatak.Roles) (ctx msg : Bytes) (width : ℕ) : RunOn Q R Bytes := do
  if ¬ Valid roles ∨ 32 < width then throw .Malformed
  if roles.first.val ≠ p ∨ width = 0 then throw .Order
  endSession p
  if 255 < ctx.length then throw .Malformed
  change p ({ · with session := some ⟨formatted ctx msg, width, roles, [], false⟩ })
  let items ← startSet mac p
  if items = [] then change p ({ · with session := none }); throw .Used
  pure (frame 1 items)
/-- Step 3 on an answer: the item for E₂, and whether the attempt opened. -/
def openItem (pos t : ℕ) (log x : Bytes) : RunOn Q R (Bytes × Bool) := do
  if (← me p).spent t then fail p t .Used
  receive mac c p t "2" 3904 log x
  if EarlyRule.specified.drops (read2 x).2.2 then fail p t .Malformed
  match ← ask (.step3 (← index p t) (read2 x)) with
  | none => fail p t .Tag
  | some none => mark p t ({ · with busy := false }); pure (item 2 pos (← tagOf mac p t "close" (log ++ x)), false)
  | some (some m) =>
    dropNonce p t
    let y ← send mac p t "3" (log ++ x) (body3 m)
    inSession p fun z => { z with steps := z.steps.set pos (.opened t (log ++ x ++ y) (read2 x).2.2) }
    pure (item 1 pos y, true)
/-- Step 5 on a release or a reject. -/
def finishItem (t : ℕ) (log : Bytes) (hi : Vec 6 (Fin (2 ^ 16))) (x : Bytes) : RunOn Q R (Option Bytes) := do
  if x.length = 33 ∧ x.head? = some 0 then
    receive mac c p t "4" 33 log x; let _ ← ask (.step5 (← index p t) none); pure none
  else if x.head? ≠ some 1 then fail p t .Malformed else
  receive mac c p t "4" 7004 log x
  match read4 hi x with
  | none => fail p t .Malformed
  | some m => match ← ask (.step5 (← index p t) (some m)) with
    | none => fail p t .Tag
    | some none => fail p t .Verify
    | some (some σ) => pure (some (sigBytes σ))
/-- One item of E₂'s reply: an item to send, whether an attempt opened, and a signature. -/
def signingItem (i : Item) : RunOn Q R (List Bytes × Bool × Option Bytes) := do
  match i.kind, ← takeStep p i.pos with
  | 3, .started t log => let (y, opened) ← openItem mac c p i.pos t log i.body; pure ([y], opened, none)
  | 4, .opened t log hi => match ← finishItem mac c p t log hi i.body with
    | none => throw .Malformed
    | some σ => pure ([], false, some σ)
  | 5, .opened t log hi => match ← finishItem mac c p t log hi i.body with
    | none => pure ([], false, none)
    | some _ => throw .Malformed
  | 6, .opened t log _ => receive mac c p t "skip" 32 log i.body; let _ ← ask (.step5 (← index p t) none); pure ([], false, none)
  | _, s => dropStage p s; throw .Order
/-- The items take each attempt in flight once, and nothing else. -/
def AnswersAll (steps : List Stage) (items : List Item) : Prop :=
  (items.map (·.pos)).Nodup ∧ ∀ pos, pos ∈ items.map (·.pos) ↔ ∃ s ∈ steps[pos]?, s.attempt ≠ none
/-- E₂'s reply gives a signature (true) or the next message (false). -/
def signing (reply : Bytes) : RunOn Q R (Bool × Bytes) := do
  let some s := (← me p).session | throw .Order
  thenForget p <| orEnd p do
    let some items := readItems false reply | throw .Malformed
    if ¬ AnswersAll s.steps items then throw .Order
    let done ← items.mapM (signingItem mac c p)
    match (done.filterMap (·.2.2)).getLast? with
    | some σ => endSession p; pure (true, σ)
    | none =>
      let out := done.flatMap (·.1) ++ (← if done.any (·.2.1) then pure [] else startSet mac p)
      if out = [] then throw .Used
      pure (false, frame 0 out)

/-! ## E₂ -/

/-- The last attempt of this name in a batch where the party is E₂. -/
def findAttempt (id : Name) : RunOn Q R ℕ := do
  let n ← me p
  match ((List.range n.attempts.length).filter fun t => n.id t = id ∧ ∃ r ∈ n.roles t, r.second.val = p).getLast? with
  | none => throw .Order
  | some t => pure t
/-- The session or approval k has released an attempt. -/
def released (k : ℕ) : RunOn Q R Bool := do
  pure ((← me p).session.elim false (·.released) || (((← get).approvals p)[k]?).elim false (·.2))
def release (k : ℕ) : RunOn Q R Unit := do
  inSession p ({ · with released := true })
  modify fun N => { N with approvals := update N.approvals p ((N.approvals p).modify k fun a => (a.1, true)) }
/-- Step 2 on a start. A start that fails before its MAC holds marks nothing, and a busy nonce takes no start. -/
def answerItem (k : ℕ) (i : Item) : RunOn Q R Bytes := do
  if ← released p k then throw .Order
  let some s := (← me p).session | throw .Order
  let some id := i.id | throw .Malformed
  let t ← findAttempt p id
  let n ← me p
  if n.roles t ≠ some s.roles then throw .Order
  if n.attempts[t]!.used ∨ n.spent t ∨ n.busy t ∨ n.Named t then throw .Used
  let log := header id.1 id.2 s.msg
  check mac c p throw t "1" 832 log i.body
  use p t
  match ← ask (.step2 (← index p t) s.msg (read1 i.body)) with
  | none => fail p t .Tag
  | some m =>
    let y ← send mac p t "2" (log ++ i.body) (body2 m)
    inSession p fun z => { z with steps := z.steps ++ [.answered t (log ++ i.body ++ y)] }
    pure (item 3 s.steps.length y)
/-- One item of E₁'s message: a start, a close, or an open, which is tested unless an attempt was released. -/
def cosignItem (k : ℕ) (i : Item) : RunOn Q R (List Bytes) := do
  if i.kind = 0 then pure [← answerItem mac c p k i] else
  match ← takeStep p i.pos with
  | .answered t log =>
    if i.kind = 2 then
      receive mac c p t "close" 32 log i.body; mark p t ({ · with busy := false }); ask (.close (← index p t)); pure []
    else if i.kind ≠ 1 then fail p t .Malformed else if (← me p).spent t then fail p t .Used else
    dropNonce p t
    receive mac c p t "3" 8155 log i.body
    if ← released p k then
      let _ ← ask (.skip (← index p t) ((read3 i.body).getD 0))
      pure [item 6 i.pos (← tagOf mac p t "skip" (log ++ i.body))]
    else match read3 i.body with
      | none => fail p t .Malformed
      | some m => match ← ask (.step4 (← index p t) m) with
        | none => fail p t .Tag
        | some out =>
          if out.isSome then release p k
          pure [item (if out.isSome then 4 else 5) i.pos (← send mac p t "4" (log ++ i.body) (body4 out))]
  | s => dropStage p s; throw .Order
/-- One message of E₁, under approval k of the message msg in these roles, which names the party's own key and pair keys or not. -/
def cosignFrame (k : ℕ) (own : Bool) (msg : Bytes) (roles : nunatak.Roles) (x : Bytes) : RunOn Q R Bytes := do
  if own = false then endSession p; throw .Order
  let items ← orEnd p ((readItems true x).elim (throw .Malformed) pure)
  if x.head? = some 1 then endSession p
  match (← me p).session with
  | some s => if s.roles ≠ roles ∨ s.msg ≠ msg then endSession p; throw .Order
  | none =>
    let some id := items.head?.bind (·.id) | throw .Order
    let t ← findAttempt p id
    if x.head? = some 0 ∨ (← me p).roles t ≠ some roles then throw .Order
    check mac c p throw t "1" 832 (header id.1 id.2 msg) (items.head?.elim [] (·.body))
    change p ({ · with session := some ⟨msg, 0, roles, [], false⟩ })
  let out ← orEnd p (items.mapM (cosignItem mac c p k))
  if ∃ s ∈ (← me p).session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none then endSession p
  pure (frame 0 out.flatten)
def cosign (k : ℕ) (own : Bool) (msg : Bytes) (roles : nunatak.Roles) (x : Bytes) : RunOn Q R Bytes :=
  thenForget p (cosignFrame mac c p k own msg roles x)

/-! ## Batches -/

def oldName (o : nunatak.engine.OldNonce) : Name := (bytes o.sid.val, o.number.val)
/-- A failed batch drops the old nonces that its plan names. -/
def dropPlan (plan : nunatak.engine.Plan) (n : Note) : Note :=
  let drop (m : NonceNote) : NonceNote :=
    if m.id ∈ plan.old.val.map oldName ∧ m.roles = plan.roles then { m with spent := true, busy := false } else m
  { n with nonces := n.nonces.map drop }
/-- The party gives up its session and its batch in work. -/
def abandon : RunOn Q R Unit := do
  endSession p
  change p fun n => Note.forget { (n.working.bind (·.drops)).elim id dropPlan n with working := none }
/-- The party gives up its session and its batch under these roles, and drops every nonce of these roles. -/
def discard (roles : nunatak.Roles) : RunOn Q R Unit := do
  if ∃ s ∈ (← me p).session, s.roles = roles then endSession p
  change p fun n => if ∃ w ∈ n.working, w.roles = roles then { (n.working.bind (·.drops)).elim id dropPlan n with working := none }
    else n
  change p fun n => Note.forget { n with
    nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m }
/-- The place of an old nonce, if the party holds it under these roles, unspent and idle. -/
def findNonce (n : Note) (roles : nunatak.Roles) (id : Name) : Except Abort ℕ :=
  match (n.nonces.zipIdx.filter (·.1.id = id)).getLast? with
  | none => .error .Order
  | some (m, k) => if m.roles ≠ roles then .error .Order else if m.spent ∨ m.busy then .error .Used else .ok k
/-- A finished batch: its fresh nonces, its attempts and the batch. -/
def keep (sid : Bytes) (plan : nunatak.engine.Plan) (n : Note) : Except Abort Note := do
  let old ← (plan.old.val.map oldName).mapM (findNonce n plan.roles)
  let places := (List.range plan.fresh.val).map (n.nonces.length + ·) ++ old
  pure { n with
    batches := n.batches ++ [(sid, plan.roles)]
    nonces := n.nonces ++ (List.range plan.fresh.val).map fun j => ⟨(sid, j), plan.roles, false, false⟩
    attempts := n.attempts ++ plan.attempts.val.zipIdx.map fun a => ⟨n.batches.length, a.2, places[a.1.val]!, false⟩ }

end Refine.Nunatak.Wire
