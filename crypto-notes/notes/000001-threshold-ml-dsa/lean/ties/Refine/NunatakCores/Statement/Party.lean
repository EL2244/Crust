import Refine.NunatakCores.Statement.Pool
import Refine.NunatakCores.Statement.Sign
import Rust.NunatakCores.Funs.Party
/-! # A holder: batches, approvals and signing

Sections 4, 5, 8 and 9 of specs/nunatak-cores.md. The draw of a salt and the calls of a batch are taken as they return. Salts and Seal.Salts of
Refine.SeedEngine give the draw on all keys, and Statement.Batch says what the calls
compute. Signing is a machine that takes entries in order. Its value is none if a stream of pads holds too few strings under q. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

/-! ## What a party keeps -/
/-- An attempt in flight: the digest of its message, its view, the digest d, the last step that was sent and whether its reply is due,
the own terms of the tags, and the dither of the nonce. -/
structure Flying where
  message : Bytes
  view : Shown
  d : Bytes
  sent : ℕ
  waits : Bool
  own : F × K
  u : Bytes
def flying (f : pool.Flight) : Flying :=
  ⟨bytes f.message.val, shown f.view, bytes f.d.val, f.sent.val, f.waits, (elF f.own.1, elK f.own.2), bytes f.u.val⟩
def FitFlight (p : Profile) (f : pool.Flight) : Prop :=
  FitView f.view ∧ Red f.own.1.val ∧ f.sent.val ≤ p.stages.val + 1 ∧ (f.sent.val = p.stages.val + 1 → f.u.val.length = 1280)
def FitHeld (p : Profile) (j : ℕ) (x : items.Item) : Prop := FitItem p j x ∧ ∀ y ∈ x.g.val, y.val < 8
/-- An item under this name has this part and these signers. -/
def Memory.Serve {φ : Type} (m : Memory φ) (S : ℕ) (x : Ident × ℕ) : Prop :=
  ∀ h ∈ m.items, h.id = x.1 → h.item.part.val = x.2 ∧ h.item.signers.val = S
/-- The lengths and ranges of memory at holder j. An item serves an attempt in its own part and for its own signers, and each attempt
has as many approvers as the profile asks. -/
structure FitMemory (p : Profile) (j : ℕ) (m : Memory pool.Flight) : Prop where
  apart : m.Apart
  items : ∀ h ∈ m.items, FitHeld p j h.item
  attempts : ∀ a ∈ m.attempts, Signs p j a.signers ∧ Approve p a.signers a.approvers ∧ FitAttempt p a.data ∧
    a.names.length = 1 + p.stages.val ∧ (∀ x ∈ a.names.zipIdx, m.Serve a.signers x) ∧ ∀ f ∈ a.flight, FitFlight p f
structure FitParty (P : Party) : Prop where
  share : FitShare P.share
  keys : Either P.keys ∧ HasAdmitted P.share P.keys
  layer : keyBytes P.layer.val.val = layerKeys P.keys (groupBytes P.share.group)
  limits : IsLimits P.limits P.share.group.profile (tOf P.share.group)
  pool : FitMemory P.share.group.profile P.share.me.val (memory id P.pool)
  work : ∀ w ∈ P.work, w.batch.isSome ∧ Ordered P.share.group.profile w.order ∧
    ∀ x ∈ carriedAt w.order, (memory id P.pool).Serve w.order.signers.val x
/-- What a batch leaves at a pass. Only a signer gets attempts. -/
structure FitMade (p : Profile) (j : ℕ) (o : items.Order) (made : items.Made) : Prop where
  items : ∀ x ∈ made.items.val, FitHeld p j x.2 ∧ x.2.signers = o.signers ∧ x.2.part.val = x.1.val % (1 + p.stages.val)
  apart : (made.items.val.map (·.1)).Nodup ∧ made.items.val.length ≤ 448
  attempts : made.attempts.val.length ≤ (named o).length ∧ ∀ a ∈ made.attempts.val, FitAttempt p a ∧ Signs p j o.signers.val
/-- Neither memory nor the request names a batch with the last digest g. A pass tests this. It says nothing of names that have left memory. -/
def New {φ : Type} (m : Memory φ) (o : items.Order) (g : Bytes) : Prop := ¬ m.Knows g ∧ g ∉ batchesOf o
/-- P' is P with the memory m. -/
def With (P P' : Party) (m : Memory pool.Flight) : Prop := P' = { P with pool := P'.pool } ∧ memory id P'.pool = m ∧ FitParty P'
/-- The batch in work ends, and the locked items are dropped. -/
def Failed (P P' : Party) : Prop := With { P with work := none } P' (memory id P.pool).fail

/-! ## Batches -/
/-- The items that a call for salts lists. -/
def dropList (b : Bytes) : List Ident := (List.range (b.length / 10)).map fun i => ((b.drop (10 * i)).take 8, number ((b.drop (10 * i + 8)).take 2))
def need (p : Prop) (e : Abort) : Except Abort Unit := if p then .ok () else .error e
/-- The one formed request with these bytes, or the refusal. -/
def requestOf (b : Bytes) : Except Abort seed_engine.name.Request :=
  if h : ∃ r, Formed r ∧ requestBytes r = b then .ok h.choose else .error .Malformed
/-- The salt, or a refusal, and the keys after it. Sealed keys read the digest that the share keeps, and count their salts. Plain keys
refuse the last salt. -/
def salted (P : Party) (fresh : Array U8 64#usize) : Result (core.result.Result seed_engine.name.Salt Abort × seed_engine.keys.Keys) :=
  if P.keys.«seal».isSome then seed_engine.name.Salt.sealed P.keys P.share.group.kid P.share.setup fresh
  else (fun s => (if P.last = some s.bytes then .Err .Used else .Ok s, P.keys)) <$> seed_engine.name.Salt.draw P.keys P.share.group.kid fresh
/-- All tests on a request, in order. They give the salt, the request, its order and the places of the carried items. -/
def admitted (P : Party) (b : Bytes) : Except Abort (seed_engine.name.Salt × seed_engine.name.Request × items.Order × List ℕ) := do
  let p := P.share.group.profile
  let s ← orElse .Order P.salt
  need P.work.isNone .Order
  let r ← requestOf b
  need (SeedEngine.Admits r P.keys s) .Order
  let o ← orderOf p (bytes r.body.val)
  need (Admitted p o.signers.val r.preparers.val ∧ r.outsiders.val = 0) .Order
  need (P.keys.«seal».isSome → o.signers ∈ P.admitted.val) .Order
  need (HasRoom p (P.pool.items.val.length + P.pool.attempts.val.length) (named o).length) .Order
  let places ← orElse .Used ((memory id P.pool).admits o r.preparers.val)
  pure (s, r, o, places)

/-! ## Signing -/
namespace Signer
variable (P : Party) (A : Approval) (m : Memory Flying)
/-- The bytes read after the head of an entry with the bytes to send, or a refusal, and the new memory. -/
abbrev Outcome := Except Abort (ℕ × Bytes) × Memory Flying
def layer : List Bytes := keyBytes P.layer.val.val
/-- The MAC of approver a toward signer j, where l is the other party. -/
def mac (g : Bytes) (l a j : ℕ) : Bytes :=
  approval (layer P)[l]! (bytes P.share.group.kid.val) (bytes P.keys.«name».val) g (bytes A.message.val) a j
def fly (i : ℕ) (f : Flying) : Memory Flying := { m with attempts := m.attempts.modify i fun a => { a with flight := some f } }
/-- Approved: each ready attempt of the batch keeps the digest of the message. -/
def approved (a : Opened Flying) (b : Bytes) : Outcome :=
  let len := 32 * (listed a.approvers).length
  if len = 0 ∨ b.length < len then (.error .Malformed, m)
  else if b.take len ≠ (listed a.approvers).flatMap fun v => mac P A a.key.1 v v P.share.me.val then (.error .Test, m)
  else (.ok (len, []), { m with attempts := m.attempts.map fun x =>
    if x.key.1 = a.key.1 ∧ x.flight.isNone then { x with approved := some (bytes A.message.val) } else x })
/-- Start: the attempt leaves ready, is bound to the message, and the top is sent. -/
def start (i : ℕ) (a : Opened Flying) : Outcome :=
  let h := bytes A.message.val
  let d := first a.key.1 a.key.2 h
  if a.flight.isSome ∨ a.approvers ≠ 0 ∧ a.approved ≠ some h then (.error .Order, m)
  else (.ok (0, topMessage P.share (layer P) a.signers d a.data),
    fly m i ⟨h, opening P.share.group.profile (nats a.data.difference.val) (bytes A.mu.val), d, 0, true, 0, []⟩)
/-- Reply: a test that fails closes the attempt, and a false Check drops all items and attempts. -/
def reply (i : ℕ) (f : Flying) (b : Bytes) : Outcome :=
  let p := P.share.group.profile
  let common := replyBytes p f.sent
  let len := if p.stages.val < f.sent then common + 64 else common
  if b.length < len then (.error .Malformed, m) else
  match take p (tOf P.share.group) f.view f.sent (b.take common) with
  | .error e => (.error e, m)
  | .ok (s, passes) =>
    let m' := if passes then fly m i { f with view := s, d := next f.d (b.take common), waits := false } else m.close i
    if f.sent ≤ p.stages.val then (.ok (len, []), m') else
    match unpackQ 11 ((b.drop common).take 32) with
    | none => (.error .Malformed, m)
    | some x => if Check P.share s f.own (fOf x, kOf ((b.drop (common + 32)).take 32)) then (.ok (len, []), m') else (.error .Test, ⟨[], []⟩)
/-- Next: the item of the next step is erased and the step is sent. The release closes the attempt. -/
def advance (i : ℕ) (a : Opened Flying) (f : Flying) : Option Outcome :=
  let stages := P.share.group.profile.stages.val
  let n := f.sent + 1
  if n = stages + 2 then (releaseMessage P.share (layer P) a.signers f.d a.data f.u).map fun x => (.ok (0, x), m.close i) else
  match m.spend i (n % (stages + 1)) with
  | none => some (.error .Used, m.close i)
  | some (h, m') =>
    if n ≤ stages then (blockMessage P.share (layer P) a.signers f.d n f.view.c h.item).map fun x =>
      (.ok (0, x), fly m' i { f with sent := n, waits := true })
    else (nonceMessage P.share (layer P) a.signers f.d f.view.c a.data h.item).map fun x =>
      (.ok (0, x.1), fly m' i { f with sent := n, waits := true, own := x.2, u := bytes h.item.own.val })
/-- The first entry: its kind, eight bytes of a digest and the number of an attempt, then what its kind reads. -/
def entry (b : Bytes) : Option Outcome :=
  let kind := (b.getD 0 0).val
  if b.length < 10 ∨ (if P.share.group.profile.approvers.val = 0 then 3 else 4) < kind then some (.error .Malformed, m) else
  match (m.attempt ((b.drop 1).take 8) (b.getD 9 0).val).bind fun i => m.attempts[i]?.map (i, ·) with
  | none => some (if kind = 3 then .ok (0, []) else .error .Order, m)
  | some (i, a) =>
    if kind = 3 then some (.ok (0, []), m.close i)
    else if kind = 4 then some (approved P A m a (b.drop 10))
    else if kind = 0 then some (start P A m i a)
    else match a.flight.filter fun f => f.message = bytes A.message.val ∧ (f.waits ↔ kind = 1) with
      | none => some (.error .Order, m)
      | some f => if kind = 1 then some (reply P m i f (b.drop 10)) else advance P m i a f
/-- At most n more entries. A refusal sends nothing, and closes all attempts that have left ready. -/
def entries : ℕ → Memory Flying → Bytes → Bytes → Option (Except Abort Bytes × Memory Flying)
  | _, m, [], sent => some (.ok sent, m)
  | 0, m, _, _ => some (.error .Malformed, m.closeFlights)
  | n + 1, m, b, sent => (entry P A m b).bind fun
    | (.ok (len, more), m') => entries n m' (b.drop (10 + len)) (sent ++ more)
    | (.error e, m') => some (.error e, m'.closeFlights)
def Under : Prop := A.kid = P.share.group.kid ∧ A.tr = P.share.group.tr
def signs (b : Bytes) : Option (Except Abort Bytes × Memory Flying) :=
  let m := memory flying P.pool
  if Under P A then entries P A 256 m b [] else some (.error .Order, m.closeFlights)
/-- As an approver, one MAC for each signer. -/
def approves (b : Bytes) : Except Abort Bytes :=
  let p := P.share.group.profile
  let j := P.share.me.val
  let S := number (b.drop 64)
  if b.length ≠ 68 then .error .Malformed
  else if Under P A ∧ (members S).card = T p ∧ S < 2 ^ p.n.val ∧ 0 < p.approvers.val ∧ ¬ S.testBit j then
    .ok ((listed S).flatMap fun v => mac P A (b.take 64) v j v)
  else .error .Order

/-! ### What an entry does -/
/-- The attempt that an entry names. -/
def target (b : Bytes) : Option (Opened Flying) := (m.attempt ((b.drop 1).take 8) (b.getD 9 0).val).bind (m.attempts[·]?)
/-- The attempt has approvers, and the bytes begin with the MACs of all of them. -/
def Macs (a : Opened Flying) (b : Bytes) : Prop :=
  a.approvers ≠ 0 ∧ ((listed a.approvers).flatMap fun v => mac P A a.key.1 v v P.share.me.val) <+: b
/-- The reply b to the last step passes its tests, and Check holds if this step is the nonce. The flight is then f'. -/
def Takes (f : Flying) (b : Bytes) (f' : Flying) : Prop :=
  let p := P.share.group.profile
  let common := replyBytes p f.sent
  ∃ s, take p (tOf P.share.group) f.view f.sent (b.take common) = .ok (s, true) ∧
    f' = { f with view := s, d := next f.d (b.take common), waits := false } ∧ (p.stages.val < f.sent →
      ∃ x, unpackQ 11 ((b.drop common).take 32) = some x ∧ Check P.share s f.own (fOf x, kOf ((b.drop (common + 32)).take 32)))
/-- The bytes more are the message of the next step of a, and o is its flight after it, or none after the release. A block or the nonce
opens an item that was bound to a and is not in m'. -/
def Advances (m' : Memory Flying) (a : Opened Flying) (more : Bytes) (o : Option Flying) : Prop :=
  let (s, h) := (P.share.group.profile.stages.val, bytes A.message.val)
  match a.flight with
  | none => let d := first a.key.1 a.key.2 h
    (a.approvers ≠ 0 → a.approved = some h) ∧ more = topMessage P.share (layer P) a.signers d a.data ∧
      o = some ⟨h, opening P.share.group.profile (nats a.data.difference.val) (bytes A.mu.val), d, 0, true, 0, []⟩
  | some f => let n := f.sent + 1
    f.message = h ∧ f.waits = false ∧
    if n = s + 2 then releaseMessage P.share (layer P) a.signers f.d a.data f.u = some more ∧ o = none
    else ∃ x ∈ m.items, a.names[n % (s + 1)]? = some x.id ∧ x.state = .bound a.key ∧ x.id ∉ m'.names ∧
      if n ≤ s then blockMessage P.share (layer P) a.signers f.d n f.view.c x.item = some more ∧ o = some { f with sent := n, waits := true }
      else ∃ own, nonceMessage P.share (layer P) a.signers f.d f.view.c a.data x.item = some (more, own) ∧
        o = some { f with sent := n, waits := true, own, u := bytes x.item.own.val }
end Signer

/-! ## Claims -/
variable [X : nunatak_cores.Ext]
abbrev Sent (v : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes v.val = b

/-- **Approvals and new parties.** A new party holds nothing, has given no salt and has admitted no set of signers. admit_sets puts the admitted sets and
changes nothing else. -/
def Starts : Prop := Words64 →
  (∀ g (ctx M : Slice U8), Approval.new g ctx M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧ ∀ A ∈ r,
    let M' := le 1 0 ++ le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val
    A.kid = g.kid ∧ A.tr = g.tr ∧ bytes A.message.val = digest "nunatak-cores/message" M' ∧
      bytes A.mu.val = Fips204.real.h (bytes g.tr.val ++ M') 64 ⦄) ∧
  (∀ share keys, FitShare share → Either keys → Party.new share keys ⦃ r => match r with
    | .Ok P => FitParty P ∧ P.share = share ∧ P.keys = keys ∧ P.salt = none ∧ P.work = none ∧ memory id P.pool = ⟨[], []⟩ ∧ P.joined.val = 0 ∧
        P.admitted.val = [] ∧ P.last = none
    | .Err e => e = .Order ∧ ¬ HasAdmitted share keys ⦄) ∧
  ∀ P (sets : Slice U32), Party.admit_sets P sets ⦃ P' => P' = { P with admitted := P'.admitted } ∧ P'.admitted.val = sets.val ⦄

/-- **Salt and Join.** A refusal of the tests changes nothing. If the keys give no salt, the listed items are dropped all the same.
Sealed keys join only batches of signers that the caller has admitted. If the batch does not start, the salt is lost and nothing is locked. -/
def Joins : Prop := Words64 → ∀ P, FitParty P →
  (∀ fresh (b : Slice U8) x k, salted P fresh = .ok (x, k) → Party.impl.salt P fresh b ⦃ r P' =>
    if P.work.isSome then r = .Err .Order ∧ P' = P
    else if b.val.length % 10 ≠ 0 ∨ 40960 < b.val.length then r = .Err .Malformed ∧ P' = P
    else let m := (dropList (bytes b.val)).foldl Memory.dropNamed (memory id P.pool)
      match x with
      | .Ok s => (∃ v, r = .Ok v ∧ v.val = s.bytes.val) ∧ With { P with keys := k, salt := some s, last := some s.bytes } P' m
      | .Err e => r = .Err e ∧ With { P with keys := k } P' m ⦄) ∧
  ∀ fresh (b : Slice U8), P.joined.val + 64 < 2 ^ 64 → match admitted P (bytes b.val) with
    | .error e => Party.join P fresh b ⦃ r P' => r = .Err e ∧ P' = P ⦄
    | .ok (s, q, o, places) => ∀ (at' : Slice Usize) x, nats at'.val = places →
      batch.Batch.start P.share P.keys s q o P.pool.items.deref at' fresh = .ok x → Party.join P fresh b ⦃ r P' => match x with
        | .Ok (B, out) => r = .Ok out ∧ P'.joined.val = P.joined.val + (named o).length ∧
          With { P with salt := none, work := some ⟨some B, o⟩, joined := P'.joined } P' ((memory id P.pool).lock places)
        | .Err e => r = .Err e ∧ P' = { P with salt := none } ∧ FitParty P' ⦄

/-- **A salt on sealed keys takes their count, which rises by one,** whatever the fresh bytes are. -/
def SaltCounts : Prop := Words64 → ∀ P fresh (b : Slice U8) out P', FitParty P → Party.impl.salt P fresh b = .ok (.Ok out, P') → ∀ s ∈ P.keys.«seal»,
  (∃ s' ∈ P'.keys.«seal», s'.drawn.val = s.drawn.val + 1) ∧
    bytes out.val = Seal.saltAt P.keys s (bytes P.share.group.kid.val) (bytes P.share.setup.val) (bytes fresh.val)

/-- **Rounds, Pass and Fail.** With no batch in work, step and verdict refuse and change nothing. A batch whose last digest memory or the request still names
fails with Used. -/
def Rounds : Prop := Words64 → ∀ P (b : Slice U8), FitParty P → Party.abandon P ⦃ Failed P ⦄ ∧
  Party.discard P ⦃ P' => With { P with work := none } P' ⟨[], []⟩ ⦄ ∧
  (P.work = none → Party.step P b ⦃ r P' => r = .Err .Order ∧ P' = P ⦄ ∧ Party.verdict P b ⦃ r P' => r = .Err .Order ∧ P' = P ⦄ ∧
    Party.waits_for_verdict P ⦃ r => r = false ⦄) ∧
  ∀ B o, P.work = some ⟨some B, o⟩ → Party.waits_for_verdict P = batch.Batch.waits_for_verdict B ∧
    (∀ x B', batch.Batch.step B P.share P.keys b = .ok (x, B') → Party.step P b ⦃ r P' => r = x ∧ match x with
      | .Ok _ => P' = { P with work := some ⟨some B', o⟩ } ∧ FitParty P'
      | .Err _ => Failed P P' ⦄) ∧
    ∀ x, batch.Batch.finish B P.share b = .ok x → match x with
      | .Err e => Party.verdict P b ⦃ r P' => r = .Err e ∧ Failed P P' ⦄
      | .Ok made => let m := memory id P.pool
        FitMade P.share.group.profile P.share.me.val o made → m.items.length < 2 ^ 29 → m.attempts.length < 2 ^ 29 →
        Party.verdict P b ⦃ r P' => if New m o (bytes made.digest.val) then r = .Ok () ∧ With { P with work := none } P' (m.pass o made)
          else r = .Err .Used ∧ Failed P P' ⦄

/-- **Signing**, on all entries and approvals. The reading of an attempt in flight loses nothing. -/
def Signing : Prop := Words64 →
  (∀ P A (b : Slice U8), FitParty P → Party.approve P A b ⦃ r => Matches Sent r (Signer.approves P A (bytes b.val)) ⦄ ∧
    (let m := memory id P.pool
     Party.withdraw P ⦃ P' => With P P' (Memory.closeFlights { m with attempts := m.attempts.map fun a => { a with approved := none } }) ⦄) ∧
    ∀ x m, Signer.signs P A (bytes b.val) = some (x, m) → Party.sign P A b ⦃ r P' =>
      Matches Sent r x ∧ P' = { P with pool := P'.pool } ∧ memory flying P'.pool = m ∧ FitParty P' ⦄) ∧
  ∀ p f f', FitFlight p f → FitFlight p f' → flying f = flying f' → f = f'

/-- **What one entry does.** It brings no item and no attempt into memory. Start and Next send the message of the next step of the attempt
that they name, and no other entry sends. An attempt that stays is unchanged, but for three cases: it has taken this step; a reply on
its message has passed the tests and Check; or it is ready, and the MACs of the approvers of its batch have passed. -/
def Once : Prop := ∀ P A (m : Memory Flying) b m', m.Apart → (∀ e, Signer.entry P A m b = some (.error e, m') → m.Shrinks m') ∧
  ∀ len more, Signer.entry P A m b = some (.ok (len, more), m') →
  let (kind, h) := ((b.getD 0 0).val, bytes A.message.val)
  m'.Apart ∧ (∀ x' ∈ m'.items, ∃ x ∈ m.items, x'.id = x.id ∧ x'.item = x.item) ∧
  (if kind = 0 ∨ kind = 2 then ∃ a ∈ Signer.target m b, ∃ o, Signer.Advances P A m m' a more o ∧
      ∀ a' ∈ m'.attempts, if a'.key = a.key then o.isSome ∧ a' = { a with flight := o } else a' ∈ m.attempts
    else more = [] ∧ ∀ a' ∈ m'.attempts, a' ∈ m.attempts ∨ ∃ a ∈ Signer.target m b,
      kind = 1 ∧ (∃ f ∈ a.flight, ∃ f', f.message = h ∧ f.waits ∧ Signer.Takes P f (b.drop 10) f' ∧ a' = { a with flight := some f' }) ∨
      kind = 4 ∧ Signer.Macs P A a (b.drop 10) ∧ ∃ y ∈ m.attempts, y.key.1 = a.key.1 ∧ y.flight = none ∧ a' = { y with approved := some h })

/-- **What a party reports:** its group, its counts, and the packed bytes of the values of its items and attempts, without flights, with D in 23 bits or J in r₂ bits a place. -/
def Reports : Prop := ∀ P, FitParty P → let p := P.share.group.profile
  Party.group P = .ok P.share.group ∧ Party.impl.joined P = .ok P.joined ∧
  Party.held P ⦃ a b => a.val = P.pool.items.val.length ∧ b.val = P.pool.attempts.val.length ⦄ ∧
  let bits := (P.pool.items.val.map fun h => itemBits h.item).sum +
    (P.pool.attempts.val.map fun a => attemptBits (if p.form = .Exact then 23 else p.middle.val + 4) a.data).sum
  bits ≤ Usize.max → Party.held_bytes P ⦃ r => r.val = bits / 8 ⦄

end Refine.NunatakCores
