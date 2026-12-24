import Refine.Serac.Statement.Pool
import Refine.Serac.Statement.Release
import Refine.Serac.Statement.Noise
import Refine.Serac.Statement.Seal
import Refine.SeedEngine.Statement.Name
import Refine.NunatakCores.Statement.Party
import Rust.Serac.Funs.Party
/-! # A holder: batches and signing

Sections 5 to 7 and 10 of specs/serac.md. The calls of a batch are taken as they return, and the files on batches say what they
compute. Signing is a machine that takes entries in order. Its value is none if a stream holds too few strings under its modulus. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need requestOf)
open seed_engine (Abort)
open Common (Bytes)

/-! ## What a party keeps -/
/-- An attempt in flight: the digest of its message, its view, the digest d, the last step that was sent and whether its reply is due,
the points of ξ' - 16 c s₂, the spent kit, the point of D, the own terms of the tags and the reply to Open. -/
structure Flying where
  message : Bytes
  view : Shown
  d : Bytes
  sent : ℕ
  waits : Bool
  rest : List Fq
  kit : Option (Ident × items.Kit)
  point : Fp
  own : F × K
  opened : Bytes
def flying (x : pool.Flight) : Flying := ⟨bytes x.message.val, shown x.view, bytes x.d.val, x.sent.val, x.waits, resQ x.rest.val,
  x.kit.map fun y => (nameId y.1, y.2.1), resP x.point, (elF x.own.1, elK x.own.2), bytes x.opened.val⟩
/-- The last step of an attempt. -/
def lastStep (p : Profile) : ℕ := stages p + if p.kind = .First then 2 else 1
structure FitFlight (p : Profile) (S : ℕ) (x : pool.Flight) : Prop where
  view : FitView p S x.view
  sent : x.sent.val < lastStep p
  rest : x.rest.val.length = 1536 ∧ Red x.rest.val
  kit : (x.kit.isSome ↔ stages p ≤ x.sent.val) ∧
    ∀ y ∈ x.kit, FitKit p y.2.1 ∧ y.2.1.signers.val = S ∧ IsStatistic y.2.2 p.scale.val (chal (shown x.view).c)
  values : x.point.val < wideP ∧ Red x.own.1.val
/-- A holder keeps a nonce only as a signer. It names a pool in the first kind. -/
def FitItem (p : Profile) (j : ℕ) : pool.Item → Prop
  | .Block b => FitBlock p b
  | .Nonce y pool => FitNonce p j y ∧ y.signers.val.testBit j ∧ (pool.isSome ↔ p.kind = .First)
/-- The lengths and ranges of memory at holder j. -/
structure FitMemory (p : Profile) (j : ℕ) (m : Memory pool.Flight) : Prop where
  items : ∀ h ∈ m.items, FitItem p j h.item
  kits : ∀ x ∈ m.kits, FitKit p x.2 ∧ x.2.signers.val.testBit j
  pools : ∀ x ∈ m.pools, p.kind = .First ∧ RedP x.2.2.1.val
  attempts : ∀ a ∈ m.attempts, Signs p j a.signers ∧ FitAttempt p a.data ∧ a.names.length = 1 + stages p ∧ ∀ x ∈ a.flight, FitFlight p a.signers x
/-- What an order may add to memory. -/
def room (p : Profile) (o : order.Order) : ℕ := match o.task with
  | .Attempts _ all => all.val.length * (1 + stages p)
  | .Nonces n _ => n.val
  | .Kits n => n.val + 1
/-- The batch in work has the kind of its order. -/
def Runs : Running → order.Task → Prop
  | .Attempts _, .Attempts .. | .Nonces _, .Nonces .. | .Kits _, .Kits _ => True
  | _, _ => False
structure FitParty (P : Party) : Prop where
  share : FitShare P.share
  keys : Either P.keys ∧ HasAdmitted P.share P.keys
  layer : keyBytes P.layer.val.val = layerKeys P.keys (bytes P.share.group.kid.val)
  limits : IsLimits P.limits P.share.group.profile
  named : NamesKey P.limits P.share.group
  noise : IsNoise P.noise P.share.group.profile
  salt : ∀ s ∈ P.salt, s.kid = P.share.group.kid ∧ (P.keys.«seal».isSome → s.setup = P.keys.«name»)
  pool : FitMemory P.share.group.profile P.share.me.val (memory id P.pool)
  work : ∀ w ∈ P.work, Runs w.1 w.2.task ∧ Ordered P.share.group.profile w.2 ∧ Chosen P.share.group.profile w.2.signers.val ∧
    ∀ n pool, w.2.task = .Nonces n pool → (pool.isSome ↔ P.share.group.profile.kind = .First)
  count : (memory id P.pool).count + (P.work.elim 0 fun w => room P.share.group.profile w.2) ≤ 8192
/-- P' is P with the memory m. -/
def With (P P' : Party) (m : Memory pool.Flight) : Prop := P' = { P with pool := P'.pool } ∧ memory id P'.pool = m ∧ FitParty P'
/-- The batch in work ends, and the locked items are dropped. -/
def Failed (P P' : Party) : Prop := With { P with work := none } P' (memory id P.pool).fail

/-- The size of the values of items, kits, pools and attempts when packed, without what a flight keeps. -/
def heldBytes (p : Profile) (m : Memory pool.Flight) : ℕ :=
  let item : pool.Item → ℕ
    | .Block b => 23 * b.points.val.length + 64 * (b.bits.val.map (·.val.length)).sum
    | .Nonce y _ => 17 * y.share.val.length + 49 * y.u.val.length
  let pairs := if p.kind = .First then T p + 1 else 0
  ((m.items.map (item ·.item)).sum + m.kits.length * (49 + 63 * deg p.cores + 550 * pairs) + m.pools.length * 550 +
    m.attempts.length * (kept p * 1536 + 4 * deg p.cores * 1536 + 23 * 1280 + 512 * pairs) + 7) / 8

/-! ## Batches -/
/-- The tests on what an order names, and the places of the named items. -/
def placesOf (P : Party) (o : order.Order) : Except Abort (List ℕ) :=
  let p := P.share.group.profile
  let m := memory id P.pool
  match o.task with
  | .Attempts τ _ => if T p ≤ τ.val then .error .Order else orElse .Used (m.admits (named o) o.signers.val P.share.me.val)
  | .Nonces _ pool => do
    need (pool.isSome ↔ p.kind = .First) .Malformed
    need (∀ g ∈ pool, ∃ i ∈ m.pool (bytes g.val), ∃ x ∈ m.pools[i]?, x.2.1 = o.signers.val) .Used
    pure []
  | .Kits _ => pure []
/-- The salt, or a refusal, and the keys after it. Sealed keys read the digest that the share keeps, and count their salts. Plain keys refuse the
last salt that the party gave. -/
def salted (P : Party) (fresh : Array U8 64#usize) : Result (core.result.Result seed_engine.name.Salt Abort × seed_engine.keys.Keys) :=
  if P.keys.«seal».isSome then seed_engine.name.Salt.sealed P.keys P.share.group.kid P.share.keys fresh
  else (fun s => (if P.last = some s.bytes then .Err .Used else .Ok s, P.keys)) <$> seed_engine.name.Salt.draw P.keys P.share.group.kid fresh
/-- All tests on a request, in order. They give the salt, the request, its order and the places of the named items. -/
def admitted (P : Party) (b : Bytes) : Except Abort (seed_engine.name.Salt × seed_engine.name.Request × order.Order × List ℕ) := do
  let p := P.share.group.profile
  let s ← orElse .Order P.salt
  need P.work.isNone .Order
  let r ← requestOf b
  need (SeedEngine.Admits r P.keys s) .Order
  let o ← orderOf p (bytes r.body.val)
  need (Chosen p o.signers.val ∧ r.preparers.val = everyone p ∧ r.outsiders.val = 0) .Order
  need (p.sealed → o.signers ∈ P.admitted.val) .Order
  need ((memory id P.pool).count + room p o ≤ 8192) .Order
  pure (s, r, o, ← placesOf P o)
/-- What each kind of batch leaves at a pass. Only a signer gets attempts. -/
structure FitMade (p : Profile) (j : ℕ) (o : order.Order) (made : attempts.Made) : Prop where
  blocks : made.blocks.val.length ≤ (named o).length * stages p ∧ ∀ x ∈ made.blocks.val, FitBlock p x.2
  attempts : made.attempts.val.length ≤ (named o).length ∧ ∀ a ∈ made.attempts.val, FitAttempt p a ∧ o.signers.val.testBit j
  new : (made.blocks.val.map (·.1)).Nodup ∧ ∀ x ∈ made.blocks.val, x.2.stage.val = x.1.val % stages p ∧ x.2.signers = o.signers ∧
    ((named o).getD (x.1.val / stages p) [])[1 + x.1.val % stages p]? = some none
def FitNonces (p : Profile) (j : ℕ) (o : order.Order) (l : List items.Nonce) : Prop :=
  l.length = countOf o.task ∧ ∀ y ∈ l, FitNonce p j y ∧ y.signers = o.signers
def FitKits (p : Profile) (o : order.Order) (l : List items.Kit) (β : items.Blinds) : Prop :=
  l.length = countOf o.task ∧ RedP β.1.val ∧ ∀ κ ∈ l, FitKit p κ ∧ κ.signers = o.signers
/-- At a pass of nonces a signer holds them, and a helper that holds the named pool deposits. -/
def holdNonces (P : Party) (S : ℕ) (named : Option (Array U8 64#usize)) (g : Bytes) (l : List items.Nonce) :
    Option (Bytes × Memory pool.Flight) :=
  let m := memory id P.pool
  if S.testBit P.share.me.val then some ([], { m with items := m.items ++ l.zipIdx.reverse.map fun x => ⟨(g, x.2), .Nonce x.1 named, .free⟩ })
  else match named.bind fun y => (m.pool (bytes y.val)).bind (m.pools[·]?) with
    | some x => (nonceDeposits P.share (keyBytes P.layer.val.val) S x.1 (twin x.2.2) g l).map (·, m)
    | none => some ([], m)
/-- At a pass of kits a signer holds them. In the first kind a helper deposits, and all hold the blinds. -/
def holdKits (P : Party) (S : ℕ) (g : Bytes) (l : List items.Kit) (β : items.Blinds) : Option (Bytes × Memory pool.Flight) :=
  let m := memory id P.pool
  let isFirst := P.share.group.profile.kind = .First
  let m := if isFirst then { m with pools := m.pools ++ [(g, S, β)] } else m
  if S.testBit P.share.me.val then some ([], { m with kits := m.kits ++ l.zipIdx.reverse.map fun x => ((g, x.2), x.1) })
  else if isFirst then (poolDeposits P.share (keyBytes P.layer.val.val) S g (twin β) l).map (·, m) else some ([], m)

/-! ## Signing -/
namespace Signing
/-- Memory, the count of releases, and whether a false Check has failed the batch in work. -/
structure State where
  mem : Memory Flying
  releases : ℕ
  failed : Bool := false
/-- The bytes read after the head of an entry with the bytes to send, or a refusal, and the new state. -/
abbrev Outcome := Except Abort (ℕ × Bytes) × State
variable (P : Party) (A : Approval) (secrets : ℕ → Bytes → ℕ → Secrets) (σ : State)
def layer : List Bytes := keyBytes P.layer.val.val
def close (i : ℕ) : State := { σ with mem := σ.mem.close i }
def fly (i : ℕ) (x : Flying) : State := { σ with mem.attempts := σ.mem.attempts.modify i fun a => { a with flight := some x } }
/-- Start: the attempt leaves ready, is bound to the message, and the top is sent. -/
def start (i : ℕ) (a : Opened Flying) : Outcome :=
  let h := bytes A.message.val
  let d := first a.key.1 a.key.2 h
  if a.flight.isSome then (.error .Order, σ) else
  (.ok (0, sealMessage P.share (layer P) a.signers d 0 (topMessage P.share (layer P) a.signers d a.data)), fly σ i
    ⟨h, opening P.share.group.profile a.signers (nats a.data.difference.val) (bytes A.mu.val), d, 0, true, .replicate 1536 0, none, 0, 0, []⟩)
/-- Reply: a test that fails closes the attempt, and a false Check fails the batch in work and drops all items and attempts. -/
def reply (i : ℕ) (x : Flying) (b : Bytes) : Outcome :=
  let p := P.share.group.profile
  if stages p < x.sent then
    if b.length < 69 ∨ Both.parse (1, 1) (b.take 69) = none then (.error .Malformed, σ) else (.ok (69, []), fly σ i { x with opened := b.take 69, waits := false })
  else
  let tags := p.kind = .First ∧ x.sent = stages p
  let common := replyBytes p x.view.parts x.sent
  let len := common + if tags then 64 else 0
  if b.length < len then (.error .Malformed, σ) else
  match if tags then unpackQ 11 ((b.drop common).take 32) else some [], take p x.view x.sent (b.take common) with
  | none, _ => (.error .Malformed, σ)
  | _, .error e => (.error e, σ)
  | some y, .ok (s, passes) =>
    if tags ∧ ¬ Check P.share s x.own (fOf y, kOf ((b.drop (common + 32)).take 32)) then (.error .Test, { σ with mem := {}, failed := true })
    else (.ok (len, []), if passes then fly σ i { x with view := s, d := next x.d (b.take common), waits := false } else close σ i)
/-- Before the last stage the named kit is tested and spent: it moves from the list of kits to the flight, enters d and gives the point of D. -/
def takeKit (i : ℕ) (a : Opened Flying) (x : Flying) (b : Bytes) : Except Abort (Flying × State) := do
  need (10 ≤ b.length) .Malformed
  let j ← orElse .Used (σ.mem.kit (b.take 8) (number ((b.drop 8).take 2)))
  let κ ← orElse .Used σ.mem.kits[j]?
  match ((σ.mem.bound i 0).bind (σ.mem.items[·]?)).map Kept.item with
  | some (.Nonce y pool) =>
    need (κ.2.signers.val = a.signers ∧ ∀ g ∈ pool, bytes g.val = κ.1.1) .Used
    let point := statistic P.share.group.profile.scale.val (chal x.view.c) (resPs y.u.val) (resPs P.share.gamma.val) + resP κ.2.mask
    pure ({ x with kit := some κ, d := withKit x.d κ.1, point }, { σ with mem.kits := out σ.mem.kits j })
  | _ => .error .Used
/-- Stage x.sent - 1, in step x.sent: its blocks are erased, the points of ξ' - 16 c s₂ on the blocks that the signer opens are sent, and Mask and the tags follow the last one. A seal covers blocks and Mask. -/
def stage (i : ℕ) (a : Opened Flying) (x : Flying) : Option (Except Abort (Bytes × Flying) × State) :=
  let p := P.share.group.profile
  let n := block p.cores
  match σ.mem.spend i x.sent with
  | some (⟨_, .Block y, _⟩, m) => do
    let rest := restOf P.share x.view.c y
    let sums ← stageMessage P.share (layer P) a.signers x.d y.stage.val rest
    let mask ← if x.sent = stages p then maskMessage P.share (layer P) a.signers x.d x.point else pure []
    let tags ← if x.sent = stages p ∧ p.kind = .First then tagsMessage P.share (layer P) a.signers x.d x.view.c a.data else pure ([], x.own)
    pure (.ok (sealMessage P.share (layer P) a.signers x.d x.sent (sums ++ mask) ++ tags.1,
      { x with rest := x.rest.take ((x.sent - 1) * n) ++ rest ++ x.rest.drop (x.sent * n), own := tags.2 }),
      { σ with mem := m })
  | some (_, m) => some (.error .Used, { σ with mem := m })
  | none => some (.error .Used, σ)
/-- The message of Release, Open or Answer, after the item spent was erased. -/
def released (a : Opened Flying) (x : Flying) (κ : Ident × items.Kit) (spent : Option pool.Item) : Option (Except Abort Bytes) :=
  if P.share.group.profile.kind = .Second then
    .ok <$> releaseMessage P.share (layer P) a.signers x.d x.view a.data x.rest x.point κ.2 (secrets a.signers x.d κ.2.slot.val)
  else match spent with
    | some (.Nonce y _) => match (σ.mem.pool κ.1.1).bind (σ.mem.pools[·]?) with
      | some β => .ok <$> openMessage P.share (layer P) κ.2 κ.1 x.d a.names[0]! (chal x.view.c) x.view.d (twin β.2.2) (resPs y.u.val)
      | none => some (.error .Used)
    | _ => match Both.parse (1, 1) x.opened with
      | some e => .ok <$> answerMessage P.share (layer P) κ.2 κ.1 x.d x.opened e (response P.share a.signers x.view.c a.data)
      | none => some (.error .Malformed)
/-- The first step of a release erases the nonce, and counts. -/
def release (i : ℕ) (a : Opened Flying) (x : Flying) : Option (Except Abort Bytes × State) :=
  match x.kit with
  | none => some (.error .Order, σ)
  | some κ =>
    if x.sent = stages P.share.group.profile + 1 then match σ.mem.spend i 0 with
      | none => some (.error .Used, σ)
      | some (h, m) => let σ' := { σ with mem := m, releases := σ.releases + 1 }; (·, σ') <$> released P secrets σ' a x κ (some h.item)
    else (·, σ) <$> released P secrets σ a x κ none
/-- Next. A refusal and the last step close the attempt. -/
def advance (i : ℕ) (a : Opened Flying) (x : Flying) (b : Bytes) : Option Outcome :=
  let p := P.share.group.profile
  let x := { x with sent := x.sent + 1, waits := true }
  if stages p < x.sent then (release P secrets σ i a x).map fun
    | (.ok sent, σ') => (.ok (0, sent), if x.sent = lastStep p then close σ' i else fly σ' i x)
    | (.error e, σ') => (.error e, close σ' i)
  else match if x.sent = stages p then takeKit P σ i a x b else .ok (x, σ) with
    | .error e => some (.error e, close σ i)
    | .ok (x, σ) => (stage P σ i a x).map fun
      | (.ok (sent, x), σ') => (.ok (if x.sent = stages p then 10 else 0, sent), fly σ' i x)
      | (.error e, σ') => (.error e, close σ' i)
/-- The first entry: its kind, eight bytes of a digest and the number of an attempt, then what its kind reads. -/
def entry (b : Bytes) : Option Outcome :=
  let kind := (b.getD 0 0).val
  if b.length < 10 ∨ 3 < kind then some (.error .Malformed, σ) else
  match (σ.mem.attempt ((b.drop 1).take 8) (b.getD 9 0).val).bind fun i => σ.mem.attempts[i]?.map (i, ·) with
  | none => some (if kind = 3 then .ok (0, []) else .error .Order, σ)
  | some (i, a) =>
    if kind = 3 then some (.ok (0, []), close σ i)
    else if a.signers ≠ A.signers.val then some (.error .Order, σ)
    else if kind = 0 then some (start P A σ i a)
    else match a.flight.filter fun x => x.message = bytes A.message.val ∧ (x.waits ↔ kind = 1) with
      | none => some (.error .Order, σ)
      | some x => if kind = 1 then some (reply P σ i x (b.drop 10)) else advance P secrets σ i a x (b.drop 10)
/-- At most n more entries. A refusal sends nothing, and closes all attempts that have left ready. -/
def entries : ℕ → State → Bytes → Bytes → Option (Except Abort Bytes × State)
  | _, σ, [], sent => some (.ok sent, σ)
  | 0, σ, _, _ => some (.error .Malformed, { σ with mem := σ.mem.closeFlights })
  | n + 1, σ, b, sent => (entry P A secrets σ b).bind fun
    | (.ok (len, more), σ') => entries n σ' (b.drop (10 + len)) (sent ++ more)
    | (.error e, σ') => some (.error e, { σ' with mem := σ'.mem.closeFlights })
def signs (b : Bytes) : Option (Except Abort Bytes × State) :=
  let σ : State := ⟨memory flying P.pool, P.used.2.val, false⟩
  if A.key = (P.share.group.kid, P.share.group.tr) then entries P A secrets 256 σ b []
  else some (.error .Order, { σ with mem := σ.mem.closeFlights })
end Signing

/-! ## Claims -/
variable [X : serac.Ext]
/-- The start of the batch of an order, as it returns. -/
def begin (P : Party) (s : seed_engine.name.Salt) (q : seed_engine.name.Request) (o : order.Order) (places : Slice Usize)
    (fresh : Array U8 48#usize) : Result (core.result.Result (Running × alloc.vec.Vec U8) Abort) :=
  let into {α : Type} (g : α → Running) : core.result.Result (α × alloc.vec.Vec U8) Abort → core.result.Result (Running × alloc.vec.Vec U8) Abort
    | .Ok x => .Ok (g x.1, x.2)
    | .Err e => .Err e
  match o.task with
  | .Attempts τ all => into .Attempts <$>
    attempts.Batch.start P.share P.keys P.noise P.limits s q o.signers τ all.deref P.pool.items.deref places fresh
  | .Nonces n _ => into .Nonces <$> nonces.Batch.start P.share P.keys s q P.limits o.signers n
  | .Kits n => into .Kits <$> kits.Batch.start P.share P.keys s q o.signers n
/-- A step of the batch in work, as it returns. -/
def stepOf (P : Party) (b : Slice U8) : Running → Result (core.result.Result (alloc.vec.Vec U8) Abort × Running)
  | .Attempts B => Prod.map id .Attempts <$> attempts.Batch.step B P.share P.keys b
  | .Nonces B => Prod.map id .Nonces <$> nonces.Batch.step B P.share P.keys b
  | .Kits B => Prod.map id .Kits <$> kits.Batch.step B P.share P.keys b
def waitsOf : Running → Result Bool
  | .Attempts B => attempts.Batch.waits_for_verdict B
  | .Nonces B => nonces.Batch.waits_for_verdict B
  | .Kits B => kits.Batch.waits_for_verdict B
/-- The batch passes with the message b and the memory m. -/
def Passed (P : Party) (x : Bytes × Memory pool.Flight) (r : core.result.Result (alloc.vec.Vec U8) Abort) (P' : Party) : Prop :=
  (∃ v, r = .Ok v ∧ Sent v x.1) ∧ With { P with work := none } P' x.2

/-- **Approvals, new parties and counts.** A new party holds nothing and has admitted no set of signers. admit_signers puts the admitted sets
and changes nothing else. -/
def Starts : Prop := Words64 →
  (∀ g S (ctx M : Slice U8), Approval.new g S ctx M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧ ∀ A ∈ r,
    let M' := le 1 0 ++ le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val
    A.key = (g.kid, g.tr) ∧ A.signers = S ∧ bytes A.message.val = digest "serac/message" M' ∧
      bytes A.mu.val = Fips204.real.h (bytes g.tr.val ++ M') 64 ⦄) ∧
  (∀ share keys, FitShare share → Either keys → Party.new share keys ⦃ r => match r with
    | .Ok P => FitParty P ∧ P.share = share ∧ P.keys = keys ∧ P.salt = none ∧ P.work = none ∧ memory id P.pool = {} ∧
        P.used.1.val = 0 ∧ P.used.2.val = 0 ∧ P.batches.val = 0 ∧ P.admitted.val = [] ∧ P.last = none
    | .Err e => e = .Order ∧ ¬ HasAdmitted share keys ⦄) ∧
  (∀ P (sets : Slice U32), Party.admit_signers P sets ⦃ P' => P' = { P with admitted := P'.admitted } ∧ P'.admitted.val = sets.val ⦄) ∧
  ∀ P, FitParty P → let m := memory id P.pool
    Party.group P ⦃ r => r = P.share.group ⦄ ∧ Party.impl.used P ⦃ r => r = P.used ⦄ ∧ Party.impl.batches P ⦃ r => r = P.batches ⦄ ∧
    Party.held_bytes P ⦃ r => r.val = heldBytes P.share.group.profile m ⦄ ∧
    Party.held P ⦃ a b c => a.val = m.items.length ∧ b.val = m.kits.length + m.pools.length ∧ c.val = m.attempts.length ⦄

/-- **Salt and Join.** A refusal of the tests changes nothing. If the keys give no salt, the listed items are dropped all the same.
Under a sealed profile a party joins only batches of signers that the caller has admitted. If the batch does not start, the salt is lost and nothing is locked.
A batch that starts raises the count of batches by one, up to 2^64 - 1. -/
def Joins : Prop := Words64 → ∀ P, FitParty P →
  (∀ fresh (b : Slice U8) x k, salted P fresh = .ok (x, k) → Party.impl.salt P fresh b ⦃ r P' =>
    if P.work.isSome then r = .Err .Order ∧ P' = P
    else if b.val.length % 10 ≠ 0 ∨ 20480 < b.val.length then r = .Err .Malformed ∧ P' = P
    else let m := (dropList (bytes b.val)).foldl Memory.dropNamed (memory id P.pool)
      match x with
      | .Ok s => (∃ v, r = .Ok v ∧ v.val = s.bytes.val) ∧ With { P with keys := k, salt := some s, last := some s.bytes } P' m
      | .Err e => r = .Err e ∧ With { P with keys := k } P' m ⦄) ∧
  ∀ fresh (b : Slice U8), P.used.1.val + 128 < 2 ^ 64 → match admitted P (bytes b.val) with
    | .error e => Party.join P fresh b ⦃ r P' => r = .Err e ∧ P' = P ⦄
    | .ok (s, q, o, places) => ∀ (at' : Slice Usize) x, nats at'.val = places → begin P s q o at' fresh = .ok x →
      Party.join P fresh b ⦃ r P' => match x with
        | .Ok (B, sent) => r = .Ok sent ∧ P'.used.1.val = P.used.1.val + (named o).length ∧ P'.batches.val = min (P.batches.val + 1) (2 ^ 64 - 1) ∧
          With { P with salt := none, work := some (B, o), used := (P'.used.1, P.used.2), batches := P'.batches } P' ((memory id P.pool).lock places)
        | .Err e => r = .Err e ∧ P' = { P with salt := none } ∧ FitParty P' ⦄

/-- **A salt on sealed keys takes their count, which rises by one,** whatever the fresh bytes are. -/
def SaltCounts : Prop := Words64 → ∀ P fresh (b : Slice U8) out P', FitParty P → Party.impl.salt P fresh b = .ok (.Ok out, P') → ∀ s ∈ P.keys.«seal»,
  (∃ s' ∈ P'.keys.«seal», s'.drawn.val = s.drawn.val + 1) ∧
    bytes out.val = Seal.saltAt P.keys s (bytes P.share.group.kid.val) (bytes P.share.keys.val) (bytes fresh.val)

/-- **Rounds, Pass and Fail.** With no batch in work, step and verdict refuse, and verdict changes nothing either. A batch fails (Used) if
memory holds a name with its last digest. -/
def Rounds : Prop := Words64 → ∀ P (b : Slice U8), FitParty P → let p := P.share.group.profile; let j := P.share.me.val
  Party.abandon P ⦃ Failed P ⦄ ∧ Party.discard P ⦃ P' => With { P with work := none } P' {} ⦄ ∧
  (P.work = none → Party.step P b ⦃ r P' => r = .Err .Order ∧ P' = P ⦄ ∧ Party.verdict P b ⦃ r P' => r = .Err .Order ∧ P' = P ⦄ ∧
    Party.waits_for_verdict P ⦃ r => r = false ⦄) ∧
  ∀ B o, P.work = some (B, o) → Party.waits_for_verdict P = waitsOf B ∧
    (∀ x B', stepOf P b B = .ok (x, B') → Party.step P b ⦃ r P' => r = x ∧ match x with
      | .Ok _ => P' = { P with work := some (B', o) } ∧ FitParty P'
      | .Err _ => Failed P P' ⦄) ∧
    let fails (e : Abort) := Party.verdict P b ⦃ r P' => r = .Err e ∧ Failed P P' ⦄
    let ends (g : Array U8 64#usize) (passes : Prop) := if (memory id P.pool).Knows (bytes g.val) then fails .Used else passes
    match B with
    | .Attempts B => ∀ x, attempts.Batch.finish B P.share b = .ok x → match x with
      | .Err e => fails e
      | .Ok made => ends made.digest (FitMade p j o made →
        Party.verdict P b ⦃ r P' => Passed P ([], (memory id P.pool).pass (named o) o.signers.val made) r P' ⦄)
    | .Nonces B => ∀ x, nonces.Batch.finish B P.share b = .ok x → match x with
      | .Err e => fails e
      | .Ok (g, l) => ends g (FitNonces p j o l.val → ∀ n pool y, o.task = .Nonces n pool →
        holdNonces P o.signers.val pool (bytes g.val) l.val = some y → Party.verdict P b ⦃ r P' => Passed P y r P' ⦄)
    | .Kits B => ∀ x, kits.Batch.finish B P.share b = .ok x → match x with
      | .Err e => fails e
      | .Ok (g, l, β) => ends g (FitKits p o l.val β → ∀ y, holdKits P o.signers.val (bytes g.val) l.val β = some y →
        Party.verdict P b ⦃ r P' => Passed P y r P' ⦄)

/-- In the second kind, secrets gives what the engine draws for each release. -/
def DrawsSecrets (P : Party) (secrets : ℕ → Bytes → ℕ → Secrets) : Prop := P.share.group.profile.kind = .Second →
  ∀ S vw (slot : Usize), Signs P.share.group.profile P.share.me.val S → vw.length = 64 → slot.val < slots P.share.group.profile →
    Yields P.share P.keys S vw slot (secrets S vw slot.val)

/-- **Signing**, on all entries and approvals. The reading of an attempt in flight loses nothing. -/
def SignsAll : Prop := Words64 →
  (∀ P, FitParty P → Party.withdraw P ⦃ P' => With P P' (memory id P.pool).closeFlights ⦄ ∧
    ∀ A secrets (b : Slice U8) x σ, DrawsSecrets P secrets → P.used.2.val + 256 < 2 ^ 64 → Signing.signs P A secrets (bytes b.val) = some (x, σ) →
      Party.sign P A b ⦃ r P' => Matches Sent r x ∧ memory flying P'.pool = σ.mem ∧ P'.used.2.val = σ.releases ∧ FitParty P' ∧
        P' = { P with pool := P'.pool, used := (P.used.1, P'.used.2), work := if σ.failed then none else P.work } ⦄) ∧
  ∀ p S x x', FitFlight p S x → FitFlight p S x' → flying x = flying x' → x = x'

end Refine.Serac
