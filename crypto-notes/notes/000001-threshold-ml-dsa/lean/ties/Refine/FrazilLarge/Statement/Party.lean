import Refine.FrazilLarge.Statement.List
import Rust.FrazilLargeRun.Funs.Party
/-! # A holder: batches, Commit, entries and signing

Sections 4 to 7 of specs/frazil-large.md. The calls of a batch are taken as they return. Signing is a machine on the stock, the open
lists and the loads. It has no value if a stream holds too few good strings. -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)

/-! ## Entries -/
structure Memory where (store : Store) (lists : List Opened) (loads : alloc.vec.Vec Load)
def memory (P : Party) : Memory := ⟨P.stock.val, P.lists.val.map opened, P.signer.loads⟩
/-- The vector with f applied to each item and its place. -/
def remap {α : Type} (v : alloc.vec.Vec α) (f : ℕ → α → α) : alloc.vec.Vec α := .from (v.val.mapIdx f) (by simp)
def putAt {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (x : α) : alloc.vec.Vec α := remap v fun k y => if k = i then x else y
/-- The items at the places that hit names are erased, an attempt with its coin. -/
def erased (hit : ℕ → Prop) (h : Held) : Held :=
  let f {α : Type} (k : ℕ) (y : Option α) : Option α := if hit k then none else y
  { h with attempts := remap h.attempts f, coins := remap h.coins f, kits := remap h.kits f }
/-- The short name of the coin, or of an item of the list, begins with these bytes. -/
def Names (first : Bytes) (o : Opened) : Prop :=
  first <+: nameBytes 8 o.label ∨ ∃ x ∈ o.positions, first <+: nameBytes 8 (attemptName x) ∨ first <+: nameBytes 8 (kitName x)

namespace Memory
variable (p : Profile) (m : Memory)
/-- The first open list on the coin that ten bytes name. -/
def list (b : Bytes) : Option (ℕ × Opened) := (m.lists.findIdx? fun o => nameBytes 8 o.label = b.take 10).bind fun i => m.lists[i]?.map (i, ·)
def close (i : ℕ) : Memory := { m with lists := m.lists.eraseIdx i }
/-- Drops the batches that hold nothing and have lent no attempt. -/
def sweep : Memory := { m with store := m.store.sweep (m.lists.flatMap (·.positions.map fun x => (attemptName x).1)) }
/-- Spend, or Drop if all is set. -/
def spend (b : Bytes) (all : Prop) : Memory :=
  ⟨(m.store.batch (b.take 8)).elim m.store (m.store.modify · (erased fun k => all ∨ k = number ((b.drop 8).take 2))),
    m.lists.filter (¬ Names (b.take (if all then 8 else 10)) ·),
    ((loadAt m.loads.val (b.take 8)).filter fun _ => all ∧ p.absent).elim m.loads fun i => vec (m.loads.val.eraseIdx i)⟩
/-- The attempt of a position goes back to its place. -/
def freed (s : Store) (x : Position) : Store := (s.batch (attemptName x).1).elim s
  (s.modify · fun h => { h with attempts := putAt h.attempts (attemptName x).2 (some x.attempt) })
/-- Show. The list is forgotten, and the key for the lock of body i frees the attempts at later positions. -/
def «show» (k : ℕ) (o : Opened) (i : ℕ) (key : Bytes) : Memory :=
  { m.close k with store := if o.keys[i]? = some key then (o.positions.drop (i + 1)).reverse.foldl freed m.store else m.store }
/-- The first entry, of kind Close (4), Spend (5), Drop (6) or Show (7): its length and the new memory. -/
def entry (b : Bytes) : Option (ℕ × Memory) :=
  let kind := byteAt b 0
  let len := if kind = 7 then 44 else 11
  let x := b.drop 1
  if 7 < kind ∨ b.length < len then none else some (len, sweep <|
    if kind = 5 ∨ kind = 6 then m.spend p x (kind = 6) else
    (m.list x).elim m fun y => if kind = 7 then m.show y.1 y.2 (byteAt x 10) ((x.drop 11).take 32) else m.close y.1)
/-- At most n such entries, up to the first malformed one. It gives the bytes that follow them. -/
def settle : ℕ → Memory → Bytes → Option Bytes × Memory
  | 0, m, b => (if byteAt b 0 < 4 then some b else none, m)
  | n + 1, m, b => if byteAt b 0 < 4 then (some b, m) else (m.entry p b).elim (none, m) fun x => settle n x.2 (b.drop x.1)

/-- The place of the batch and the name of the item that ten bytes name. -/
def find (b : Bytes) : Option (ℕ × view.Name) :=
  (m.store.batch (b.take 8)).bind fun i => m.store[i]?.map fun h => (i, ⟨h.digest, word (number ((b.drop 8).take 2))⟩)
/-- A held coin or kit, and an attempt that has its commitment and whose load is held. -/
def coinAt (x : ℕ × view.Name) : Option K := (m.store[x.1]?.bind (·.coins.val[x.2.index.val]?.join)).map (elK ·.val)
def kitAt (x : ℕ × view.Name) : Option Kit := m.store[x.1]?.bind (·.kits.val[x.2.index.val]?.join)
def attemptAt (x : ℕ × view.Name) : Option Attempt := (m.store[x.1]?.bind (·.attempts.val[x.2.index.val]?.join)).filter fun a =>
  a.w.val ≠ [] ∧ (loadAt m.loads.val (bytes a.load.val)).isSome
/-- An attempt and a kit leave the stock. -/
def lent (s : Store) (x : (ℕ × view.Name) × ℕ × view.Name) : Store :=
  (s.modify x.1.1 fun h => { h with attempts := putAt h.attempts x.1.2.index.val none }).modify x.2.1
    fun h => { h with kits := putAt h.kits x.2.2.index.val none }

variable (s : Signer)
/-- List: the tests in order, and then the answer and the new memory. -/
def start (A : Approval) (b : Bytes) : Except Abort (Bytes × Memory) := do
  let g := s.share.group
  let head := 10 * g.profile.chain.toNat
  let n := (b.length - (head + setLength g.profile)) / 20
  test (1 ≤ n ∧ n ≤ (if g.profile.chain then 16 else 1) ∧ b.length = head + 20 * n + setLength g.profile) .Malformed
  let set := b.drop (head + 20 * n)
  let S ← orElse .Order (signersOf g.profile set)
  test (A.key = (g.kid, g.tr) ∧ bytes A.set.val = set ∧ s.share.me.val ∈ S ∧ m.lists.length < 64) .Order
  orElse .Used do
    let coin ← m.find b
    let κ ← m.coinAt coin
    let items ← (List.range n).mapM fun i => do pure (← m.find (b.drop (head + 20 * i)), ← m.find (b.drop (head + 20 * i + 10)))
    let positions ← items.mapM fun x => do pure (⟨.from [x.1.2, x.2.2] (by simp), ← m.attemptAt x.1, ← m.kitAt x.2⟩ : Position)
    guard (items.flatMap fun x => [x.1, x.2]).Nodup
    let x := starts s S (bytes A.mu.val) (ident coin.2) κ positions
    pure (x.2, { m with store := (items.foldl lent m.store).modify coin.1 fun h => { h with coins := putAt h.coins coin.2.index.val none }
                        lists := m.lists ++ [x.1] })
/-- List (0), Number (1), Release (2) or Next (3). A refusal closes an open list of this name, and so does Release with no chain. -/
def answer (A : Option Approval) (kind : ℕ) (b : Bytes) : Option (Except Abort Bytes × Memory) :=
  let s := { s with loads := m.loads }
  match m.list b with
  | none => some <| if kind ≠ 0 then (.error .Used, m) else match A.elim (.error .Order) (m.start s · b) with
    | .ok x => (.ok x.1, x.2)
    | .error e => (.error e, m)
  | some (i, o) => if kind = 0 then some (.error .Order, m.close i) else
    (if kind = 1 then o.number s (b.drop 10) else if kind = 2 then o.release s (b.drop 10) else o.next s (b.drop 10)).run.map fun
      | .ok y => (.ok y.2, if kind = 2 ∧ ¬ s.share.group.profile.chain then m.close i else { m with lists := m.lists.set i y.1 })
      | .error e => (.error e, m.close i)
/-- A message: entries, and then at most one request. -/
def sign (A : Option Approval) (b : Bytes) : Option (Except Abort Bytes × Memory) :=
  match m.settle s.share.group.profile 1024 b with
  | (none, m) => some (.error .Malformed, m)
  | (some [], m) => some (.ok [], m)
  | (some (kind :: b), m) => if b.length < 10 then some (.error .Malformed, m) else (m.answer s A kind.val b).map fun x => (x.1, x.2.sweep)
end Memory

/-! ## What a party keeps -/
/-- The place of each lent attempt stands in the first batch with its digest. -/
structure FitMemory (p : Profile) (j : ℕ) (m : Memory) : Prop where
  store : m.store.length ≤ 64 ∧ ∀ h ∈ m.store, FitHeld p h
  lists : m.lists.length ≤ 64 ∧ ∀ o ∈ m.lists, FitList p j o
  lent : ∀ o ∈ m.lists, ∀ x ∈ o.positions, ∃ i ∈ m.store.batch (attemptName x).1, ∃ h ∈ m.store[i]?, (attemptName x).2 < h.attempts.val.length
structure FitParty (P : Party) : Prop where
  signer : FitSigner P.signer
  memory : FitMemory P.signer.share.group.profile P.signer.share.me.val (memory P)
  room : ∀ B ∈ P.work, if Loads B.order then P.signer.loads.val.length < 8 else P.stock.val.length < 64
/-- P' is P with the memory m. -/
def With (P P' : Party) (m : Memory) : Prop :=
  P' = { P with signer := { P.signer with loads := m.loads }, stock := P'.stock, lists := P'.lists } ∧ memory P' = m ∧ FitParty P'

/-! ## Batches -/
/-- The tests on a request that leave the salt, in order. -/
def admitted (P : Party) (b : Bytes) : Except Abort (Request × Order × Seat × Salt) := do
  let k := P.signer.share.group.profile
  let n := if k.absent ∧ 136 + setLength k ≤ b.length then (setOf ((b.drop 136).take (setLength k))).length else k.terms.n.val
  let r ← if h : ∃ r : Request, r.salts.val.length = n ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = b then .ok h.choose else .error .Malformed
  let x ← seatOf k (bytes r.body.val)
  test (P.work = none ∧ if Loads x.1 then P.signer.loads.val.length < 8 else P.stock.val.length < 64) .Order
  pure (r, x.1, x.2, ← orElse .Order P.salt)
/-- The wires of the key that the batch reads: those of a held load for attempts, with the slots of the request and all its preparers. -/
def wiresOf (s : Signer) (o : Order) (seat : Seat) : Except Abort (large_engine.base.Planes large_engine.base.Small U32) :=
  if Attempts o then do
    let x ← orElse .Used ((loadAt s.loads.val (bytes seat.load.val)).bind (s.loads.val[·]?))
    test (x.profile.terms.slots = seat.profile.terms.slots ∧ ∀ j ∈ membersOf seat.profile, j ∈ membersOf x.profile) .Order
    pure x.ring
  else .ok s.share.vectors.ring
/-- The digest by which a party knows fresh bytes again. -/
def seenOf (b : Bytes) : Bytes := digest "frazil-large/seen" b
/-- The tests on a request that spend the salt. The bytes of join must differ from the first half of those of the salt. -/
def spending (P : Party) (fresh : Bytes) (o : Order) (seat : Seat) : Except Abort (large_engine.base.Planes large_engine.base.Small U32) :=
  if seenOf fresh = bytes P.seen.val.val then .error .Used else wiresOf P.signer o seat
/-- These bytes begin the last digest of a held batch or load, or the name of an item in an open list. -/
def Knows (m : Memory) (first : Bytes) : Prop := (m.store.batch first).isSome ∨ (loadAt m.loads.val first).isSome ∨ ∃ o ∈ m.lists, Names first o
/-- Commit, which is empty for kits and loads. -/
def committed (s : Signer) (made : Made) (fresh : Bytes) : Option Bytes := match made.items with
  | .Nonces x => commitMessage s.share made.seat.profile (keyList s.layer.val) (bytes made.digest.val) fresh x made.order.count.val
  | _ => some []
/-- The memory after the pass. -/
def Holding (m : Memory) (made : Made) (m' : Memory) : Prop :=
  let p := made.seat.profile
  let sets := setsOf p made.order
  let all := List.range made.order.count.val
  match made.items with
  | .Nonces x => ∃ h : Held, m' = { m with store := m.store ++ [h] } ∧ h.digest = made.digest ∧ h.kits.val = [] ∧
      List.Forall₂ (fun a y => ∃ z ∈ y, IsAttempt p x sets a z ∧ z.load = made.seat.load) all h.attempts.val ∧
      h.coins.val.map (·.map (elK ·.val)) = all.map fun a => some (coinOf p x a)
  | .Kits x => ∃ h : Held, m' = { m with store := m.store ++ [h] } ∧ h.digest = made.digest ∧ h.attempts.val = [] ∧ h.coins.val = [] ∧
      List.Forall₂ (fun i y => ∃ z ∈ y, IsKit p x sets i z) all h.kits.val
  | .Load ring turns => ∃ x : Load, m' = { m with loads := snoc m.loads x } ∧ x.digest = made.digest ∧ x.profile = p ∧ x.ring = ring ∧
      Laid (256 / turnsOf p) turns.data.val x.turns.val.val
/-- Each held attempt with no commitment takes its 2,688 bytes as w*, with d_a. -/
def Took (h : Held) (b : Bytes) (h' : Held) : Prop := h' = { h with attempts := h'.attempts } ∧
  h'.attempts.val.length = h.attempts.val.length ∧ ∀ a : ℕ, ∀ x ∈ h.attempts.val[a]?, let w := (b.drop (2688 * a)).take 2688
    match x.filter (·.w.val = []) with
    | none => h'.attempts.val[a]? = some x
    | some x => ∃ y : Attempt, h'.attempts.val[a]? = some (some y) ∧ y = { x with w := y.w, d := y.d } ∧
        nats y.w.val = split 14 1536 (number w) ∧ bytes y.d.val = attemptDigest (bytes h.digest.val, a) w

/-! ## Claims -/
variable [X : frazil.Ext]
abbrev Sent (v : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes v.val = b

/-- **Approvals, new parties and counts.** -/
def Starts : Prop := Real X →
  (∀ g (S : Slice Usize) (ctx M : Slice U8), Listed g.profile → Approval.new g S ctx M ⦃ r => match r with
    | some A => A.key = (g.kid, g.tr) ∧ bytes A.set.val = setBytes g.profile (nats S.val) ∧ muOf g (bytes ctx.val) (bytes M.val) = some (bytes A.mu.val) ∧
        Rising g.profile.terms.n.val (nats S.val) ∧ S.val.length = g.profile.t.val
    | none => 255 < ctx.val.length ∨ ¬ (Rising g.profile.terms.n.val (nats S.val) ∧ S.val.length = g.profile.t.val) ⦄) ∧
  (∀ sh k, FitShare sh → LargeEngine.Fit k → Party.new sh k ⦃ r => match r with
    | .Ok P => FitParty P ∧ Signer.new sh k = .ok P.signer ∧ P.salt = none ∧ (bytes P.drawn.val = zeros 64 ∧ bytes P.seen.val.val = zeros 64) ∧ P.work = none ∧ P.stock.val = [] ∧ P.lists.val = [] ∧ P.used.val = 0
    | .Err e => e = .Order ∧ ¬ (sh.group.profile.few = false ∧ MadeOn sh k) ⦄) ∧
  ∀ P, FitParty P → Party.group P = .ok P.signer.share.group ∧ Party.impl.used P = .ok P.used ∧ Party.held P ⦃ r =>
    nats r.val = (List.range 2).map (fun i => (P.stock.val.map fun h => (counts h)[i]!).sum) ++ [P.lists.val.length] ⦄

/-- **Salt and Join,** on all bytes. A malformed entry leaves the batch in work. Bytes that are all zero are refused with Order, and a salt equal to the
last one given (zeros at new) with Used. These refusals take the entries, fail the batch in work and leave a held salt. A request that is well formed, on a seat that the key admits and
within the bounds spends the salt. Join then refuses (Used) bytes with the digest of the first half of those of the salt. The claim on join holds while the count of attempts lies under
2^64 - 144. -/
def Joins : Prop := Real X → ∀ P, FitParty P → let s := P.signer
  (∀ (fresh : Digest) (b : Slice U8), let x := (memory P).settle s.share.group.profile 1024 (bytes b.val)
    Party.impl.salt P fresh b ⦃ r P' => if x.1 = some [] then ∃ y, Salt.draw s.keys s.share.group.kid fresh = .ok y ∧
      if bytes fresh.val = zeros 64 ∨ y.bytes = P.drawn then
        r = .Err (if bytes fresh.val = zeros 64 then .Order else .Used) ∧ With { P with work := none } P' x.2
      else ∃ v, r = .Ok v ∧ v.val = y.bytes.val ∧ bytes P'.seen.val.val = seenOf ((bytes fresh.val).take 32) ∧
        With { P with work := none, salt := some y, drawn := y.bytes, seen := P'.seen } P' x.2
      else r = .Err .Malformed ∧ With P P' x.2 ⦄) ∧
  ∀ fresh (b : Slice U8), P.used.val + 144 < 2 ^ 64 → match admitted P (bytes b.val) with
    | .error e => Party.join P fresh b ⦃ r P' => r = .Err e ∧ P' = P ⦄
    | .ok (q, o, seat, salt) => match spending P (bytes fresh.val) o seat with
      | .error e => Party.join P fresh b ⦃ r P' => r = .Err e ∧ P' = { P with salt := none } ∧ FitParty P' ⦄
      | .ok ring => ∀ x, batch.Batch.start (s.share, s.keys, ring) salt q (o, seat) fresh = .ok x → Party.join P fresh b ⦃ r P' =>
        FitParty P' ∧ match x with
        | .Ok (B, out) => r = .Ok out ∧ P' = { P with salt := none, work := some B, used := P'.used } ∧
            P'.used.val = P.used.val + if o.kits then 0 else o.count.val
        | .Err e => r = .Err e ∧ P' = { P with salt := none } ⦄

/-- **Rounds and Commit.** Each refusal of the batch ends it, and so does the pass, so Commit goes out once. A batch is refused at its pass if the
first eight bytes of its last digest are known. abandon also forgets the salt. -/
def Rounds : Prop := Real X → ∀ P (b : Slice U8) (fresh : Array U8 48#usize), FitParty P → let s := P.signer; let P₀ := { P with work := none }
  FitParty P₀ ∧ Party.abandon P = .ok { P₀ with salt := none } ∧ (P.work = none → Party.step P fresh b ⦃ r P' => r = .Err .Order ∧ P' = P ⦄) ∧
  ∀ B ∈ P.work, ∀ x B', batch.Batch.step B b (arr 32#usize (fixed _ fresh.val)) = .ok (x, B') → match x with
    | .Err e => Party.step P fresh b ⦃ r P' => r = .Err e ∧ P' = P₀ ⦄
    | .Ok (some out) => Party.step P fresh b ⦃ r P' => r = .Ok out ∧ P' = { P with work := some B' } ∧ FitParty P' ⦄
    | .Ok none => ∀ y, batch.Batch.made B' = .ok y → match y with
      | .Err e => Party.step P fresh b ⦃ r P' => r = .Err e ∧ P' = P₀ ⦄
      | .Ok made => if Knows (memory P) ((bytes made.digest.val).take 8) then Party.step P fresh b ⦃ r P' => r = .Err .Used ∧ P' = P₀ ⦄ else
        FitMade s.share.group.profile made → ∀ z ∈ committed s made (bytes fresh.val),
        Party.step P fresh b ⦃ r P' => (∃ v, r = .Ok v ∧ Sent v z) ∧ ∃ m, Holding (memory P) made m ∧ With P₀ P' m ⦄

/-- **The commitment is taken once,** on all bytes. -/
def Takes : Prop := Words64 → ∀ P (b : Slice U8), FitParty P → let m := memory P
  Party.take P b ⦃ r P' => match (m.store.batch ((bytes b.val).take 8)).bind fun i => m.store[i]?.map (i, ·) with
    | none => r = .Err (if b.val.length < 8 then .Malformed else .Used) ∧ P' = P
    | some (i, h) => if b.val.length = 8 + 2688 * h.attempts.val.length then
        r = .Ok () ∧ ∃ h', Took h ((bytes b.val).drop 8) h' ∧ With P P' { m with store := m.store.set i h' }
      else r = .Err .Malformed ∧ P' = P ⦄

/-- **Signing,** on all messages and approvals. -/
def Signing : Prop := Real X → ∀ P, FitParty P → let m := memory P
  Party.withdraw P ⦃ P' => With P P' { m with lists := [] }.sweep ⦄ ∧
  Party.discard P ⦃ P' => With { P with work := none, salt := none } P' ⟨[], [], if P.signer.share.group.profile.absent then .new _ else m.loads⟩ ⦄ ∧
  ∀ A (b : Slice U8) x m', m.sign P.signer A (bytes b.val) = some (x, m') → Party.sign P A b ⦃ r P' => Matches Sent r x ∧ With P P' m' ⦄

end Refine.FrazilLarge.Holder
