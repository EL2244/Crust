import Refine.OutsideTables.Statement.List
import Refine.OutsideTables.Statement.Sums
import Refine.Frazil.Statement.Stock
import Rust.OutsideTables.Funs.Signer
/-! # A signer

Sections 4 and 5 of specs/outside-tables.md. A batch is found by the first eight bytes of its name, and a list by the short name of its
coin. A call that reads a stream has no value if the stream runs dry. Where that file is silent, these are the choices of the code: the kinds
of refusals and their order, a batch that is dropped after each message once nothing of it is left, an entry under 12 bytes, which
closes no list, discard, which keeps the salt and the live batch, abandon, which forgets the salt as it ends the live batch, and withdraw, which closes the
lists of all sets and drops no batch. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.list (Lasting Attempt)
open outside_tables.signer (Signer Approval Held)
open seed_engine (Abort)
open seed_engine.name (Request)
open Common (Bytes)
open Refine.Frazil (Try must drawn alter chunk)

/-! ## Held batches -/
abbrev Store := List Held
def ridOf (h : Held) : Bytes := bytes h.rid.val
/-- The item with this kind and index is free. -/
def Free (h : Held) : ℕ → ℕ → Prop
  | 0, i => (h.attempts.val[i]?.join).isSome
  | 1, i => h.kits.val[i]? = some true
  | _, i => (h.coins.val[i]?.join).isSome
def spent (kind i : ℕ) (h : Held) : Held := match kind with
  | 0 => { h with attempts := alter h.attempts i fun _ => none }
  | 1 => { h with kits := alter h.kits i fun _ => false }
  | _ => { h with coins := alter h.coins i fun _ => none }
/-- A change at the batch of the item x. -/
def Store.at (m : Store) (x : Item) (g : Held → Held) : Store := m.map fun h => if ridOf h = x.rid then g h else h
/-- The place of the first batch with this short name. -/
def Store.find (m : Store) (short : Bytes) : Option ℕ := m.findIdx? fun h => (ridOf h).take 8 = short.take 8
/-- A position frees its attempt if it has no answer, and its kit if it is not masked. -/
def release (x : Place) (m : Store) : Store :=
  let m := if x.step ≠ .Answered then m.at x.attempt fun h => { h with attempts := alter h.attempts x.attempt.index fun _ => some x.took } else m
  if x.step = .Listed then m.at x.kit fun h => { h with kits := alter h.kits x.kit.index fun _ => true } else m

/-! ## The memory -/
structure Memory where
  salt : Option Bytes := none
  /-- The bytes of the newest salt, also after Join. -/
  newest : Bytes := []
  /-- The name and the order of the live batch. -/
  live : Option (Bytes × Order) := none
  stock : Store := []
  lists : List Opened := []
def Opened.items (o : Opened) : List Item := o.places.flatMap fun x => [x.attempt, x.kit]
/-- The list names an item of this kind, or with kind 3 an item of this batch. -/
def Opened.Names (o : Opened) (short : Bytes) (kind : ℕ) : Prop :=
  let Same (x : Item) := if kind = 3 then x.short.take 8 = short.take 8 else x.short = short
  2 ≤ kind ∧ Same o.coin ∨ ∃ x ∈ o.items, (kind = 3 ∨ kind = x.kind) ∧ Same x
/-- The bytes that an entry of this kind tells. -/
def toldBytes (p : Profile) : ℕ → ℕ
  | 1 => 32 * keepers p | 3 => 7 | 4 => 57 | 6 => 1 + 32 * keepers p | _ => 0

namespace Memory
variable (s : Lasting) (m : Memory)
/-- Ends list number l, and from position i on frees the attempts with no answer and the kits that are not masked. -/
def close (l i : ℕ) : Memory :=
  { m with lists := m.lists.eraseIdx l, stock := ((m.lists[l]?.elim [] (·.places)).drop i).foldr release m.stock }
/-- Drops the batches with no free item and with no attempt or kit that an open list names. -/
def sweep : Memory := { m with stock := m.stock.filter fun h =>
  (∃ kind < 3, ∃ i < count h.order kind, Free h kind i) ∨ ∃ o ∈ m.lists, ∃ x ∈ o.items, x.rid = ridOf h }
/-- The batch that a request makes live. -/
def joins (b : Bytes) : Except Abort (Bytes × Order) := do
  let p := s.record.profile; let j := s.me.val
  let salt ← orElse .Order m.salt
  let r : Request ← if h : ∃ r, SeedEngine.Formed r ∧ requestBytes r = b then .ok h.choose else .error .Malformed
  let o ← orderOf p (bytes r.body.val)
  let mine := numbers p o.signers.val
  if r.kid = s.record.kid ∧ r.setup = s.record.group.setup ∧ r.preparers.val = setOf (everyone p) ∧ r.outsiders.val = 0 ∧ j ∈ mine ∧
      piece (bytes r.body.val) (16 + 64 * mine.idxOf j) 64 = salt ∧ m.stock.length < 64 then pure (rid r [], o)
  else .error .Order
/-- The coin and then an attempt and a kit for each position, each with its batch. -/
def named (A : Approval) (b : Bytes) (c : ℕ) : Try (List (Item × Held)) := (List.range (2 * c + 1)).foldlM (init := []) fun l i => do
  let short := piece b (2 + 10 * i) 10
  let h ← must .Used ((m.stock.find short).bind (m.stock[·]?))
  let x : Item := ⟨ridOf h, if i = 0 then 2 else (i + 1) % 2, number (short.drop 8)⟩
  need (Free h x.kind x.index ∧ x ∉ l.map (·.1)) .Used
  need (h.order.signers = A.signers) .Order
  pure (l ++ [(x, h)])
/-- The positions on these pairs of items. -/
def places : List (Item × Held) → List Place
  | a :: k :: rest => (a.2.attempts.val[a.1.index]?.join.toList.map fun t =>
      { attempt := a.1, kit := k.1, turns := (a.2.order.turn.val, k.2.order.turn.val), took := t }) ++ places rest
  | _ => []
/-- An entry gives its length, its answer and the memory after it. -/
abbrev Entered := ℕ × Bytes × Memory
/-- List. All its items leave the stock. -/
def start (A : Option Approval) (b : Bytes) : Try Entered := do
  let c := (b.getD 1 0).val
  need (2 ≤ b.length ∧ 1 ≤ c ∧ c ≤ 16 ∧ 12 + 20 * c ≤ b.length) .Malformed
  let A ← must .Order A
  need (A.record = s.record.«name» ∧ m.lists.length < 64) .Order
  let all ← m.named A b c
  let coin ← must .Used all.head?
  let sealed ← must .Used (coin.2.coins.val[coin.1.index]?.join.map (bytes ·.val))
  let ps := places all.tail; let S := A.signers.val; let μ := bytes A.mu.val
  let o : Opened := ⟨coin.1, coin.2.order.turn.val, sealed, S, μ,
    listDigest (bytes s.record.«name».val) S μ coin.1 sealed (ps.map fun x => (bytes x.took.d.val, x.kit)), none, ps⟩
  let _ ← drawn (keyAt s S)
  pure (12 + 20 * c, ← drawn (o.listed s),
    { m with stock := all.foldl (fun m x => m.at x.1 (spent x.1.kind x.1.index)) m.stock, lists := m.lists ++ [o] })
/-- Spend closes each list that names the item, and then spends it at the first batch with this short name. -/
def spend (short : Bytes) (kind : ℕ) : Memory :=
  { m with lists := m.lists.filter (¬ ·.Names short kind), stock := (m.stock.find short).elim m.stock fun i =>
      if kind = 3 then m.stock.eraseIdx i else m.stock.modify i (spent kind (number (short.drop 8))) }
/-- An entry on the open list o. -/
def onList (o : Opened) (kind i : ℕ) (told : Bytes) : Try (Opened × Bytes) := do
  let x ← must .Malformed o.places[i]?
  match kind with
  | 1 => do need (i = 0) .Malformed; (·, []) <$> o.seeded s told
  | 2 => o.mask s i x
  | 3 => o.opens s i x told
  | 4 => o.answer s i x told
  | 5 => (o, ·) <$> o.respond s i x
  | 6 => (·, []) <$> o.shows s i x told
  | _ => do need (i = 0) .Malformed; pure (o, [])
/-- The entry at the head of b. A refusal on an open list closes it, and each other refusal changes nothing. -/
def entry (A : Option Approval) (b : Bytes) : Option (Except Abort (ℕ × Bytes) × Memory) :=
  let kind := (b.getD 0 0).val; let i := (b.getD 11 0).val; let short := piece b 1 10; let len := 12 + toldBytes s.record.profile kind
  if kind = 0 then (m.start s A b).run.map fun
    | .ok y => (.ok (y.1, y.2.1), y.2.2)
    | .error e => (.error e, m)
  else if b.length < 12 ∨ 8 < kind then some (.error .Malformed, m)
  else if kind = 8 then some (if 3 < i then (.error .Malformed, m) else (.ok (12, []), m.spend short i))
  else match m.lists.zipIdx.find? (·.1.coin.short = short) with
    | none => some (if (kind = 6 ∨ kind = 7) ∧ len ≤ b.length then .ok (len, []) else .error .Order, m)
    | some (o, l) => (do need (len ≤ b.length) .Malformed; onList s o kind i (piece b 12 (len - 12)) : Try _).run.map fun
      | .error e => (.error e, m.close l 16)
      | .ok y => let m' := { m with lists := m.lists.set l y.1 }
        (.ok (len, y.2), if kind = 7 then m'.close l 16 else if kind = 6 ∧ (b.getD 12 0).val = 1 then m'.close l (i + 1) else m')
end Memory
/-- What a message has done so far: the answers, the memory, the approval that is left, and the coin of the list that it has opened. -/
structure Pass where
  out : Bytes
  memory : Memory
  approval : Option Approval
  opened : Option Item
/-- After the entry at the head of b, with the answer y and the memory m. -/
def Pass.after (x : Pass) (b y : Bytes) (m : Memory) : Pass :=
  if b.getD 0 0 = 0 then ⟨x.out ++ y, m, none, m.lists.getLast?.map (·.coin)⟩ else { x with out := x.out ++ y, memory := m }
/-- The entries in order, n at most. They end at the first refusal. -/
def entries (s : Lasting) : ℕ → Pass → Bytes → Option (Option Abort × Pass)
  | _, x, [] => some (none, x)
  | 0, x, _ => some (some .Malformed, x)
  | n + 1, x, b => (x.memory.entry s x.approval b).bind fun
    | (.error e, m) => some (some e, { x with memory := m })
    | (.ok y, m) => entries s n (x.after b y.2 m) (b.drop y.1)
/-- sign. At a refusal nothing is sent, and the list that this message has opened is closed. -/
def Memory.sign (s : Lasting) (m : Memory) (A : Option Approval) (b : Bytes) : Option (Except Abort Bytes × Memory) :=
  (entries s 256 ⟨[], m, A, none⟩ b).map fun
    | (none, x) => (.ok x.out, x.memory.sweep)
    | (some e, x) => let m := x.memory
      (.error e, Memory.sweep (if x.opened ≠ none ∧ m.lists.getLast?.map (·.coin) = x.opened then m.close (m.lists.length - 1) 16 else m))

/-! ## Take -/
section
variable (p : Profile) (o : Order) (b : Bytes)
/-- The bytes of w* for attempt y, and the commitments on item number i: the attempts, and then the coins. -/
def toldW (y : ℕ) : Bytes := piece b (y * (2688 + 64 * keepers p)) 2688
def toldShown (i : ℕ) : Bytes :=
  piece b (if i < count o 0 then i * (2688 + 64 * keepers p) + 2688 else count o 0 * 2688 + i * (64 * keepers p)) (64 * keepers p)
/-- The commitments of helper a, in the order of its hand-off. -/
def shownBy (a : ℕ) : Bytes := (List.range (count o 0 + count o 2)).flatMap fun i =>
  let O := keepersOf p o.turn.val (if i < count o 0 then i else i - count o 0)
  if a ∈ O then chunk 64 (toldShown p o b i) (O.idxOf a) else []
def takeLen : ℕ := count o 0 * 2688 + (count o 0 + count o 2) * (64 * keepers p) + 32
/-- h holds all items of the batch as free. -/
structure Stocks (rid : Bytes) (h : Held) : Prop where
  names : ridOf h = rid ∧ h.order = o
  attempts : h.attempts.val.length = count o 0 ∧ ∀ y < count o 0, ∃ t ∈ h.attempts.val[y]?.join, nats t.w.val = split 14 1536 (number (toldW p b y)) ∧
    bytes t.d.val = attemptDigest ⟨rid, 0, y⟩ (toldW p b y) ∧ bytes t.shown.val = toldShown p o b y
  kits : h.kits.val = List.replicate (count o 1) true
  coins : h.coins.val.map (·.map (bytes ·.val)) = (List.range (count o 2)).map fun i => some (toldShown p o b (count o 0 + i))
end
/-- The test on the message of Take. -/
def takes (s : Lasting) (rid : Bytes) (o : Order) (b : Bytes) : Except Abort Unit := let p := s.record.profile
  if b.length ≠ takeLen p o then .error .Malformed
  else if b.drop (b.length - 32) = xorAll ((everyone p).map fun a => verdictMac (layerAt s)[a]! rid (shownBy p o b a) a s.me.val) then .ok ()
  else .error .Test
/-- Take first refuses a batch with the short name of a held one. -/
def Memory.taking (s : Lasting) (m : Memory) (rid : Bytes) (o : Order) (b : Bytes) : Except Abort Unit :=
  if (m.stock.find rid).isSome then .error .Used else takes s rid o b

/-! ## Readings -/
structure FitHeld (p : Profile) (h : Held) : Prop where
  order : Fits p h.order
  counts : h.attempts.val.length = count h.order 0 ∧ h.kits.val.length = count h.order 1 ∧ h.coins.val.length = count h.order 2
  items : (∀ t, some t ∈ h.attempts.val → FitAttempt p t) ∧ ∀ c, some c ∈ h.coins.val → c.val.length = 64 * keepers p
/-- Held batches have distinct names. The attempts and kits of open lists are distinct, lie in held batches and are not free there. -/
structure FitMemory (p : Profile) (m : Memory) : Prop where
  caps : m.stock.length + m.live.toList.length ≤ 64 ∧ m.lists.length ≤ 64 ∧ ∀ x ∈ m.live, Fits p x.2
  stock : (m.stock.map ridOf).Nodup ∧ ∀ h ∈ m.stock, FitHeld p h
  lists : ∀ o ∈ m.lists, FitList p o ∧ o.coin.kind = 2 ∧ ∀ x ∈ o.places, x.attempt.kind = 0 ∧ x.kit.kind = 1
  items : (m.lists.flatMap (·.items)).Nodup ∧ ∀ o ∈ m.lists, ∀ x ∈ o.items,
    ∃ h ∈ m.stock, ridOf h = x.rid ∧ x.index < count h.order x.kind ∧ ¬ Free h x.kind x.index
structure IsMemory (G : Signer) (m : Memory) : Prop where
  salt : G.salt.map (bytes ·.val) = m.salt ∧ bytes G.drawn.val = m.newest
  live : G.live.map (fun x => (bytes x.1.val, x.2)) = m.live
  stock : G.stock.val = m.stock
  lists : List.Forall₂ (IsList G.s) G.lists.val m.lists
/-- The signer is in shape and holds this memory. -/
def Is (G : Signer) (m : Memory) : Prop := FitLasting G.s ∧ IsMemory G m ∧ FitMemory G.s.record.profile m
/-- After a call on G, the signer G' keeps its lasting part and holds the memory m. -/
def Then (G G' : Signer) (m : Memory) : Prop := G'.s = G.s ∧ Is G' m

/-! ## Claims -/
variable [X : Ext]
/-- **Approvals and a new signer.** On pair keys that fit, new returns on all bytes. -/
def SignerStarts : Prop := ∀ aes, Standard X aes →
  (∀ r S (ctx msg : Slice U8), Approval.new r S ctx msg ⦃ y => (y.isSome ↔ ctx.val.length ≤ 255) ∧
    ∀ A ∈ y, A.record = r.«name» ∧ A.signers = S ∧ bytes A.mu.val = muOf r.group (bytes ctx.val) (bytes msg.val) ⦄) ∧
  ∀ x (b : Slice U8), FitPairs x → Signer.new x b ⦃ y => Matches (fun G r => Is G {} ∧ G.s.record = r ∧ G.s.me = x.me ∧
    layerAt G.s = layerOf x (bytes r.kid.val)) y (admitted x (bytes b.val)) ⦄

/-- **Salts, requests and Take** return on all bytes. A salt that equals the one before is refused. Take ends the live batch in any case. Its items are held if no held batch has its
short name, the message has the length that the order gives and the MACs hold. -/
def SignerTakes : Prop := ∀ aes, Standard X aes → ∀ G m (b : Slice U8), Is G m → let b' := bytes b.val
  (∀ fresh : Digest, let x := digest "frazil-outside/salt" (bytes fresh.val ++ bytes G.s.record.«name».val ++ le 1 G.s.me.val)
    Signer.impl.salt G fresh ⦃ r G' => if x = m.newest then r = .Err .Used ∧ G' = G
      else (∃ out, r = .Ok out ∧ bytes out.val = x) ∧ Then G G' { m with salt := some x, newest := x } ⦄) ∧
  Signer.join G b ⦃ r G' => match m.joins G.s b' with
    | .ok y => r = .Ok () ∧ Then G G' { m with salt := none, live := some y }
    | .error e => r = .Err e ∧ G' = G ⦄ ∧
  Signer.take G b ⦃ r G' => match m.live with
    | none => r = .Err .Order ∧ G' = G
    | some (rid, o) => match m.taking G.s rid o b' with
      | .error e => r = .Err e ∧ Then G G' { m with live := none }
      | .ok _ => r = .Ok () ∧ ∃ h, Stocks G.s.record.profile o b' rid h ∧ Then G G' { m with live := none, stock := m.stock ++ [h] } ⦄

/-- **sign** returns on all bytes and approvals, where no stream runs dry. -/
def Signs : Prop := ∀ aes, Standard X aes → ∀ G m A (b : Slice U8) y, Is G m → m.sign G.s A (bytes b.val) = some y →
  Signer.sign G A b ⦃ r G' => Matches (fun a b => bytes a.val = b) r y.1 ∧ Then G G' y.2 ⦄

/-- **The calls that end batches and lists,** and the counts of what is held. -/
def SignerEnds : Prop := Words64 → ∀ G m, Is G m →
  Signer.record G = .ok G.s.record ∧ Signer.abandon G ⦃ (Then G · { m with salt := none, live := none }) ⦄ ∧
  Signer.withdraw G ⦃ (Then G · { m with lists := [] }) ⦄ ∧ Signer.discard G ⦃ (Then G · { m with lists := [], stock := [] }) ⦄ ∧
  (∀ S : U64, Signer.withdraw_from G S ⦃ (Then G ·
    (Memory.sweep { m with lists := m.lists.filter fun o => numbers G.s.record.profile o.S ≠ numbers G.s.record.profile S.val })) ⦄) ∧
  Signer.held G ⦃ r => nats r.val = ((List.range 3).map fun kind =>
    (m.stock.map fun h => ((List.range (count h.order kind)).filter (Free h kind)).length).sum) ++ [m.lists.length] ⦄

end Refine.OutsideTables
