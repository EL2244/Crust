import Refine.Serac.Statement.Order
import Refine.NunatakCores.Statement.Pool
import Rust.Serac.Funs.Pool
/-! # Items and attempts in memory

Section 7 of specs/serac.md. Memory holds four lists. What an attempt in flight keeps is read through a map ρ, and all claims but Recalls and Whole, which take the identity,
hold for every ρ: the identity fixes the whole state, and Statement.Party takes the reading of the specification. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident Stand out)
open seed_engine (Abort)
open Common (Bytes)

/-- A block or a nonce, which is free, locked or bound to one attempt. -/
structure Kept where (id : Ident) (item : pool.Item) (state : Stand)
/-- An attempt that is not closed. It is ready while it has no flight. -/
structure Opened (φ : Type) where
  key : Ident
  signers : ℕ
  names : List Ident
  data : attempts.Attempt
  flight : Option φ
structure Memory (φ : Type) where
  items : List Kept := []
  kits : List (Ident × serac.items.Kit) := []
  pools : List (Bytes × ℕ × serac.items.Blinds) := []
  attempts : List (Opened φ) := []

def stand : pool.State → Stand | .Free => .free | .Locked => .locked | .Bound b k => .bound (bytes b.val, k.val)
def keptOf (h : pool.Held) : Kept := ⟨nameId h.«name», h.item, stand h.state⟩
def openedOf {φ : Type} (ρ : pool.Flight → φ) (a : pool.Open) : Opened φ :=
  ⟨(bytes a.batch.val, a.k.val), a.signers.val, a.names.val.map nameId, a.data, a.flight.map ρ⟩
def memory {φ : Type} (ρ : pool.Flight → φ) (p : pool.Pool) : Memory φ := ⟨p.items.val.map keptOf, p.kits.val.map fun x => (nameId x.1, x.2),
  p.pools.val.map fun x => (bytes x.1.val, x.2.1.val, x.2.2), p.attempts.val.map (openedOf ρ)⟩

/-- The signers of an item, and the part of an attempt that it serves. -/
def signersOf : pool.Item → ℕ | .Block b => b.signers.val | .Nonce y _ => y.signers.val
def partOf : pool.Item → ℕ | .Block b => 1 + b.stage.val | .Nonce .. => 0
/-- An item in this state becomes free. -/
def Kept.freed (s : Stand) (h : Kept) : Kept := if h.state = s then { h with state := .free } else h
/-- n steps from place i on. Where hit holds, act erases the entry, and the place is read again. -/
def sweep {μ : Type} (hit : μ → ℕ → Prop) (act : μ → ℕ → μ) : ℕ → ℕ → μ → μ
  | 0, _, m => m
  | n + 1, i, m => if hit m i then sweep hit act n i (act m i) else sweep hit act n (i + 1) m
/-- Erases the entries that meet a test. -/
def without {α : Type} (hit : α → Prop) (l : List α) : List α := sweep (fun l i => ∃ x ∈ l[i]?, hit x) out l.length 0 l
/-- The last place whose entry meets a test. -/
def lastOf {α : Type} (hit : α → Prop) (l : List α) : Option ℕ := ((List.range l.length).filter fun i => ∃ x ∈ l[i]?, hit x).getLast?

namespace Memory
variable {φ : Type} (m : Memory φ)
def count : ℕ := m.items.length + m.kits.length + m.pools.length + m.attempts.length
/-- The last place of an item or pool with this name, and the first place of a kit or attempt with this number whose digest starts with
these bytes. -/
def find (x : Ident) : Option ℕ := lastOf (·.id = x) m.items
def pool (g : Bytes) : Option ℕ := lastOf (·.1 = g) m.pools
def kit (start : Bytes) (i : ℕ) : Option ℕ := m.kits.findIdx? fun x => x.1.2 = i ∧ x.1.1.take 8 = start
def attempt (start : Bytes) (k : ℕ) : Option ℕ := m.attempts.findIdx? fun a => a.key.2 = k ∧ start <+: a.key.1
/-- To close an attempt is to erase it and to free the items that are still bound to it. -/
def close (i : ℕ) : Memory φ :=
  m.attempts[i]?.elim m fun a => { m with items := m.items.map (Kept.freed (.bound a.key)), attempts := out m.attempts i }
def closeHolder : Stand → Memory φ
  | .bound x => (m.attempt x.1 x.2).elim m m.close
  | _ => m
def erase (i : ℕ) : Memory φ := { m with items := out m.items i }
/-- To drop an item closes the attempt to which it is bound. -/
def drop (i : ℕ) : Memory φ := m.items[i]?.elim m fun h => (m.erase i).closeHolder h.state
def put (i : ℕ) (s : Stand) : Memory φ := { m with items := m.items.modify i fun h => { h with state := s } }
/-- Closes all attempts that have left ready. -/
def closeFlights : Memory φ := sweep (fun m i => ∃ a ∈ m.attempts[i]?, a.flight.isSome) close m.attempts.length 0 m
/-- Drops all items and kits whose digest starts with these eight bytes and that have this index. The index 65,535 names a pool with its kits. -/
def dropNamed (x : Ident) : Memory φ :=
  { sweep (fun m i => ∃ h ∈ m.items[i]?, h.id.1.take 8 = x.1 ∧ h.id.2 = x.2) drop m.items.length 0 m with
    kits := without (fun y => y.1.1.take 8 = x.1 ∧ (y.1.2 = x.2 ∨ x.2 = 65535)) m.kits
    pools := without (fun y => y.1.take 8 = x.1 ∧ x.2 = 65535) m.pools }
/-- Fail drops the locked items. -/
def fail : Memory φ := { m with items := without (·.state = .locked) m.items }
/-- The place of the item of a part of attempt i, if it is bound to this attempt. -/
def bound (i part : ℕ) : Option ℕ := do
  let a ← m.attempts[i]?
  (m.find (← a.names[part]?)).filter fun j => ∃ h ∈ m.items[j]?, h.state = .bound a.key
/-- Takes this item out of memory. -/
def spend (i part : ℕ) : Option (Kept × Memory φ) := do
  let j ← m.bound i part
  pure (← m.items[j]?, m.erase j)
/-- The named items that holder j must hold, each with its part: all at a signer, and the blocks at a helper. -/
def _root_.Refine.Serac.owed (names : List (List (Option Ident))) (S j : ℕ) : List (Ident × ℕ) :=
  names.flatMap fun a => a.zipIdx.filterMap fun x => if x.2 = 0 ∧ ¬ S.testBit j then none else x.1.map (·, x.2)
/-- Their places, if each is held, is not locked, and has this part and these signers. -/
def admits (names : List (List (Option Ident))) (S j : ℕ) : Option (List ℕ) :=
  (owed names S j).mapM fun x => (m.find x.1).filter fun i =>
    ∃ h ∈ m.items[i]?, partOf h.item = x.2 ∧ signersOf h.item = S ∧ h.state ≠ .locked
/-- Join closes each attempt to which a named item is bound, and locks the item. -/
def lock (places : List ℕ) : Memory φ :=
  places.foldl (fun m i => m.items[i]?.elim m fun h => (m.closeHolder h.state).put i .locked) m
/-- Binds an item to an attempt, or drops it, and says whether it was held. -/
def bind (x key : Ident) (drops : Prop) : Memory φ × Prop :=
  (m.find x).elim (m, False) fun i => (if drops then m.erase i else m.put i (.bound key), True)
/-- The names of the items of attempt k of a batch with the last digest g. -/
def _root_.Refine.Serac.namesOf (names : List (List (Option Ident))) (g : Bytes) (k : ℕ) : List Ident :=
  let parts := names.getD k []
  parts.mapIdx fun part x => x.getD (g, k * (parts.length - 1) + part - 1)
/-- Attempt k at a pass. The blocks of a void attempt are dropped, and an attempt that is void or lacks an item is closed. -/
def ready (names : List (List (Option Ident))) (S : ℕ) (g : Bytes) (m : Memory φ) (x : attempts.Attempt × ℕ) : Memory φ :=
  let own := namesOf names g x.2
  let r := own.zipIdx.foldl (fun r y => let s := r.1.bind y.1 (g, x.2) (x.1.void ∧ 0 < y.2); (s.1, r.2 ∧ s.2)) (m, ¬ x.1.void)
  let m' : Memory φ := { r.1 with attempts := r.1.attempts ++ [⟨(g, x.2), S, own, x.1, none⟩] }
  if r.2 then m' else m'.close r.1.attempts.length
/-- Pass holds the new blocks, takes the attempts from the last one down, and frees what is still locked. -/
def pass (names : List (List (Option Ident))) (S : ℕ) (made : attempts.Made) : Memory φ :=
  let g := bytes made.digest.val
  let new := made.blocks.val.reverse.map fun x => (⟨(g, x.1.val), .Block x.2, .locked⟩ : Kept)
  let m' := made.attempts.val.zipIdx.reverse.foldl (ready names S g) { m with items := m.items ++ new }
  { m' with items := m'.items.map (Kept.freed .locked) }

def names : List Ident := m.items.map (·.id)
def keys : List Ident := m.attempts.map (·.key)
/-- No two items, kits, pools or attempts have one name, and all digests have 64 bytes. -/
def Apart : Prop := m.names.Nodup ∧ (m.kits.map (·.1)).Nodup ∧ (m.pools.map (·.1)).Nodup ∧ m.keys.Nodup ∧
  (∀ x ∈ m.keys, x.1.length = 64) ∧ ∀ h ∈ m.items, ∀ x, h.state = .bound x → x.1.length = 64
/-- m' holds nothing that m does not hold, and what it holds is apart. -/
def Shrinks (m' : Memory φ) : Prop := m'.Apart ∧ (∀ h' ∈ m'.items, ∃ h ∈ m.items, h'.id = h.id ∧ h'.item = h.item) ∧
  m'.kits ⊆ m.kits ∧ m'.pools ⊆ m.pools ∧ m'.attempts ⊆ m.attempts
/-- Memory holds a name with the last digest g: that of an item, attempt, kit or pool, of an item that an attempt names, or of a kit in flight.
The pool that a held nonce names is not read. -/
def Knows (m : Memory serac.pool.Flight) (g : Bytes) : Prop :=
  (∃ x ∈ m.names ++ m.keys ++ m.kits.map (·.1) ++ m.attempts.flatMap (·.names), x.1 = g) ∨ (∃ x ∈ m.pools, x.1 = g) ∨
    ∃ a ∈ m.attempts, ∃ x ∈ a.flight, ∃ y ∈ x.kit, (nameId y.1).1 = g
end Memory

/-- **The calls of pool.rs compute these steps**, on memory under 2^30 entries. -/
def Pools : Prop := Words64 → ∀ (φ : Type) (ρ : pool.Flight → φ) (p : pool.Pool) (L : view.Limits),
  let m := memory ρ p
  (∀ x, pool.Pool.find p x ⦃ r => r.map (·.val) = m.find (nameId x) ⦄) ∧
  (∀ g, pool.Pool.pool p g ⦃ r => r.map (·.val) = m.pool (bytes g.val) ⦄) ∧
  (∀ (start : Slice U8) k, pool.Pool.kit p start k ⦃ r => r.map (·.val) = m.kit (bytes start.val) k.val ⦄ ∧
    pool.Pool.drop_named p start k ⦃ r => memory ρ r = m.dropNamed (bytes start.val, k.val) ⦄ ∧
    (start.val.length ≤ 64 → pool.Pool.attempt p start k ⦃ r => r.map (·.val) = m.attempt (bytes start.val) k.val ⦄)) ∧
  (∀ i : Usize, i.val < m.attempts.length → pool.Pool.close p i ⦃ r => memory ρ r = m.close i.val ⦄ ∧
    ∀ part : Usize, (∀ a ∈ m.attempts[i.val]?, part.val < a.names.length) →
      pool.Pool.bound p i part ⦃ r => Matches (fun j x => j.val = x) r (orElse .Used (m.bound i.val part.val)) ⦄) ∧
  pool.Pool.close_flights p ⦃ r => memory ρ r = m.closeFlights ⦄ ∧ pool.Pool.fail p L ⦃ r => memory ρ r = m.fail ⦄ ∧
  (∀ places : Slice Usize, (∀ i ∈ places.val, i.val < m.items.length) → pool.Pool.lock p L places ⦃ r => memory ρ r = m.lock (nats places.val) ⦄) ∧
  ∀ (names : Slice (alloc.vec.Vec (Option order.Name))) (S : U32), names.val.length ≤ 128 → (∀ a ∈ names.val, 1 ≤ a.val.length ∧ a.val.length ≤ 4) →
    (∀ j : Usize, j.val < 32 → (∀ h ∈ m.items, partOf h.item ≤ 3) → pool.Pool.admits p L names S j ⦃ r =>
      Matches (fun v l => nats v.val = l) r (orElse .Used (m.admits (partsOf names.val) S.val j.val)) ⦄) ∧
    ∀ made : attempts.Made, made.attempts.val.length ≤ names.val.length → m.count + made.blocks.val.length < 2 ^ 30 →
      pool.Pool.pass p L names S made ⦃ r => memory ρ r = m.pass (partsOf names.val) S.val made ⦄

/-- The test on a last digest is Knows. -/
def Recalls : Prop := ∀ p g, pool.Pool.knows p g ⦃ r => (r = true ↔ (memory id p).Knows (bytes g.val)) ⦄

/-- New memory is empty, and the reading under the identity loses nothing. -/
def Whole : Prop := pool.Pool.Insts.CoreDefaultDefault.default ⦃ p => memory id p = {} ⦄ ∧ Function.Injective (memory id)

/-- **The rules on items.** An item that is spent was bound to its attempt, and is no longer held. No step but a pass brings an item or an
attempt into memory, and a pass of attempts brings blocks and attempts of its own batch alone. -/
def SpentOnce : Prop := ∀ (φ : Type) (m : Memory φ), m.Apart →
  (∀ i part h m', m.spend i part = some (h, m') → h ∈ m.items ∧ h.id ∉ m'.names ∧ m.Shrinks m' ∧
    ∃ a ∈ m.attempts[i]?, a.names[part]? = some h.id ∧ h.state = .bound a.key) ∧
  (∀ i, ∀ x ∈ m.kits[i]?, x.1 ∉ (out m.kits i).map (·.1) ∧ m.Shrinks { m with kits := out m.kits i }) ∧
  (∀ i, m.Shrinks (m.close i)) ∧ (∀ x, m.Shrinks (m.dropNamed x)) ∧ m.Shrinks m.closeFlights ∧ m.Shrinks m.fail ∧
  (∀ places, m.Shrinks (m.lock places)) ∧
  ∀ names S (made : attempts.Made), let g := bytes made.digest.val; let m' := m.pass names S made
    (∀ x ∈ m'.names, x ∈ m.names ∨ x.1 = g) ∧ m'.kits = m.kits ∧ m'.pools = m.pools ∧
    (∀ a ∈ m'.attempts, a ∈ m.attempts ∨ a.key.1 = g ∧ a.flight = none ∧ a.signers = S) ∧
    ((∀ x ∈ m.names ++ m.keys, x.1 ≠ g) → (made.blocks.val.map (·.1)).Nodup → m'.Apart)

/-- **What each step leaves.** Close erases the attempt and leaves no item bound to it. The sweeps keep exactly the ready attempts, the
entries with other names, and the items that are not locked. After a lock the named items are locked, and the attempts to which they
were bound are closed. After a pass no item is locked, and if the digest is new to items and attempts, the indexes of the new blocks differ and the attempts of
the batch name no item twice, then no new attempt is void and each holds all its items. -/
def Leaves : Prop := ∀ (φ : Type) (m : Memory φ), m.Apart →
  (∀ i, ∀ a ∈ m.attempts[i]?, a.key ∉ (m.close i).keys ∧ ∀ h ∈ (m.close i).items, h.state ≠ .bound a.key) ∧
  m.closeFlights.attempts.Perm (m.attempts.filter (·.flight.isNone)) ∧
  m.closeFlights.items = m.items.map (fun h => if ∃ a ∈ m.attempts, a.flight.isSome ∧ h.state = .bound a.key then { h with state := .free } else h) ∧
  (∀ (α : Type) (hit : α → Prop) (l : List α), (without hit l).Perm (l.filter (¬ hit ·))) ∧
  (∀ x, (m.dropNamed x).names.Perm (m.names.filter fun y => ¬ (y.1.take 8 = x.1 ∧ y.2 = x.2)) ∧
    ∀ h ∈ m.items, h.id.1.take 8 = x.1 → h.id.2 = x.2 → ∀ y, h.state = .bound y → y ∉ (m.dropNamed x).keys) ∧
  (∀ places, ∀ i ∈ places, ∀ h ∈ m.items[i]?, (m.lock places).items[i]? = some { h with state := .locked } ∧
    ∀ y, h.state = .bound y → y ∉ (m.lock places).keys) ∧
  ∀ names S (made : attempts.Made), let g := bytes made.digest.val; let m' := m.pass names S made
    (∀ h ∈ m'.items, h.state ≠ .locked) ∧ ((∀ x ∈ m.names ++ m.keys, x.1 ≠ g) → (made.blocks.val.map (·.1)).Nodup →
      ((List.range made.attempts.val.length).flatMap (namesOf names g)).Nodup →
      ∀ a ∈ m'.attempts, a.key.1 = g → a.data.void = false ∧ a.names = namesOf names g a.key.2 ∧
        ∀ x ∈ a.names, ∃ h ∈ m'.items, h.id = x ∧ h.state = .bound a.key)

end Refine.Serac
