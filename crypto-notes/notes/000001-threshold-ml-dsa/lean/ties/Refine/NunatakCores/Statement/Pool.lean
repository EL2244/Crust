import Refine.NunatakCores.Statement.Items
import Rust.NunatakCores.Funs.Pool
/-! # Items and attempts in memory

Section 5 of specs/nunatak-cores.md. Memory holds two lists. What an attempt in flight keeps is read through a map ρ, and all claims but Counts and Whole, which take the identity,
hold for every ρ: the identity fixes the whole state, and Statement.Party takes the reading of the specification. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine (Abort)
open Common (Bytes)

/-- A held item is free, locked or bound to one attempt. -/
inductive Stand | free | locked | bound (key : Ident)
structure Kept where (id : Ident) (item : items.Item) (state : Stand)
/-- An attempt that is not closed. It is ready while it has no flight. -/
structure Opened (φ : Type) where
  key : Ident
  (signers approvers : ℕ)
  approved : Option Bytes
  names : List Ident
  data : items.Attempt
  flight : Option φ
structure Memory (φ : Type) where (items : List Kept) (attempts : List (Opened φ))

def stand : pool.State → Stand | .Free => .free | .Locked => .locked | .Bound b k => .bound (bytes b.val, k.val)
def kept (h : pool.Held) : Kept := ⟨nameId h.«name», h.item, stand h.state⟩
def opened {φ : Type} (ρ : pool.Flight → φ) (a : pool.Open) : Opened φ := ⟨(bytes a.batch.val, a.k.val), a.signers.val, a.approvers.val,
  a.approved.map (bytes ·.val), a.names.val.map nameId, a.data, a.flight.map ρ⟩
def memory {φ : Type} (ρ : pool.Flight → φ) (p : pool.Pool) : Memory φ := ⟨p.items.val.map kept, p.attempts.val.map (opened ρ)⟩

/-- Beside this many items and attempts, n new attempts with their items stay within 8,192. -/
def HasRoom (p : profile.Profile) (held n : ℕ) : Prop := held + n * (2 + p.stages.val) ≤ 8192
/-- Erases entry i. The last entry takes its place. -/
def out {α : Type} (l : List α) (i : ℕ) : List α := (l.getLast?.elim l (l.set i)).dropLast
/-- An item in this state becomes free. -/
def Kept.freed (s : Stand) (h : Kept) : Kept := if h.state = s then { h with state := .free } else h

namespace Memory
variable {φ : Type} (m : Memory φ)
/-- The last place of an item with this name. -/
def find (x : Ident) : Option ℕ := ((List.range m.items.length).filter fun i => ∃ h ∈ m.items[i]?, h.id = x).getLast?
/-- The first place of an attempt with this number whose digest starts with these bytes. -/
def attempt (start : Bytes) (k : ℕ) : Option ℕ := m.attempts.findIdx? fun a => a.key.2 = k ∧ start <+: a.key.1
/-- To close an attempt is to erase it and to free the items that are still bound to it. -/
def close (i : ℕ) : Memory φ := m.attempts[i]?.elim m fun a => ⟨m.items.map (Kept.freed (.bound a.key)), out m.attempts i⟩
def closeHolder : Stand → Memory φ
  | .bound x => (m.attempt x.1 x.2).elim m m.close
  | _ => m
def erase (i : ℕ) : Memory φ := { m with items := out m.items i }
/-- To drop an item closes the attempt to which it is bound. -/
def drop (i : ℕ) : Memory φ := m.items[i]?.elim m fun h => (m.erase i).closeHolder h.state
def put (i : ℕ) (s : Stand) : Memory φ := { m with items := m.items.modify i fun h => { h with state := s } }
/-- n steps from place i on. Where hit holds, act erases the entry, and the place is read again. -/
def sweep (hit : Memory φ → ℕ → Prop) (act : Memory φ → ℕ → Memory φ) : ℕ → ℕ → Memory φ → Memory φ
  | 0, _, m => m
  | n + 1, i, m => if hit m i then sweep hit act n i (act m i) else sweep hit act n (i + 1) m
/-- Closes all attempts that have left ready. -/
def closeFlights : Memory φ := sweep (fun m i => ∃ a ∈ m.attempts[i]?, a.flight.isSome) close m.attempts.length 0 m
/-- Drops all items whose digest starts with these bytes and that have this index. -/
def dropNamed (x : Ident) : Memory φ := sweep (fun m i => ∃ h ∈ m.items[i]?, x.1 <+: h.id.1 ∧ h.id.2 = x.2) drop m.items.length 0 m
/-- Fail drops the locked items. -/
def fail : Memory φ := sweep (fun m i => ∃ h ∈ m.items[i]?, h.state = .locked) erase m.items.length 0 m
/-- Takes the item of a part of attempt i out of memory, if it is bound to this attempt. -/
def spend (i part : ℕ) : Option (Kept × Memory φ) := do
  let a ← m.attempts[i]?
  let j ← m.find (← a.names[part]?)
  let h ← m.items[j]?
  if h.state = .bound a.key then some (h, m.erase j) else none
/-- The places of the carried items, if each is held, is not locked, and has the part, signers and preparers of the request. -/
def admits (o : items.Order) (preparers : ℕ) : Option (List ℕ) :=
  (carriedAt o).mapM fun x => (m.find x.1).filter fun i =>
    ∃ h ∈ m.items[i]?, h.item.part.val = x.2 ∧ h.item.signers = o.signers ∧ h.item.preparers.val = preparers ∧ h.state ≠ .locked
/-- Join closes each attempt to which a carried item is bound, and locks the item. -/
def lock (places : List ℕ) : Memory φ :=
  places.foldl (fun m i => m.items[i]?.elim m fun h => (m.closeHolder h.state).put i .locked) m
/-- Binds a locked item to an attempt, or drops it, and says whether it was held and locked. -/
def bind (x key : Ident) (drops : Prop) : Memory φ × Prop :=
  ((m.find x).filter fun i => ∃ h ∈ m.items[i]?, h.state = .locked).elim (m, False) fun i =>
    (if drops then m.erase i else m.put i (.bound key), True)
/-- The names of the items of attempt k of a batch with the last digest g. -/
def _root_.Refine.NunatakCores.namesOf (o : items.Order) (g : Bytes) (k : ℕ) : List Ident :=
  let parts := (named o).getD k []
  parts.mapIdx fun part x => x.getD (g, k * parts.length + part)
/-- Attempt k at a pass. The blocks of a void attempt are dropped, and an attempt that is void or lacks a locked item is closed. -/
def ready (o : items.Order) (g : Bytes) (m : Memory φ) (x : items.Attempt × ℕ) : Memory φ :=
  let names := namesOf o g x.2
  let r := names.zipIdx.foldl (fun r y => let s := r.1.bind y.1 (g, x.2) (x.1.void ∧ 0 < y.2); (s.1, r.2 ∧ s.2)) (m, ¬ x.1.void)
  let m' : Memory φ := ⟨r.1.items, r.1.attempts ++ [⟨(g, x.2), o.signers.val, o.approvers.val, none, names, x.1, none⟩]⟩
  if r.2 then m' else m'.close r.1.attempts.length
/-- Pass holds the new items, takes the attempts from the last one down, and frees what is still locked. -/
def pass (o : items.Order) (made : items.Made) : Memory φ :=
  let g := bytes made.digest.val
  let new := made.items.val.reverse.map fun x => (⟨(g, x.1.val), x.2, .locked⟩ : Kept)
  let m' := made.attempts.val.zipIdx.reverse.foldl (ready o g) ⟨m.items ++ new, m.attempts⟩
  ⟨m'.items.map (Kept.freed .locked), m'.attempts⟩

def names : List Ident := m.items.map (·.id)
def keys : List Ident := m.attempts.map (·.key)
/-- An item, an attempt or an item that an attempt names lies in the batch with the last digest g. -/
def Knows (g : Bytes) : Prop := ∃ x ∈ m.names ++ m.keys ++ m.attempts.flatMap (·.names), x.1 = g
/-- No two items have one name, no two attempts have one key, and all digests have 64 bytes. -/
def Apart : Prop := m.names.Nodup ∧ m.keys.Nodup ∧ (∀ x ∈ m.keys, x.1.length = 64) ∧ ∀ h ∈ m.items, ∀ x, h.state = .bound x → x.1.length = 64
/-- m' holds no item, and no attempt, that m does not hold, and its items and attempts are apart. -/
def Shrinks (m' : Memory φ) : Prop :=
  m'.Apart ∧ (∀ h' ∈ m'.items, ∃ h ∈ m.items, h'.id = h.id ∧ h'.item = h.item) ∧ m'.attempts ⊆ m.attempts
end Memory

/-- **The calls of pool.rs compute these steps**, on memory under 2^30 entries. -/
def Pools : Prop := ∀ (φ : Type) (ρ : pool.Flight → φ) (p : pool.Pool) (L : view.Limits),
  let m := memory ρ p
  (∀ x, pool.Pool.find p x ⦃ r => r.map (·.val) = m.find (nameId x) ⦄) ∧
  (∀ (start : Slice U8) k, start.val.length ≤ 64 → pool.Pool.attempt p start k ⦃ r => r.map (·.val) = m.attempt (bytes start.val) k.val ⦄) ∧
  (∀ i : Usize, i.val < m.attempts.length → pool.Pool.close p i ⦃ r => memory ρ r = m.close i.val ⦄ ∧
    ∀ part : Usize, (∀ a ∈ m.attempts[i.val]?, part.val < a.names.length) → pool.Pool.spend p i part ⦃ r p' =>
      Matches (fun h x => (kept h, memory ρ p') = x) r (orElse .Used (m.spend i.val part.val)) ∧ (r = .Err .Used → p' = p) ⦄) ∧
  (∀ i : Usize, i.val < m.items.length → pool.Pool.drop_item p i ⦃ r => memory ρ r = m.drop i.val ⦄) ∧
  pool.Pool.close_flights p ⦃ r => memory ρ r = m.closeFlights ⦄ ∧ pool.Pool.fail p L ⦃ r => memory ρ r = m.fail ⦄ ∧
  pool.Pool.clear p ⦃ r => memory ρ r = ⟨[], []⟩ ⦄ ∧
  (∀ places : Slice Usize, (∀ i ∈ places.val, i.val < m.items.length) → pool.Pool.lock p L places ⦃ r => memory ρ r = m.lock (nats places.val) ⦄) ∧
  ∀ o : items.Order, (named o).length ≤ 64 → (∀ a ∈ named o, a.length ≤ 7) →
    (∀ preparers, pool.Pool.admits p L o preparers ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Used (m.admits o preparers.val)) ⦄) ∧
    ∀ made : items.Made, made.attempts.val.length ≤ (named o).length → m.items.length + made.items.val.length < 2 ^ 30 →
      m.attempts.length < 2 ^ 30 → pool.Pool.pass p L o made ⦃ r => memory ρ r = m.pass o made ⦄

/-- **knows tells whether memory names a batch.** -/
def Knowing : Prop := ∀ (φ : Type) (ρ : pool.Flight → φ) (p : pool.Pool) g,
  pool.Pool.knows p g ⦃ r => (r = true ↔ (memory ρ p).Knows (bytes g.val)) ⦄

/-- The bits of an item, and of an attempt whose difference takes w bits a place. -/
def itemBits (x : items.Item) : ℕ :=
  23 * x.points.val.length + 3 * (x.g.val.length + x.own.val.length) + (x.bits.val.map fun b => 64 * b.val.length).sum
def attemptBits (w : ℕ) (a : items.Attempt) : ℕ := w * a.difference.val.length + 23 * a.joint.val.length + 9 * a.mask.val.length +
  (256 * (a.w.val.head?.elim 0 (·.val.length)) + 512 * (a.zeta.val.length + 1))
/-- **Counts.** New memory is empty. bytes gives the packed size of the values of items and attempts, without flights, if each attempt has a digit of W and the count of bits fits a word. -/
def Counts : Prop := pool.Pool.Insts.CoreDefaultDefault.default ⦃ p => memory id p = ⟨[], []⟩ ⦄ ∧ ∀ (p : pool.Pool) (w : Usize),
  let bits := (p.items.val.map fun h => itemBits h.item).sum + (p.attempts.val.map fun a => attemptBits w.val a.data).sum
  (∀ a ∈ p.attempts.val, a.data.w.val ≠ []) → bits ≤ Usize.max → pool.Pool.bytes p w ⦃ r => r.val = bits / 8 ⦄

/-- The reading under the identity loses nothing. -/
def Whole : Prop := Function.Injective (memory id)

/-- **The rules on items.** An item that is spent was bound to its attempt, and is no longer held. No step but a pass brings an item or an
attempt into memory, and a pass brings items and attempts of its own batch alone. So a name that has left memory comes back only with a
batch whose last digest is that of an earlier one. This is single use of names. That values differ under different names is not shown. -/
def SpentOnce : Prop := ∀ (φ : Type) (m : Memory φ), m.Apart →
  (∀ i part h m', m.spend i part = some (h, m') → h ∈ m.items ∧ h.id ∉ m'.names ∧ m.Shrinks m' ∧
    ∃ a ∈ m.attempts[i]?, a.names[part]? = some h.id ∧ h.state = .bound a.key) ∧
  (∀ i, m.Shrinks (m.close i) ∧ m.Shrinks (m.drop i)) ∧ (∀ x, m.Shrinks (m.dropNamed x)) ∧
  m.Shrinks m.closeFlights ∧ m.Shrinks m.fail ∧ (∀ places, m.Shrinks (m.lock places)) ∧
  ∀ o (made : items.Made), let g := bytes made.digest.val; let m' := m.pass o made
    (∀ x ∈ m'.names, x ∈ m.names ∨ x.1 = g) ∧ (∀ a ∈ m'.attempts, a ∈ m.attempts ∨ a.key.1 = g ∧ a.flight = none ∧ a.approved = none) ∧
    ((∀ x ∈ m.names ++ m.keys, x.1 ≠ g) → (made.items.val.map (·.1)).Nodup → m'.Apart)

/-- **What each step leaves.** Close erases the attempt and leaves no item bound to it. The sweeps keep exactly the ready attempts, the
items with other names, and the items that are not locked. After a lock the carried items are locked, and the attempts to which they
were bound are closed. After a pass no item is locked, and if the digest is new to items and attempts and the indexes of the new items differ, then no new
attempt is void and each holds all its items. -/
def Leaves : Prop := ∀ (φ : Type) (m : Memory φ), m.Apart →
  (∀ i, ∀ a ∈ m.attempts[i]?, a.key ∉ (m.close i).keys ∧ ∀ h ∈ (m.close i).items, h.state ≠ .bound a.key) ∧
  m.closeFlights.attempts.Perm (m.attempts.filter (·.flight.isNone)) ∧
  m.closeFlights.items = m.items.map (fun h => if ∃ a ∈ m.attempts, a.flight.isSome ∧ h.state = .bound a.key then { h with state := .free } else h) ∧
  (∀ x, (m.dropNamed x).names.Perm (m.names.filter fun y => ¬ (x.1 <+: y.1 ∧ y.2 = x.2)) ∧
    ∀ h ∈ m.items, x.1 <+: h.id.1 → h.id.2 = x.2 → ∀ y, h.state = .bound y → y ∉ (m.dropNamed x).keys) ∧
  (m.fail.items.Perm (m.items.filter (·.state ≠ .locked)) ∧ m.fail.attempts = m.attempts) ∧
  (∀ places, ∀ i ∈ places, ∀ h ∈ m.items[i]?, (m.lock places).items[i]? = some { h with state := .locked } ∧
    ∀ y, h.state = .bound y → y ∉ (m.lock places).keys) ∧
  ∀ o (made : items.Made), let g := bytes made.digest.val; let m' := m.pass o made
    (∀ h ∈ m'.items, h.state ≠ .locked) ∧ ((∀ x ∈ m.names ++ m.keys, x.1 ≠ g) → (made.items.val.map (·.1)).Nodup →
      ∀ a ∈ m'.attempts, a.key.1 = g → a.data.void = false ∧ a.names = namesOf o g a.key.2 ∧
        ∀ x ∈ a.names, ∃ h ∈ m'.items, h.id = x ∧ h.state = .bound a.key)

end Refine.NunatakCores
