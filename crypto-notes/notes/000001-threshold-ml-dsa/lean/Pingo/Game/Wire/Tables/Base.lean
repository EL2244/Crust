import Pingo.Game.Wire.Tables.Clash
import Pingo.Game.Inner.Ledger.Unique

/-! # Pingo: quiet changes, and the rule for changes of the tables -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' s'' : Mir Γ} {L L' L'' : Rec Γ}

namespace Mir
variable (C s)
/-- A guess at this input raises the flag. -/
def Flags : Other Γ → Prop
  | .digest (.commit pid b i sd) | .pad pid b i sd _ => ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧
      s.ledger.Has (.commit pid b j) ∧ s.truth.sd pid b j = sd ∧ ¬ s.ledger.Openable C pid b j
  | y => s.Hit C y
/-- The mirror itself minted the value at this hidden input. -/
def Kept : Other Γ → Prop
  | .digest (.leaf pid b k i _ v) => ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧ ∃ a ∈ s.truth.att pid b k j,
      v = maskedLeaf s.truth.tapes Y pid b j a
  | .digest (.commit ..) => True
  | .pad pid b i _ k => ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧ s.ledger.twist pid b k j ≠ none
  | .cover ct j i _ => ∃ y ∈ s.ledger.place ct, ∃ p p', y.2.2.S p = j ∧ y.2.2.S p' = i ∧ s.truth.cover ct p p' ≠ none
  | .lock vw i _ => ∃ y ∈ s.ledger.scene vw, ∃ z ∈ s.ledger.place y.ct, ∃ p, z.2.2.S p = i ∧ s.truth.lock vw p ≠ none
  | _ => False
end Mir
/-- The inputs that the five uses of `again` pass on. -/
def onLeaf (pid : Dig) (b k : Serial) (i : Party Γ) : Other Γ → Prop
  | .digest (.leaf p b' k' i' ..) => (p, b', k', i') = (pid, b, k, i) | _ => False
def onTurn (lst : Dig) : Other Γ → Prop | .digest (.turn c ..) => c = lst | _ => False
def onSd (pid : Dig) (b : Serial) (i : Party Γ) : Other Γ → Prop
  | .digest (.commit p b' i' _) | .pad p b' i' .. => (p, b', i') = (pid, b, i) | _ => False
def onCover (ct : Dig) : Other Γ → Prop | .cover c .. => c = ct | _ => False
def onLock (vw : Dig) : Other Γ → Prop | .lock v .. => v = vw | _ => False
/-- The earlier calls that `P` marks were passed on as guesses, and none was right. -/
structure Retried (C : Finset (Party Γ)) (P : Other Γ → Prop) (s s' : Mir Γ) : Prop where
  fine : ¬ s'.truth.bad
  book : s'.book = { s.book with calls := s.book.calls.filter fun z => !decide (P z) }
  quiet : ∀ L, Quiet C s L s' L
  missed : ∀ y ∈ s.book.calls, P y → ¬ s.Flags C y
/-- The record has grown by calls that mint nothing, and its hashes are those of the table. -/
def Rec.Idle (g : Table Γ) (L L' : Rec Γ) : Prop :=
  ∃ l, L' = l ++ L ∧ ∀ e ∈ l, (∀ z, e.1 ≠ .mint z) ∧ ∀ y a, e = ⟨.fips y, a⟩ → a = hashOn g y
/-- The record has grown, agrees with the table and mints each input once. -/
structure Agrees (g : Table Γ) (L L' : Rec Γ) : Prop where
  record : L <:+ L'
  mints : ∀ z a, L'.Has z a → a = g z
  hashes : ∀ y a, ⟨.fips y, a⟩ ∈ L' → a = hashOn g y
  once : L'.Once
/-- The hidden values are those of the record. -/
structure Stored (key : KeyOnly.Public) (s : Mir Γ) (L : Rec Γ) : Prop where
  att : ∀ pid b k j, s.truth.att pid b k j ≠ none ↔ s.ledger.Has (.leaf pid b k j)
  leaf : ∀ pid b k j, ∀ Y ∈ s.ledger.layout pid, ∀ a ∈ s.truth.att pid b k j,
    L.Gave (.leaf pid b k (Y.S j) a.salt (maskedLeaf s.truth.tapes Y pid b j a)) (s.book.leaf pid b k j)
  cm : ∀ pid b j, ∀ Y ∈ s.ledger.layout pid, s.ledger.Has (.commit pid b j) →
    L.Gave (.commit pid b (Y.S j) (s.truth.sd pid b j)) (s.book.cm pid b j)
  pad : ∀ pid b k j, ∀ Y ∈ s.ledger.layout pid, s.ledger.twist pid b k j ≠ none →
    L.Has (.other (.pad pid b (Y.S j) (s.truth.sd pid b j) k)) (s.truth.pad pid b j k) ∧ ∀ a ∈ s.truth.att pid b k j,
      s.book.padded pid b j k = JointTest.cells (image key.1.2 (JointTest.parts a.nonce)) + s.truth.pad pid b j k
  cover : ∀ ct j i u, s.truth.cover ct j i = some u → ∃ y ∈ s.ledger.place ct,
    L.Has (.other (.cover ct (y.2.2.S j) (y.2.2.S i) (s.truth.tapes {y.2.2.S j, y.2.2.S i} (.gate ct (y.2.2.S j) (y.2.2.S i))))) u
  gate : ∀ ct j i, s.ledger.Has (.gate ct j i) → s.truth.cover ct j i ≠ none
  lock : ∀ vw j u, s.truth.lock vw j = some u → s.ledger.Has (.respond vw j) ∧ ∃ x ∈ s.ledger.scene vw, ∃ y ∈ s.ledger.place x.ct,
    j ∈ Γ.keepers y.2.1 → L.Has (.other (.lock vw (y.2.2.S j) (keyAt s.truth.tapes y.2.2 vw j))) u

/-! ## Records -/
namespace Rec.Idle
theorem refl : Idle g L L := ⟨[], rfl, by simp⟩
theorem trans (h : Idle g L L') (h' : Idle g L' L'') : Idle g L L'' := by
  obtain ⟨l, rfl, u⟩ := h; obtain ⟨l', rfl, u'⟩ := h'
  exact ⟨l' ++ l, by simp, fun e m => (List.mem_append.1 m).elim (u' e) (u e)⟩
theorem fips (y : Bytes) : Idle g L (⟨.fips y, hashOn g y⟩ :: L) :=
  ⟨[_], rfl, fun e m => by obtain rfl := List.mem_singleton.1 m; exact ⟨nofun, fun _ _ q => by cases q; rfl⟩⟩
theorem note (d : List Dig) : Idle g L (⟨.note d, ()⟩ :: L) :=
  ⟨[_], rfl, fun e m => by obtain rfl := List.mem_singleton.1 m; exact ⟨nofun, nofun⟩⟩
theorem bytes (x : Salt) : Idle g L (⟨.bytes, x⟩ :: L) :=
  ⟨[_], rfl, fun e m => by obtain rfl := List.mem_singleton.1 m; exact ⟨nofun, nofun⟩⟩
theorem record (h : Idle g L L') : L <:+ L' := let ⟨l, e, _⟩ := h; e ▸ List.suffix_append _ _
theorem has (h : Idle g L L') {z a} : L'.Has z a ↔ L.Has z a := by
  obtain ⟨l, rfl, u⟩ := h
  exact ⟨fun m => (List.mem_append.1 m).resolve_left fun q => (u _ q).1 z rfl, fun m => List.mem_append_right _ m⟩
theorem once (h : Idle g L L') : L'.Once ↔ L.Once := by
  obtain ⟨l, rfl, u⟩ := h
  induction l with
  | nil => rfl
  | cons e l ih => exact (once_skip (u e List.mem_cons_self).1).trans (ih fun e m => u e (List.mem_cons_of_mem _ m))
end Rec.Idle
namespace Agrees
theorem refl (h : Agrees g L L') : Agrees g L' L' := ⟨List.suffix_rfl, h.mints, h.hashes, h.once⟩
theorem trans (h : Agrees g L L') (h' : Agrees g L' L'') : Agrees g L L'' := ⟨h.record.trans h'.record, h'.mints, h'.hashes, h'.once⟩
theorem plain (h : Agrees g L L') (p : Rec.Idle g L' L'') : Agrees g L L'' :=
  ⟨h.record.trans p.record, fun z a m => h.mints z a (p.has.1 m), fun y a m => by
    obtain ⟨l, rfl, u⟩ := p
    exact (List.mem_append.1 m).elim (fun q => (u _ q).2 y a rfl) (h.hashes y a), p.once.2 h.once⟩
theorem mint (h : Agrees g L L') {z} (new : ∀ a, ¬ L'.Has z a) : Agrees g L (⟨.mint z, g z⟩ :: L') :=
  ⟨h.record.trans (List.suffix_cons _ _), fun z' a m => by
    rcases List.mem_cons.1 m with q | q
    · cases q; rfl
    · exact h.mints z' a q, fun y a m => h.hashes y a (by simpa using m), Rec.once_mint.2 ⟨new, h.once⟩⟩
end Agrees

/-! ## Parts of the invariant -/
namespace Tabs
theorem agrees (T : Tabs g C key s L) : Agrees g L L := ⟨List.suffix_rfl, T.mints, T.hashes, T.once⟩
theorem stored (T : Tabs g C key s L) : Stored key s L := ⟨T.att, T.leaf, T.cm, T.pad, T.cover, T.gate, T.lock⟩
theorem only (T : Tabs g C key s L) {y a} (m : L.Has (.other y) a) (h : s.Hit C y) : s.Kept y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> try exact h.elim
  exacts [T.leafOnly _ _ _ _ _ _ _ m h, T.turnOnly _ _ _ _ _ m h, trivial, T.padOnly _ _ _ _ _ _ m h, T.coverOnly _ _ _ _ _ m h,
    T.lockOnly _ _ _ _ m h]
theorem value (T : Tabs g C key s L) {z a} (h : s.book.table z = some a) : a = g z := T.mints _ _ (T.table _ _ h)
/-- An input that is not in the table and not hidden was not minted. -/
theorem unminted (T : Tabs g C key s L) {z} (h : s.book.table z = none) (n : ∀ y, z = .other y → ¬ s.Hit C y ∧ ¬ s.Waits C y) (a) :
    ¬ L.Has z a := fun m => by
  rcases T.covered z a m with e | ⟨y, e, u⟩
  · simp [h] at e
  · exact u.elim (n y e).1 (n y e).2
/-- A hidden input whose value the mirror has not minted was not minted at all. -/
theorem unkept (T : Tabs g C key s L) {y} (h : s.Hit C y) (n : ¬ s.Kept y) (a) : ¬ L.Has (.other y) a := fun m => n (T.only m h)
theorem of_parts (G : Agrees g L L') (H : Stored key s' L') (table : ∀ z a, s'.book.table z = some a → L'.Has z a)
    (covered : ∀ z a, L'.Has z a → s'.book.table z = some a ∨ ∃ y, z = .other y ∧ (s'.Hit C y ∨ s'.Waits C y))
    (missed : ∀ y, s'.Hit C y → s'.book.table (.other y) = none)
    (calls : ∀ y, s'.book.table (.other y) ≠ none → y ∈ s'.book.calls ∨ s'.Made y)
    (only : ∀ y a, L'.Has (.other y) a → s'.Hit C y → s'.Kept y) : Tabs g C key s' L' :=
  { G, H with
    table, covered, missed, calls
    leafOnly := fun _ _ _ _ _ _ _ => only _ _, padOnly := fun _ _ _ _ _ _ => only _ _, coverOnly := fun _ _ _ _ _ => only _ _
    lockOnly := fun _ _ _ _ => only _ _, turnOnly := fun _ _ _ _ _ => only _ _ }
/-- **The rule for a change in which no old entry of the table becomes hidden.** -/
theorem move (T : Tabs g C key s L) (G : Agrees g L L') (H : Stored key s' L')
    (keep : ∀ z a, s.book.table z = some a → s'.book.table z = some a)
    (shown : ∀ z a, s'.book.table z = some a → s.book.table z = some a ∨
      L'.Has z a ∧ ∀ y, z = .other y → ¬ s'.Hit C y ∧ (y ∈ s'.book.calls ∨ s'.Made y))
    (minted : ∀ z a, L'.Has z a → L.Has z a ∨ s'.book.table z = some a ∨ ∃ y, z = .other y ∧ s'.Hit C y ∧ s'.Kept y)
    (hit : ∀ y, s'.Hit C y → s.Hit C y ∨ s.book.table (.other y) = none ∧ ∀ a, ¬ L.Has (.other y) a)
    (gone : ∀ y a, s.Hit C y → s.Kept y → L.Has (.other y) a → s'.Hit C y ∨ s'.Waits C y ∨ s'.book.table (.other y) = some a)
    (waits : ∀ y, s.Waits C y → s'.Waits C y)
    (calls : ∀ y, y ∈ s.book.calls ∨ s.Made y → y ∈ s'.book.calls ∨ s'.Made y)
    (kept : ∀ y, s.Hit C y → s'.Hit C y → s.Kept y → s'.Kept y) : Tabs g C key s' L' := by
  have missed y (h : s'.Hit C y) : s'.book.table (.other y) = none := by
    rcases e : s'.book.table (.other y) with _ | a
    · rfl
    rcases shown _ _ e with q | ⟨-, q⟩
    · rcases hit y h with u | ⟨u, -⟩
      · simp [T.missed y u] at q
      · simp [u] at q
    · exact ((q y rfl).1 h).elim
  refine of_parts G H (fun z a e => (shown z a e).elim (fun q => (T.table z a q).mono G.record) (·.1)) (fun z a m => ?_) missed
    (fun y e => ?_) fun y a m h => ?_
  · rcases minted z a m with q | q | ⟨y, e, h, -⟩
    · rcases T.covered z a q with u | ⟨y, rfl, u | u⟩
      · exact .inl (keep z a u)
      · rcases gone y a u (T.only q u) q with v | v | v
        exacts [.inr ⟨y, rfl, .inl v⟩, .inr ⟨y, rfl, .inr v⟩, .inl v]
      · exact .inr ⟨y, rfl, .inr (waits y u)⟩
    exacts [.inl q, .inr ⟨y, e, .inl h⟩]
  · obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 e
    exact (shown _ a e).elim (fun q => calls y (T.calls y (by simp [q]))) fun q => (q.2 y rfl).2
  · rcases minted _ a m with q | q | ⟨y', e, -, k⟩
    · rcases hit y h with u | ⟨-, u⟩
      exacts [kept y u h (T.only q u), (u a q).elim]
    · simp [missed y h] at q
    · cases e; exact k
end Tabs
theorem Stored.mono (H : Stored key s L) (r : L <:+ L') : Stored key s L' :=
  ⟨H.att, fun _ _ _ _ Y e a u => (H.leaf _ _ _ _ Y e a u).mono r, fun _ _ _ Y e u => (H.cm _ _ _ Y e u).mono r,
    fun _ _ _ _ Y e u => (H.pad _ _ _ _ Y e u).imp_left (·.mono r), fun _ _ _ u e => (H.cover _ _ _ u e).imp fun _ q => q.imp_right (·.mono r),
    H.gate, fun _ _ u e => (H.lock _ _ u e).imp_right fun ⟨x, p, y, q, v⟩ => ⟨x, p, y, q, fun k => (v k).mono r⟩⟩
end Pingo.Game
