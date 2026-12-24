import Pingo.Game.Wire.Tables.Quiet

/-! # Pingo: the tables under each call of the inner game

Each lemma starts from a state with `Tabs`, a legal ledger and an allowed call, and names the state after the call with the calls of
`again`, `mint` and `program` that belong to it. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' s₁ s₂ : Mir Γ} {L L' : Rec Γ}
  {pick : Dig → Serial → Serial → Option Challenge} {U : Tapes Γ} {pid ct vw lst : Dig} {b k : Serial} {i j : Place Γ} {Y : Layout Γ}

theorem set_self (t : Tab (Ora.Ans (Γ := Γ))) (z v) : update t z v z = v := update_self ..
theorem set_ne (t : Tab (Ora.Ans (Γ := Γ))) {z z'} (n : z' ≠ z) (v) : update t z v z' = t z' := update_of_ne n ..
/-- The two states of the true game agree on all that the tables read. -/
structure Truth.Alike (t t' : Truth Γ) : Prop where
  (tapes : t'.tapes = t.tapes) (att : t'.att = t.att) (sd : t'.sd = t.sd) (pad : t'.pad = t.pad) (cover : t'.cover = t.cover)
  (lock : t'.lock = t.lock)
/-- The two books agree on all that the tables read, apart from the table. -/
structure _root_.Pingo.Book.Alike (t t' : Book Γ) : Prop where
  (calls : t'.calls = t.calls) (leaf : t'.leaf = t.leaf) (cm : t'.cm = t.cm) (padded : t'.padded = t.padded)
/-- The calls that the tables do not read. -/
def unread : Inner Γ → Prop
  | .kappa .. | .coins _ | .bind .. | .reply .. | .weights .. | .coin .. | .toss .. => True
  | x => tries x

theorem Truth.Alike.refl (t : Truth Γ) : t.Alike t := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Truth.Alike.of_eq {t t' : Truth Γ} (e : t' = t) : t.Alike t' := e ▸ .refl _
theorem _root_.Pingo.Book.Alike.refl (t : Book Γ) : t.Alike t := ⟨rfl, rfl, rfl, rfl⟩
theorem _root_.Pingo.Book.Alike.of_eq {t t' : Book Γ} (e : t' = t) : t.Alike t' := e ▸ .refl _
/-- The lookups that the tables read agree, and so do the calls other than those that `V` marks. -/
structure Sees (V : Inner Γ → Prop) (s s' : Mir Γ) : Prop where
  (layout : s'.ledger.layout = s.ledger.layout) (listed : s'.ledger.listed = s.ledger.listed) (place : s'.ledger.place = s.ledger.place)
  (scene : s'.ledger.scene = s.ledger.scene) (twist : s'.ledger.twist = s.ledger.twist) (proved : s'.ledger.proved = s.ledger.proved)
  has : ∀ y, ¬ V y → (s'.ledger.Has y ↔ s.ledger.Has y)
  up : ∀ y, s.ledger.Has y → s'.ledger.Has y
  tapes : s'.truth.tapes = s.truth.tapes
/-- The calls that change no lookup of the tables. -/
def unlooked : Inner Γ → Prop | .pool .. | .list .. | .content .. | .view .. | .cells .. | .prove .. => False | _ => True
namespace Sees
variable {V : Inner Γ → Prop}
theorem of_eq (hl : s'.ledger = s.ledger) (ht : s'.truth.tapes = s.truth.tapes) : Sees V s s' := by
  constructor <;> simp [hl, ht]
theorem of_cons {x a} (u : unlooked x) (v : V x) (hl : s'.ledger = ⟨x, a⟩ :: s.ledger) (ht : s'.truth.tapes = s.truth.tapes) : Sees V s s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun y n => by rw [hl, has_cons, or_iff_right fun e : y = x => n (e ▸ v)], fun y m => hl ▸ m.cons, ht⟩
  all_goals rw [hl]; cases x <;> first | rfl | exact u.elim
variable (S : Sees V s s')
include S
theorem opened (n : ∀ ct j z, ¬ V (.opens ct j z)) : s'.ledger.Opened = s.ledger.Opened := by
  funext pid b j; simp only [Opened, S.place, S.has _ (n _ _ _)]
theorem tossed (n : ∀ lst j, ¬ V (.point lst j)) : s'.ledger.Tossed C = s.ledger.Tossed C := by
  funext lst; simp only [Tossed, S.listed, S.layout, S.has _ (n _ _)]
theorem released (n : ∀ vw j p, ¬ V (.part vw j p)) : s'.Released C = s.Released C := by
  funext vw p; simp only [Mir.Released, S.scene, S.place, S.tapes, S.has _ (n _ _ _)]
theorem released_up {vw p} (h : s.Released C vw p) : s'.Released C vw p := by
  simp only [Mir.Released, S.scene, S.place, S.tapes] at h ⊢
  obtain ⟨x, e, y, e', c, a, q, u⟩ := h
  exact ⟨x, e, y, e', c, a, q, fun j n => S.up _ (u j n)⟩
theorem made {y} (h : s.Made y) : s'.Made y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Made, S.layout, S.place, S.listed, S.scene] at h ⊢
  all_goals first | exact h | exact let ⟨Y, e, j, e', q⟩ := h; ⟨Y, e, j, e', S.up _ q⟩
theorem waits (lock : ∀ vw j, s.truth.lock vw j ≠ none → s'.truth.lock vw j ≠ none) {y} (h : s.Waits C y) : s'.Waits C y := by
  cases y <;> simp only [Mir.Waits, S.place, S.scene, S.tapes] at h ⊢
  obtain ⟨x, e, y, e', p, a, b, c, d, r, q⟩ := h
  exact ⟨x, e, y, e', p, a, b, c, d, S.released_up r, lock _ _ q⟩
theorem hit_leaf (att : s'.truth.att = s.truth.att) {pid b k i salt v} :
    s'.Hit C (.digest (.leaf pid b k i salt v)) ↔ s.Hit C (.digest (.leaf pid b k i salt v)) := by
  simp only [Mir.Hit, S.layout, S.place, S.proved, att]
theorem hit_sd (sd : s'.truth.sd = s.truth.sd) (n : ∀ ct j z, ¬ V (.opens ct j z)) (n' : ∀ pid b j, ¬ V (.commit pid b j)) {pid b i x} :
    s'.Hit C (.digest (.commit pid b i x)) ↔ s.Hit C (.digest (.commit pid b i x)) := by
  simp only [Mir.Hit, S.layout, S.opened n, sd, S.has _ (n' _ _ _)]
theorem hit_pad (sd : s'.truth.sd = s.truth.sd) (n : ∀ ct j z, ¬ V (.opens ct j z)) (n' : ∀ pid b j, ¬ V (.commit pid b j)) {pid b i x k} :
    s'.Hit C (.pad pid b i x k) ↔ s.Hit C (.pad pid b i x k) := S.hit_sd (C := C) sd n n'
theorem hit_turn (n : ∀ lst j, ¬ V (.point lst j)) {lst x d a} :
    s'.Hit C (.digest (.turn lst x d a)) ↔ s.Hit C (.digest (.turn lst x d a)) := by
  simp only [Mir.Hit, S.layout, S.listed, S.tossed n, S.tapes]
theorem hit_cover (n : ∀ ct j i, ¬ V (.gate ct j i)) {ct j i x} : s'.Hit C (.cover ct j i x) ↔ s.Hit C (.cover ct j i x) := by
  simp only [Mir.Hit, S.place, S.tapes, S.has _ (n _ _ _)]
theorem hit_lock (n : ∀ vw j p, ¬ V (.part vw j p)) {vw i x} : s'.Hit C (.lock vw i x) ↔ s.Hit C (.lock vw i x) := by
  simp only [Mir.Hit, S.place, S.scene, S.tapes, S.released n]
theorem kept (ht : s.truth.Alike s'.truth) : s'.Kept = s.Kept := by
  funext y
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Kept, S.layout, ht.att, S.place, S.twist, ht.cover,
    S.tapes, S.scene, ht.lock]
theorem stored (H : Stored key s L) (ht : s.truth.Alike s'.truth) (hb : s.book.Alike s'.book) (n₁ : ∀ p b k j, ¬ V (.leaf p b k j))
    (n₂ : ∀ p b j, ¬ V (.commit p b j)) (n₃ : ∀ ct j i, V (.gate ct j i) → s.truth.cover ct j i ≠ none) : Stored key s' L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun ct j i m => ?_, fun vw j u e => ?_⟩
  any_goals rw [ht.att]
  any_goals rw [S.layout]
  · simp only [S.has _ (n₁ _ _ _ _)]; exact H.att
  · rw [hb.leaf, S.tapes]; exact H.leaf
  · rw [hb.cm, ht.sd]; simp only [S.has _ (n₂ _ _ _)]; exact H.cm
  · rw [S.twist, ht.sd, ht.pad, hb.padded]; exact H.pad
  · rw [S.place, S.tapes, ht.cover]; exact H.cover
  · rw [ht.cover]; exact (Classical.em _).elim (n₃ ct j i) fun v => H.gate ct j i ((S.has _ v).1 m)
  · rw [S.place, S.scene, S.tapes]; exact (H.lock vw j u (ht.lock ▸ e)).imp_left (S.up _)
end Sees
/-- A claim on all inputs that can be hidden. -/
theorem hit_cases {P : Other Γ → Prop} {y} (h : s.Hit C y) (leaf : ∀ pid b k i x v, P (.digest (.leaf pid b k i x v)))
    (commit : ∀ pid b i x, P (.digest (.commit pid b i x))) (pad : ∀ pid b i x k, P (.pad pid b i x k))
    (turn : ∀ lst x d a, P (.digest (.turn lst x d a))) (cover : ∀ ct j i x, P (.cover ct j i x)) (lock : ∀ vw i x, P (.lock vw i x)) :
    P y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact h.elim | apply_assumption
theorem Sees.hit {V} (S : Sees V s s') (ht : s.truth.Alike s'.truth) (n₁ : ∀ ct j z, ¬ V (.opens ct j z)) (n₂ : ∀ p b j, ¬ V (.commit p b j))
    (n₃ : ∀ lst j, ¬ V (.point lst j)) (n₄ : ∀ ct j i, ¬ V (.gate ct j i)) (n₅ : ∀ vw j p, ¬ V (.part vw j p)) : s'.Hit C = s.Hit C := by
  funext y
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | rfl | apply propext
  exacts [S.hit_leaf ht.att, S.hit_turn n₃, S.hit_sd ht.sd n₁ n₂, S.hit_pad ht.sd n₁ n₂, S.hit_cover n₄, S.hit_lock n₅]

namespace Tabs
variable (T : Tabs g C key s L)
include T
/-- New values in the record and the table, at inputs that are not hidden. -/
theorem grow (G : Agrees g L L') (hl : s'.ledger = s.ledger) (ht : s.truth.Alike s'.truth) (hb : s.book.Alike s'.book)
    (keep : ∀ z a, s.book.table z = some a → s'.book.table z = some a)
    (shown : ∀ z a, s'.book.table z = some a → s.book.table z = some a ∨
      L'.Has z a ∧ ∀ y, z = .other y → ¬ s.Hit C y ∧ (y ∈ s.book.calls ∨ s.Made y))
    (minted : ∀ z a, L'.Has z a → L.Has z a ∨ s'.book.table z = some a) : Tabs g C key s' L' := by
  have S : Sees (fun _ => False) s s' := .of_eq hl ht.tapes
  have hit := S.hit (C := C) ht (by simp) (by simp) (by simp) (by simp) (by simp)
  have calls y (h : y ∈ s.book.calls ∨ s.Made y) : y ∈ s'.book.calls ∨ s'.Made y := h.imp (hb.calls ▸ id) S.made
  exact T.move G ((S.stored T.stored ht hb (by simp) (by simp) (by simp)).mono G.record) keep
    (fun z a e => (shown z a e).imp_right fun q => ⟨q.1, fun y e => ⟨hit ▸ (q.2 y e).1, calls y (q.2 y e).2⟩⟩)
    (fun z a m => (minted z a m).imp_right .inl) (fun _ h => .inl (hit ▸ h)) (fun _ _ h _ _ => .inl (hit ▸ h))
    (fun _ => S.waits (ht.lock ▸ fun _ _ => id)) calls fun _ _ _ h => S.kept ht ▸ h
/-- Calls that mint nothing. -/
theorem plain (p : L.Idle g L') : Tabs g C key s L' := by
  exact T.grow (T.agrees.plain p) rfl (.refl _) (.refl _) (fun _ _ => id) (fun _ _ => .inl) fun _ _ m => .inl (p.has.1 m)
/-- Changes of other entries of the book and of the true game. -/
theorem alike (hl : s'.ledger = s.ledger) (ht : s.truth.Alike s'.truth) (hb : s.book.Alike s'.book)
    (tb : s'.book.table = s.book.table) : Tabs g C key s' L := by
  exact T.grow T.agrees hl ht hb (fun _ _ e => tb ▸ e) (fun _ _ e => .inl (tb ▸ e)) fun _ _ => .inl
/-- A value of the record is set at an input that is not hidden. -/
theorem set {y a} (m : L.Has (.other y) a) (n : ¬ s.Hit C y) (c : y ∈ s.book.calls ∨ s.Made y) :
    Tabs g C key { s with book := { s.book with table := update s.book.table (.other y) (some a) } } L := by
  refine T.grow T.agrees rfl (.refl _) ⟨rfl, rfl, rfl, rfl⟩ (fun z u e => ?_) (fun z u e => ?_) fun _ _ => .inl
  all_goals by_cases q : z = .other y
  · subst q; rw [T.once.single (T.table _ _ e) m]; exact set_self s.book.table _ _
  · exact (set_ne s.book.table q _).trans e
  · subst q; cases (set_self s.book.table _ _).symm.trans e; exact .inr ⟨m, fun _ e => by cases e; exact ⟨n, c⟩⟩
  · exact .inl ((set_ne s.book.table q _).symm.trans e)
/-- A value is minted at a new input that is not hidden, and set. -/
theorem mint_set {z} (new : ∀ a, ¬ L.Has z a) (n : ∀ y, z = .other y → ¬ s.Hit C y ∧ (y ∈ s.book.calls ∨ s.Made y)) :
    Tabs g C key { s with book := { s.book with table := update s.book.table z (some (g z)) } } (⟨.mint z, g z⟩ :: L) := by
  refine T.grow (T.agrees.mint new) rfl (.refl _) ⟨rfl, rfl, rfl, rfl⟩ (fun z' u e => ?_) (fun z' u e => ?_) fun z' u m => ?_
  any_goals by_cases q : z' = z
  · subst q; exact (new u (T.table _ _ e)).elim
  · exact (set_ne s.book.table q _).trans e
  · subst q; cases (set_self s.book.table _ _).symm.trans e; exact .inr ⟨Rec.has_head, n⟩
  · exact .inl ((set_ne s.book.table q _).symm.trans e)
  · subst q; rcases List.mem_cons.1 m with e | e
    · cases e; exact .inr (set_self s.book.table _ _)
    · exact .inl e
  · exact .inl ((List.mem_cons.1 m).resolve_left fun e => q (by cases e; rfl))
/-- A call after which fewer inputs are hidden, with the same book and record. -/
theorem fewer {V} (S : Sees V s s') (ht : s.truth.Alike s'.truth) (hb : s'.book = s.book) (H : Stored key s' L)
    (hit : ∀ y, s'.Hit C y → s.Hit C y) (gone : ∀ y, s.Hit C y → s.Kept y → s'.Hit C y ∨ s'.Waits C y) : Tabs g C key s' L :=
  T.move T.agrees H (fun _ _ e => hb ▸ e) (fun _ _ e => .inl (hb ▸ e)) (fun _ _ => .inl) (fun y h => .inl (hit y h))
    (fun y _ h k _ => (gone y h k).imp_right .inl) (fun _ => S.waits (ht.lock ▸ fun _ _ => id)) (fun _ h => h.imp (hb ▸ id) S.made)
    fun _ _ _ h => S.kept ht ▸ h
theorem on_unread {x a} (u : unread x) (hl : s'.ledger = ⟨x, a⟩ :: s.ledger) (ht : s.truth.Alike s'.truth) (hb : s'.book = s.book) :
    Tabs g C key s' L := by
  have S : Sees unread s s' := .of_cons (by cases x <;> first | trivial | exact u.elim) u hl ht.tapes
  have hit := S.hit (C := C) ht (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ => id) (fun _ _ _ => id) (fun _ _ _ => id)
  exact T.fewer S ht hb (S.stored T.stored ht (.of_eq hb) (fun _ _ _ _ => id) (fun _ _ _ => id) fun _ _ _ h => h.elim)
    (fun _ h => hit ▸ h) fun _ h _ => .inl (hit ▸ h)
theorem on_point {a} (hl : s'.ledger = ⟨.point lst j, a⟩ :: s.ledger) (ht : s'.truth = s.truth) (hb : s'.book = s.book) :
    Tabs g C key s' L := by
  have ht := Truth.Alike.of_eq ht
  have S : Sees (· = .point lst j) s s' := .of_cons (x := .point lst j) trivial rfl hl ht.tapes
  refine T.fewer S ht hb (S.stored T.stored ht (.of_eq hb) (by simp) (by simp) (by simp)) (fun y h => ?_) fun y h k => .inl ?_
  · refine hit_cases h (P := fun y => s'.Hit C y → s.Hit C y) (fun _ _ _ _ _ _ => (S.hit_leaf ht.att).1)
      (fun _ _ _ _ => (S.hit_sd ht.sd (by simp) (by simp)).1) (fun _ _ _ _ _ => (S.hit_pad ht.sd (by simp) (by simp)).1) (fun lst _ _ _ => ?_)
      (fun _ _ _ _ => (S.hit_cover (by simp)).1) (fun _ _ _ => (S.hit_lock (by simp)).1) h
    simp only [Mir.Hit, Tossed, S.listed, S.layout, S.tapes]
    exact And.imp_left fun n ⟨p, Y, j, a, b, c, m⟩ => n ⟨p, Y, j, a, b, c, S.up _ m⟩
  · exact hit_cases h (P := fun y => s.Hit C y → s.Kept y → s'.Hit C y) (fun _ _ _ _ _ _ h _ => (S.hit_leaf ht.att).2 h)
      (fun _ _ _ _ h _ => (S.hit_sd ht.sd (by simp) (by simp)).2 h) (fun _ _ _ _ _ h _ => (S.hit_pad ht.sd (by simp) (by simp)).2 h)
      (fun _ _ _ _ _ k => k.elim) (fun _ _ _ _ h _ => (S.hit_cover (by simp)).2 h) (fun _ _ _ h _ => (S.hit_lock (by simp)).2 h) h k
theorem on_part {p a} (hl : s'.ledger = ⟨.part vw j p, a⟩ :: s.ledger) (ht : s'.truth = s.truth) (hb : s'.book = s.book) :
    Tabs g C key s' L := by
  have ht := Truth.Alike.of_eq ht
  have S : Sees (· = .part vw j p) s s' := .of_cons (x := .part vw j p) trivial rfl hl ht.tapes
  refine T.fewer S ht hb (S.stored T.stored ht (.of_eq hb) (by simp) (by simp) (by simp)) (fun y h => ?_) fun y h k => ?_
  · refine hit_cases h (P := fun y => s'.Hit C y → s.Hit C y) (fun _ _ _ _ _ _ => (S.hit_leaf ht.att).1)
      (fun _ _ _ _ => (S.hit_sd ht.sd (by simp) (by simp)).1) (fun _ _ _ _ _ => (S.hit_pad ht.sd (by simp) (by simp)).1)
      (fun _ _ _ _ => (S.hit_turn (by simp)).1) (fun _ _ _ _ => (S.hit_cover (by simp)).1) (fun _ _ _ => ?_) h
    simp only [Mir.Hit, S.scene, S.place, S.tapes]
    exact fun ⟨x, e, y, e', p, a, b, c, d, n⟩ => ⟨x, e, y, e', p, a, b, c, d, fun r => n (S.released_up r)⟩
  · refine hit_cases h (P := fun y => s.Hit C y → s.Kept y → s'.Hit C y ∨ s'.Waits C y)
      (fun _ _ _ _ _ _ h _ => .inl ((S.hit_leaf ht.att).2 h)) (fun _ _ _ _ h _ => .inl ((S.hit_sd ht.sd (by simp) (by simp)).2 h))
      (fun _ _ _ _ _ h _ => .inl ((S.hit_pad ht.sd (by simp) (by simp)).2 h)) (fun _ _ _ _ _ k => k.elim)
      (fun _ _ _ _ h _ => .inl ((S.hit_cover (by simp)).2 h)) (fun vw _ _ => ?_) h k
    simp only [Mir.Hit, Mir.Waits, Mir.Kept, S.scene, S.place, S.tapes, ht.lock]
    rintro ⟨x, e, y, e', p, a, b, c, d, -⟩ ⟨x', f, y', f', p', a', u⟩
    cases e.symm.trans f; cases e'.symm.trans f'; cases y.2.2.S.injective (a.trans a'.symm)
    by_cases r : s'.Released C vw p
    exacts [.inr ⟨x, e, y, e', p, a, b, c, d, r, u⟩, .inl ⟨x, e, y, e', p, a, b, c, d, r⟩]
theorem on_unproved (hl : s'.ledger = ⟨.prove ct k j, none⟩ :: s.ledger) (ht : s.truth.Alike s'.truth) (hb : s'.book = s.book) :
    Tabs g C key s' L := by
  have S : Sees (· = .prove ct k j) s s' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun y n => ?_, fun y m => hl ▸ m.cons, ht.tapes⟩ <;> rw [hl]
    any_goals rfl
    rw [has_cons, or_iff_right n]
  have hit := S.hit (C := C) ht (by simp) (by simp) (by simp) (by simp) (by simp)
  exact T.fewer S ht hb (S.stored T.stored ht (.of_eq hb) (by simp) (by simp) (by simp)) (fun _ h => hit ▸ h) fun _ h _ => .inl (hit ▸ h)
end Tabs
end Pingo.Game
