import Pingo.Game.Wire.Tables.Moves

/-! # Pingo: the tables when a secret comes to exist -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s s' s₁ s₂ : Mir Γ} {L L' : Rec Γ}
  {pick : Dig → Serial → Serial → Option Challenge} {U : Tapes Γ} {pid ct vw lst : Dig} {b k : Serial} {i j : Place Γ} {Y : Layout Γ}

theorem twist_leaf {l : Ledger Γ} (law : Legal C l) (h : l.twist pid b k j ≠ none) : l.Has (.leaf pid b k j) := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨-, c, Y, e, -, -, -, lt⟩ := law.backed (twist_mem e)
  obtain ⟨_, e', -, -, -, u⟩ := law.backed c
  cases e.symm.trans e'; exact u k lt
theorem proved_twist {l : Ledger Γ} (law : Legal C l) {y} (hp : l.place ct = some (pid, b, Y)) (h : l.proved ct j = some (k, y)) :
    l.twist pid b k j ≠ none := by
  obtain ⟨-, _, e, u, -⟩ := law.backed ⟨_, proved_mem h⟩
  cases hp.symm.trans e
  obtain ⟨⟨c, o⟩, e⟩ := Option.ne_none_iff_exists'.1 u
  obtain ⟨-, -, -, w, e, -⟩ := law.backed ⟨_, scored_mem e⟩
  simp [Option.mem_def.1 e]
section Up
variable {x : Inner Γ} {a : x.Ans} (ok : s.ledger.Allows C U pick x) (hl : s'.ledger = ⟨x, a⟩ :: s.ledger)
include ok hl
theorem made_up {y} (h : s.Made y) : s'.Made y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Made, hl] at h ⊢
  all_goals first
    | exact let ⟨Y, e, j, e', q⟩ := h; ⟨Y, ok.layout e, j, e', q.cons⟩
    | exact ne_none_of (fun _ => ok.listed) h
    | exact ne_none_of (fun _ => ok.place) h
    | exact ne_none_of (fun _ => ok.scene) h
theorem released_up (ht : s'.truth.tapes = s.truth.tapes) {p} (h : s.Released C vw p) : s'.Released C vw p := by
  simp only [Mir.Released, hl, ht] at h ⊢
  obtain ⟨x, e, y, e', c, a, q, u⟩ := h
  exact ⟨x, ok.scene e, y, ok.place e', c, a, q, fun j n => (u j n).cons⟩
theorem waits_up (ht : s.truth.Alike s'.truth) {y} (h : s.Waits C y) : s'.Waits C y := by
  cases y <;> simp only [Mir.Waits, hl, ht.tapes, ht.lock] at h ⊢
  obtain ⟨x, e, y, e', p, a, b, c, d, r, q⟩ := h
  exact ⟨x, ok.scene e, y, ok.place e', p, a, b, c, d, released_up ok hl ht.tapes r, q⟩
theorem kept_up (ht : s.truth.Alike s'.truth) {y} (h : s.Kept y) : s'.Kept y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Kept, hl, ht.tapes, ht.att, ht.cover, ht.lock] at h ⊢
  · exact let ⟨Y, e, q⟩ := h; ⟨Y, ok.layout e, q⟩
  · exact let ⟨Y, e, j, e', q⟩ := h; ⟨Y, ok.layout e, j, e', ne_none_of (fun _ => ok.twist) q⟩
  · exact let ⟨Y, e, q⟩ := h; ⟨Y, ok.place e, q⟩
  · exact let ⟨x, e, y, e', q⟩ := h; ⟨x, ok.scene e, y, ok.place e', q⟩
theorem stored_up (ht : s.truth.Alike s'.truth) (hb : s.book.Alike s'.book) (H : Stored key s L)
    (n : (∃ a b, x = .list a b) ∨ (∃ a b c, x = .content a b c) ∨ (∃ a b, x = .view a b) ∨ ∃ a b c, x = .prove a b c) : Stored key s' L := by
  have lay : s'.ledger.layout = s.ledger.layout := by rw [hl]; rcases n with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have tw : s'.ledger.twist = s.ledger.twist := by rw [hl]; rcases n with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have has y (e : y ≠ x) : s'.ledger.Has y ↔ s.ledger.Has y := by rw [hl, has_cons, or_iff_right e]
  have n₁ p b k j := has (.leaf p b k j) (by rintro rfl; simp at n)
  have n₂ p b j := has (.commit p b j) (by rintro rfl; simp at n)
  have n₃ c j i := has (.gate c j i) (by rintro rfl; simp at n)
  refine ⟨?_, ?_, ?_, ?_, fun ct j i u e => ?_, ?_, fun vw j u e => ?_⟩
  · rw [ht.att]; simp only [n₁]; exact H.att
  · rw [lay, hb.leaf, ht.att, ht.tapes]; exact H.leaf
  · rw [lay, hb.cm, ht.sd]; simp only [n₂]; exact H.cm
  · rw [lay, hb.padded, tw, ht.sd, ht.pad, ht.att]; exact H.pad
  · rw [ht.tapes]; exact let ⟨y, p, q⟩ := H.cover _ _ _ u (ht.cover ▸ e); ⟨y, hl ▸ ok.place p, q⟩
  · rw [ht.cover]; simp only [n₃]; exact H.gate
  · rw [ht.tapes]
    exact let ⟨m, x, p, y, p', q⟩ := H.lock _ _ u (ht.lock ▸ e); ⟨hl ▸ m.cons, x, hl ▸ ok.scene p, y, hl ▸ ok.place p', q⟩
end Up
theorem made_of_waits {y} (h : s.Waits C y) : s.Made y := by
  cases y <;> first | exact h.elim | exact let ⟨_, e, _⟩ := h; by simp [Mir.Made, Option.mem_def.1 e]

namespace Tabs
variable (T : Tabs g C key s L)
include T
theorem made_of_hit {y} (h : s.Hit C y) : s.Made y := by
  refine hit_cases h (P := fun y => s.Hit C y → s.Made y) (fun pid b k _ _ _ ⟨Y, e, j, e', ⟨a, m, _⟩, _⟩ => ⟨Y, e, j, e',
    (T.att pid b k j).1 (by simp [Option.mem_def.1 m])⟩) (fun _ _ _ _ ⟨Y, e, j, e', m, _⟩ => ⟨Y, e, j, e', m⟩)
    (fun _ _ _ _ _ ⟨Y, e, j, e', m, _⟩ => ⟨Y, e, j, e', m⟩) (fun _ _ _ _ ⟨_, _, e, _⟩ n => ?_) (fun _ _ _ _ ⟨_, e, _⟩ n => ?_)
    (fun _ _ _ ⟨_, e, _⟩ n => ?_) h
  all_goals simp [n] at e
/-- An input whose secret is new, and whose guess would have raised the flag, was not called. -/
theorem uncalled {P} (R : Retried C P s₁ s₂) (hb : s₁.book = s.book) {y} (p : P y) (n : ¬ s.Made y) (f : s₁.Flags C y) :
    s.book.table (.other y) = none ∧ ∀ a, ¬ L.Has (.other y) a :=
  have e : s.book.table (.other y) = none := by_contra fun e => (T.calls y e).elim (fun m => R.missed y (hb ▸ m) p f) n
  ⟨e, T.unminted e fun _ q => by cases q; exact ⟨fun h => n (T.made_of_hit h), fun h => n (made_of_waits h)⟩⟩
/-- **The rule for a new secret.** -/
theorem retried {P} {s₃ : Mir Γ} (R : Retried C P s₁ s₂) (hb : s₁.book = s.book) (G : Agrees g L L') (H : Stored key s₃ L')
    (hl : s₃.ledger = s₂.ledger) (ht : s₃.truth = s₂.truth) (tb : s₃.book.table = s₂.book.table) (cl : s₃.book.calls = s₂.book.calls)
    (hit : ∀ y, s₁.Hit C y → s.Hit C y ∨ P y ∧ ¬ s.Made y ∧ s₁.Flags C y) (up : ∀ y, s.Hit C y → s₁.Hit C y)
    (waits : ∀ y, s.Waits C y → s₁.Waits C y) (made : ∀ y, s.Made y ∨ P y → s₁.Made y) (kept : ∀ y, s.Hit C y → s.Kept y → s₁.Kept y)
    (minted : ∀ z a, L'.Has z a → L.Has z a ∨ ∃ y, z = .other y ∧ s₁.Hit C y ∧ s₁.Kept y) : Tabs g C key s₃ L' := by
  have q := R.quiet L
  obtain ⟨B, l, f, t⟩ := s₃
  dsimp only at hl ht tb cl; subst hl ht
  have e₁ : Mir.Hit C ⟨B, s₂.ledger, f, s₂.truth⟩ = s₁.Hit C := q.hit
  have e₂ : Mir.Waits C ⟨B, s₂.ledger, f, s₂.truth⟩ = s₁.Waits C := q.waits
  have e₃ : Mir.Made ⟨B, s₂.ledger, f, s₂.truth⟩ = s₁.Made := q.made
  have e₄ : Mir.Kept ⟨B, s₂.ledger, f, s₂.truth⟩ = s₁.Kept := q.kept
  have tb : B.table = s.book.table := by rw [tb, R.book, hb]
  refine T.move G H (fun _ _ e => tb ▸ e) (fun _ _ e => .inl (tb ▸ e)) (fun z a m => ?_) (fun y h => ?_) (fun y _ h _ _ => .inl (e₁ ▸ up y h))
    (fun y h => e₂ ▸ waits y h) (fun y h => ?_) fun y h _ k => e₄ ▸ kept y h k
  · rw [e₁, e₄]; exact (minted z a m).imp_right .inr
  · exact (hit y (e₁ ▸ h)).imp_right fun ⟨p, n, f⟩ => T.uncalled R hb p n f
  · rw [e₃]
    by_cases p : P y
    · exact .inr (made y (.inr p))
    · exact h.imp (fun m => by rw [cl, R.book, hb]; exact List.mem_filter.2 ⟨m, by simp [p]⟩) fun m => made y (.inl m)
theorem on_list (law : Legal C s.ledger) (ok : s.ledger.Allows C U pick (.list lst pid)) (hl : s₁.ledger = ⟨.list lst pid, ()⟩ :: s.ledger)
    (ht : s₁.truth = s.truth) (hb : s₁.book = s.book) (R : Retried C (onTurn lst) s₁ s₂) : Tabs g C key s₂ L := by
  have hit y (n : ¬ onTurn lst y) : s₁.Hit C y ↔ s.Hit C y := by
    rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _
    case digest.turn => simp [Mir.Hit, Tossed, hl, ht, Ne.symm n]
    all_goals simp [Mir.Hit, Opened, Mir.Released, hl, ht]
  have no y (p : onTurn lst y) : ¬ s.Made y ∧ s₁.Made y ∧ (s₁.Hit C y → s₁.Flags C y) := by
    rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact p.elim | cases p
    exact ⟨fun m => m ok.1, by simp [Mir.Made, hl], id⟩
  refine T.retried R hb T.agrees ((R.quiet L).stored (stored_up ok hl (.of_eq ht) (.of_eq hb) T.stored (by simp))) rfl rfl rfl rfl (fun y h => ?_)
    (fun y h => (hit y fun p => (no y p).1 (T.made_of_hit h)).2 h) (fun _ => waits_up ok hl (.of_eq ht))
    (fun y h => h.elim (made_up ok hl) fun p => (no y p).2.1) (fun _ _ => kept_up ok hl (.of_eq ht)) fun _ _ => .inl
  by_cases p : onTurn lst y
  exacts [.inr ⟨p, (no y p).1, (no y p).2.2 h⟩, .inl ((hit y p).1 h)]
theorem on_content (law : Legal C s.ledger) (ok : s.ledger.Allows C U pick (.content ct pid b))
    (hl : s₁.ledger = ⟨.content ct pid b, ()⟩ :: s.ledger) (ht : s₁.truth = s.truth) (hb : s₁.book = s.book)
    (R : Retried C (onCover ct) s₁ s₂) : Tabs g C key s₂ L := by
  have same {c} (n : c ≠ ct) : s₁.ledger.place c = s.ledger.place c := by simp [hl, n.symm]
  have old {c} (n : s.ledger.place c ≠ none) : s₁.ledger.place c = s.ledger.place c := same fun e => n (e ▸ ok.1)
  have sc {v x} (e : s.ledger.scene v = some x) : s₁.ledger.place x.ct = s.ledger.place x.ct :=
    let ⟨_, _, p, _⟩ := law.backed (scene_mem e); old (by simp [Option.mem_def.1 p])
  have scene : s₁.ledger.scene = s.ledger.scene := by rw [hl]; rfl
  have rel {v p} : s₁.Released C v p ↔ s.Released C v p := by
    simp only [Mir.Released, scene, ht]
    refine exists_congr fun x => and_congr_right fun e => ?_
    rw [sc e]; simp [hl]
  have op {p b j} : s₁.ledger.Opened p b j ↔ s.ledger.Opened p b j := by simp [hl, ok.opened_iff law]
  have hit y (n : ¬ onCover ct y) : s₁.Hit C y ↔ s.Hit C y := by
    rcases y with (_ | ⟨p, b, k, i, x, v⟩ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _
    case digest.leaf =>
      have this (Y : Layout Γ) (j : Place Γ) : (∃ c y, s₁.ledger.place c = some (p, b, Y) ∧ s₁.ledger.proved c j = some (k, y)) ↔
          ∃ c y, s.ledger.place c = some (p, b, Y) ∧ s.ledger.proved c j = some (k, y) := by
        rw [show s₁.ledger.proved = s.ledger.proved by rw [hl]; rfl]
        refine exists₂_congr fun c y => and_congr_left fun e => ?_
        obtain ⟨-, _, q, -⟩ := law.backed ⟨_, proved_mem e⟩
        rw [old (by simp [Option.mem_def.1 q])]
      simp only [Mir.Hit, this, ht]; simp [hl]
    case digest.commit | pad => simp only [Mir.Hit, op, ht]; simp [hl]
    case cover => simp only [Mir.Hit, same n, ht]; simp [hl]
    case lock =>
      simp only [Mir.Hit, rel, scene, ht]
      exact exists_congr fun x => and_congr_right fun e => by rw [sc e]
    all_goals simp [Mir.Hit, Tossed, hl, ht]
  have no y (p : onCover ct y) : ¬ s.Made y ∧ s₁.Made y ∧ (s₁.Hit C y → s₁.Flags C y) := by
    cases y <;> first | exact p.elim | cases p
    obtain ⟨n, Y, e, -⟩ := ok
    exact ⟨fun m => m n, by simp [Mir.Made, hl, Option.mem_def.1 e], id⟩
  refine T.retried R hb T.agrees ((R.quiet L).stored (stored_up ok hl (.of_eq ht) (.of_eq hb) T.stored (by simp))) rfl rfl rfl rfl (fun y h => ?_)
    (fun y h => (hit y fun p => (no y p).1 (T.made_of_hit h)).2 h) (fun _ => waits_up ok hl (.of_eq ht))
    (fun y h => h.elim (made_up ok hl) fun p => (no y p).2.1) (fun _ _ => kept_up ok hl (.of_eq ht)) fun _ _ => .inl
  by_cases p : onCover ct y
  exacts [.inr ⟨p, (no y p).1, (no y p).2.2 h⟩, .inl ((hit y p).1 h)]
theorem on_view {x} (law : Legal C s.ledger) (ok : s.ledger.Allows C U pick (.view vw x)) (hl : s₁.ledger = ⟨.view vw x, ()⟩ :: s.ledger)
    (ht : s₁.truth = s.truth) (hb : s₁.book = s.book) (R : Retried C (onLock vw) s₁ s₂) : Tabs g C key s₂ L := by
  have hit y (n : ¬ onLock vw y) : s₁.Hit C y ↔ s.Hit C y := by
    rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _
    case lock => simp [Mir.Hit, Mir.Released, hl, ht, Ne.symm n]
    all_goals simp [Mir.Hit, Opened, Tossed, hl, ht]
  have no y (p : onLock vw y) : ¬ s.Made y ∧ s₁.Made y ∧ (s₁.Hit C y → s₁.Flags C y) := by
    cases y <;> first | exact p.elim | cases p
    exact ⟨fun m => m ok.1, by simp [Mir.Made, hl], id⟩
  refine T.retried R hb T.agrees ((R.quiet L).stored (stored_up ok hl (.of_eq ht) (.of_eq hb) T.stored (by simp))) rfl rfl rfl rfl (fun y h => ?_)
    (fun y h => (hit y fun p => (no y p).1 (T.made_of_hit h)).2 h) (fun _ => waits_up ok hl (.of_eq ht))
    (fun y h => h.elim (made_up ok hl) fun p => (no y p).2.1) (fun _ _ => kept_up ok hl (.of_eq ht)) fun _ _ => .inl
  by_cases p : onLock vw y
  exacts [.inr ⟨p, (no y p).1, (no y p).2.2 h⟩, .inl ((hit y p).1 h)]
theorem on_leaf {a z} (law : Legal C s.ledger) (ok : s.ledger.Allows C U pick (.leaf pid b k j)) (hY : s.ledger.layout pid = some Y)
    (hl : s₁.ledger = ⟨.leaf pid b k j, ()⟩ :: s.ledger) (ht : s₁.truth = s.truth.put pid b k j a) (hb : s₁.book = s.book)
    (R : Retried C (onLeaf pid b k (Y.S j)) s₁ s₂)
    (hz : z = Point.leaf pid b k (Y.S j) a.salt (maskedLeaf s.truth.tapes Y pid b j a)) :
    Tabs g C key { s₂ with book := { s₂.book with leaf := (fun p b' k' l =>
      if (p, b', k', l) = (pid, b, k, j) then g (.other (.digest z)) else s₂.book.leaf p b' k' l) } }
      (⟨.mint (.other (.digest z)), g _⟩ :: L) := by
  have S : Sees (· = .leaf pid b k j) s s₁ := .of_cons (x := .leaf pid b k j) trivial rfl hl (by rw [ht]; rfl)
  have q := R.quiet L
  have self : s₁.truth.att pid b k j = some a := by simp [ht, Truth.put]
  have other {p b' k' j'} (n : (p, b', k', j') ≠ (pid, b, k, j)) : s₁.truth.att p b' k' j' = s.truth.att p b' k' j' := by
    rw [ht]; exact if_neg n
  have far {p b' k' j'} (m : s.ledger.Has (.leaf p b' k' j')) : (p, b', k', j') ≠ (pid, b, k, j) := fun e => by cases e; exact ok.1 m
  have old {p b' k' j' u} (m : s.truth.att p b' k' j' = some u) : s₁.truth.att p b' k' j' = some u :=
    (other (far ((T.att ..).1 (by simp [m])))).trans m
  have sd : s₁.truth.sd = s.truth.sd := by rw [ht]; rfl
  have lock : s₁.truth.lock = s.truth.lock := by rw [ht]; rfl
  have cover : s₁.truth.cover = s.truth.cover := by rw [ht]; rfl
  have pad : s₁.truth.pad = s.truth.pad := by rw [ht]; rfl
  have unmade (x v) : ¬ s.Made (.digest (.leaf pid b k (Y.S j) x v)) := fun ⟨_, e, _, e', m⟩ => by
    cases hY.symm.trans e; cases Y.S.injective e'; exact ok.1 m
  have hit : s₁.Hit C (.digest z) := hz ▸ ⟨Y, S.layout ▸ hY, j, rfl, ⟨a, self, rfl⟩, fun ⟨c, y, e, e'⟩ =>
    ok.1 (twist_leaf law (proved_twist law (S.place ▸ e) (S.proved ▸ e')))⟩
  have new := (T.uncalled R hb (y := .digest z) (hz ▸ rfl) (hz ▸ unmade _ _) (by subst hz; exact hit)).2
  have G := T.agrees.mint new
  refine T.retried R hb G ?_ rfl rfl rfl rfl (fun y h => ?_) (fun y h => ?_) (fun _ => S.waits (lock ▸ fun _ _ => id)) (fun y h => ?_)
    (fun y h => ?_) fun z' u m => ?_
  · have H := T.stored.mono G.record
    have bk : s₂.book.leaf = s.book.leaf ∧ s₂.book.cm = s.book.cm ∧ s₂.book.padded = s.book.padded := by rw [R.book, hb]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨fun p b' k' j' => ?_, fun p b' k' j' Y' e u m => ?_, ?_, fun p b' k' j' Y' e t => ?_, ?_, ?_, fun vw j u e => ?_⟩ <;> dsimp only at *
    · rw [q.att, q.has' _ id, hl, has_cons]
      by_cases c : (p, b', k', j') = (pid, b, k, j)
      · cases c; simp [self]
      · rw [other c, H.att, or_iff_right fun e => c (by cases e; rfl)]
    · rw [q.layout, S.layout] at e; rw [q.att] at m; rw [q.tapes, S.tapes]
      by_cases c : (p, b', k', j') = (pid, b, k, j)
      · cases c; cases hY.symm.trans e; cases self.symm.trans m; subst hz
        exact (congrArg (Rec.Gave _ _) (if_pos rfl)).mpr Rec.has_head
      · refine (congrArg (Rec.Gave _ _) (if_neg c)).mpr ?_
        rw [bk.1]; exact H.leaf _ _ _ _ _ e u (other c ▸ m)
    · rw [q.layout, S.layout, q.sd, sd, bk.2.1]; simp only [q.has' (.commit ..) id, S.has (.commit ..) (by simp)]; exact H.cm
    · rw [q.layout, S.layout] at e; rw [q.twist, S.twist] at t
      rw [q.sd, sd, q.pad, pad, q.att, other (far (twist_leaf law t)), bk.2.2]; exact H.pad _ _ _ _ _ e t
    · rw [q.place, S.place, q.tapes, S.tapes, q.cover, cover]; exact H.cover
    · rw [q.cover, cover]; simp only [q.has' (.gate ..) id, S.has (.gate ..) (by simp)]; exact H.gate
    · rw [q.place, S.place, q.tapes, S.tapes, q.scene, S.scene, q.has' _ id, S.has _ (by simp)]
      exact H.lock _ _ _ (lock ▸ q.lock ▸ e)
  · refine hit_cases h (P := fun y => s₁.Hit C y → s.Hit C y ∨ onLeaf pid b k (Y.S j) y ∧ ¬ s.Made y ∧ s₁.Flags C y) (fun p b' k' i x v h => ?_)
      (fun _ _ _ _ h => .inl ((S.hit_sd sd (by simp) (by simp)).1 h)) (fun _ _ _ _ _ h => .inl ((S.hit_pad sd (by simp) (by simp)).1 h))
      (fun _ _ _ _ h => .inl ((S.hit_turn (by simp)).1 h)) (fun _ _ _ _ h => .inl ((S.hit_cover (by simp)).1 h))
      (fun _ _ _ h => .inl ((S.hit_lock (by simp)).1 h)) h
    obtain ⟨Y', e, j', rfl, u, n⟩ := id h
    rw [S.layout] at e; rw [S.place, S.proved] at n
    by_cases c : (p, b', k', j') = (pid, b, k, j)
    · cases c; cases hY.symm.trans e; exact .inr ⟨rfl, unmade _ _, h⟩
    · exact .inl ⟨Y', e, j', rfl, other c ▸ u, n⟩
  · refine hit_cases h (P := fun y => s.Hit C y → s₁.Hit C y) (fun p b' k' i x v ⟨Y', e, j', e', ⟨u, m, e''⟩, n⟩ => ?_)
      (fun _ _ _ _ => (S.hit_sd sd (by simp) (by simp)).2) (fun _ _ _ _ _ => (S.hit_pad sd (by simp) (by simp)).2)
      (fun _ _ _ _ => (S.hit_turn (by simp)).2) (fun _ _ _ _ => (S.hit_cover (by simp)).2) (fun _ _ _ => (S.hit_lock (by simp)).2) h
    exact ⟨Y', S.layout ▸ e, j', e', ⟨u, old m, e''⟩, S.place ▸ S.proved ▸ n⟩
  · refine h.elim S.made fun p => ?_
    rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact p.elim | cases p
    exact ⟨Y, S.layout ▸ hY, j, rfl, hl ▸ has_cons.2 (.inl rfl)⟩
  · rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;>
      simp only [Mir.Kept, S.layout, S.place, S.scene, S.twist, S.tapes, cover, lock, imp_self]
    exact fun ⟨Y', e, j', e', u, m, v⟩ => ⟨Y', e, j', e', u, old m, v⟩
  · refine (List.mem_cons.1 m).symm.imp_right fun e => ?_
    cases e; subst hz
    exact ⟨_, rfl, hit, Y, S.layout ▸ hY, j, rfl, a, self, by rw [S.tapes]⟩
end Tabs
end Pingo.Game
