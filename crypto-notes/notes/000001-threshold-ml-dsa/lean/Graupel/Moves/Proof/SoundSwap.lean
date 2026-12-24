import Graupel.Moves.Proof.SoundRead
/-! # A change at one place of one run -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

theorem put_self {β : Type} (f : ℕ → Number → β) (r k v) : put f r k v r k = v := by simp [put]
theorem put_ne {β : Type} (f : ℕ → Number → β) {r k r' k'} (v) (n : (r', k') ≠ (r, k)) : put f r k v r' k' = f r' k' := by
  unfold put
  by_cases e : r' = r
  · subst e; rw [update_self, update_of_ne fun e => n (by rw [e])]
  · rw [update_of_ne e]
theorem put_at {β : Type} (f : Seat L → ℕ → Number → β) {k s' r' k'} (v) (n : (s', r', k') ≠ (s, r, k)) :
    update f s (put (f s) r k v) s' r' k' = f s' r' k' := by
  by_cases e : s' = s
  · subst e; rw [update_self, put_ne _ _ fun e => n (by rw [e])]
  · rw [update_of_ne e]
/-- Only the place k of run r of s changes, with the capsule c in its entry, and marks are added. -/
structure Swap (s : Seat L) (r : ℕ) (k : Number) (c : Entry L kem.CT → Option (kem.CT × Key)) (w w' : World E L kem) : Prop where
  (tr : w'.tr = w.tr) (l : w.l <:+ w'.l) (log : w'.v.log = w.v.log) (fallen : w'.v.fallen = w.v.fallen) (origin : w'.v.origin = w.v.origin)
  (inner : w'.v.inner = w.v.inner) (hk : ∀ s', (w'.v.ring s').hk = (w.v.ring s').hk) (held : ∀ s', (w'.v.ring s').held = (w.v.ring s').held)
  away : ∀ s' r' k', (s', r', k') ≠ (s, r, k) → (w'.v.ring s').sent r' k' = (w.v.ring s').sent r' k' ∧
    (w'.v.ring s').made r' k' = (w.v.ring s').made r' k' ∧ w'.v.dest s' r' k' = w.v.dest s' r' k' ∧ w'.v.link s' r' k' = w.v.link s' r' k'
  g : w'.g = w.edit s r (Option.map fun y => { y with cap := update y.cap k (c y) })
  le : ∀ y, ∀ z ∈ y.cap k, c y = some z
namespace Swap
variable {k : Number} {c : Entry L kem.CT → Option (kem.CT × Key)} (h : Swap s r k c w w')
include h
theorem grows : Grows w w' :=
  ⟨h.l, h.tr ▸ List.Subset.refl _, by rw [h.tr], h.log ▸ List.Subset.refl _, by rw [h.fallen], h.hk⟩
theorem entry (y : Entry L kem.CT) : y.Le { y with cap := update y.cap k (c y) } :=
  ⟨rfl, rfl, rfl, fun j z a => by
    by_cases e : j = k
    · subst e; simpa using h.le y z a
    · simpa [update_of_ne e] using a, fun _ => id, fun _ => id, id⟩
theorem here {y} (a : w.g s r = some y) : w'.g s r = some { y with cap := update y.cap k (c y) } := by rw [h.g, edit_same, a]; rfl
/-- An entry after the change, from the entry before it. -/
theorem back {s' r' y'} (a : y' ∈ w'.g s' r') : ∃ y ∈ w.g s' r', y.Le y' ∧
    (((s', r') ≠ (s, r) ∧ y' = y) ∨ (s', r') = (s, r) ∧ y' = { y with cap := update y.cap k (c y) }) := by
  by_cases e : (s', r') = (s, r)
  · cases e
    rw [h.g, edit_same] at a
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 a
    exact ⟨y, hy, h.entry y, .inr ⟨rfl, rfl⟩⟩
  · rw [h.g, edit_ne _ _ e] at a; exact ⟨y', a, .refl _, .inl ⟨e, rfl⟩⟩
/-- An entry before the change, after it. -/
theorem forth {s' r' y} (a : y ∈ w.g s' r') : ∃ y' ∈ w'.g s' r', y.Le y' ∧ ∀ k', (s', r', k') ≠ (s, r, k) → y'.cap k' = y.cap k' := by
  by_cases e : (s', r') = (s, r)
  · cases e; exact ⟨_, h.here a, h.entry y, fun k' n => update_of_ne (fun e => n (by rw [e])) ..⟩
  · exact ⟨y, by rw [h.g, edit_ne _ _ e]; exact a, .refl _, fun _ _ => rfl⟩
theorem to_le (n : w.v.link s r k = none) : Le w w' where
  toGrows := h.grows
  keeps s' _ _ := ⟨by rw [h.origin], h.held s'⟩
  link s' r' k' x a := by
    have := h.away s' r' k' (by rintro ⟨⟩; simp [n] at a)
    exact ⟨this.2.2.2 ▸ a, this.2.1⟩
  g s' r' y a := (h.forth a).imp fun _ b => ⟨b.1, b.2.1⟩
theorem even (n : Fine C w → w.v.link s r k = none) : Even C s r w w' where
  toGrows := h.grows
  still := h.fallen
  apart s' r' e := by
    have a k' := h.away s' r' k' fun x => e (by cases x; rfl)
    exact ⟨by rw [h.g, edit_ne _ _ e], funext fun k' => (a k').1, funext fun k' => (a k').2.2.1, funext fun k' => (a k').2.2.2⟩
  others s' _ := ⟨by rw [h.origin], h.held s'⟩
  le f := h.to_le (n (f.anti h.grows))
  origin := by rw [h.origin]
  held := h.held s
  inner := h.inner
theorem only : Only s r k w w' := fun k' n =>
  have a := h.away s r k' fun x => n (by cases x; rfl); ⟨a.1, a.2.2.1, a.2.2.2⟩
/-- The invariant after the change, from what holds at the changed place. -/
theorem base (b : Base C w) (n : w.v.link s r k = none) {y} (hy : w.g s r = some y) (new : ∀ e ∈ w'.l, e ∈ w.l ∨ Fits C w' e)
    (cap : ∀ z ∈ c y, y.cap k = some z ∨ y.o.q.Keyed y.o.me k ∧ .wrapped z.1 z.2 s (y.o.q.seat k) true ∈ w.v.log ∧
      ∀ s' r' k', ∀ y' ∈ w.g s' r', ∀ z' ∈ y'.cap k', z'.1 ≠ z.1)
    (sent : ∀ z ∈ (w'.v.ring s).sent r k, .aimed s r y.o.me k y.tid (y.o.q.seat k) ∈ w'.l ∧ ((w'.v.dest s r k).isSome → c y = some z))
    (dest : ∀ d ∈ w'.v.dest s r k, d = y.o.q.seat k)
    (link : ∀ x ∈ w'.v.link s r k, (∃ z ∈ c y, ∃ got, x = named y.tid y.o.me k z.1 got s (y.o.q.seat k) ∧ Linked C w' s r k y z got) ∧
      ∀ s' r' k', w.v.link s' r' k' = some x → (w'.v.ring s).made r k = (w.v.ring s').made r' k') : Base C w' := by
  have m := h.to_le n
  have old {s' r' k' y' z} (a : y' ∈ w'.g s' r') (hz : z ∈ y'.cap k') :
      (∃ y₀ ∈ w.g s' r', z ∈ y₀.cap k') ∨ (s', r', k') = (s, r, k) ∧ z ∈ c y ∧ y.cap k ≠ some z := by
    obtain ⟨y₀, a₀, -, ⟨-, rfl⟩ | ⟨⟨⟩, rfl⟩⟩ := h.back a
    · exact .inl ⟨_, a₀, hz⟩
    · obtain rfl : y = y₀ := Option.some.inj (hy.symm.trans a₀)
      by_cases e : k' = k
      · subst e
        by_cases e : y.cap k' = some z
        exacts [.inl ⟨y, a₀, e⟩, .inr ⟨rfl, by simpa using hz, e⟩]
      · exact .inl ⟨y, a₀, by simpa [update_of_ne e] using hz⟩
  refine ⟨m.hashed b.top, fun e a => (new e a).elim (fun a => (b.marks e a).mono m) id, fun s' r' y' a => ?_,
    fun s₁ r₁ s₂ r₂ y₁ a₁ y₂ a₂ e => ?_, fun s₁ r₁ k₁ s₂ r₂ k₂ y₁ a₁ y₂ a₂ z₁ c₁ z₂ c₂ e => ?_, fun s' r' k' z a => ?_,
    fun s' r' k' d a => ?_, fun s' r' k' x a => ?_, fun s₁ r₁ k₁ s₂ r₂ k₂ x a₁ a₂ => ?_, fun s' o a => ?_, fun p i j o ne a a' => ?_⟩
  · obtain ⟨y₀, a₀, -, ⟨-, rfl⟩ | ⟨⟨⟩, rfl⟩⟩ := h.back a
    · exact (b.runs _ _ _ a₀).mono m
    · obtain rfl : y = y₀ := Option.some.inj (hy.symm.trans a₀)
      have u := (b.runs _ _ _ a₀).mono m
      refine ⟨u.names, u.admits, u.seat, u.part, u.keeps, u.drew, u.own, fun k' z hz => ?_, u.rid, u.view⟩
      rcases old a hz with ⟨y₁, a₁, hz⟩ | ⟨⟨⟩, hz, ne⟩
      · obtain rfl : y = y₁ := Option.some.inj (hy.symm.trans a₁)
        exact u.cap k' z hz
      · exact (cap z hz).elim (absurd · ne) fun x => ⟨x.1, m.log x.2.1⟩
  · obtain ⟨x₁, b₁, l₁, -⟩ := h.back a₁; obtain ⟨x₂, b₂, l₂, -⟩ := h.back a₂
    exact b.nonces _ _ _ _ _ b₁ _ b₂ (by rw [← l₁.nonce, ← l₂.nonce, e])
  · rcases old a₁ c₁ with ⟨x₁, b₁, d₁⟩ | ⟨⟨⟩, d₁, n₁⟩ <;> rcases old a₂ c₂ with ⟨x₂, b₂, d₂⟩ | ⟨⟨⟩, d₂, n₂⟩
    · exact b.caps _ _ _ _ _ _ _ b₁ _ b₂ _ d₁ _ d₂ e
    · exact absurd e (((cap _ d₂).resolve_left n₂).2.2 _ _ _ _ b₁ _ d₁)
    · exact absurd e.symm (((cap _ d₁).resolve_left n₁).2.2 _ _ _ _ b₂ _ d₂)
    · exact ⟨rfl, rfl, rfl⟩
  · by_cases e : (s', r', k') = (s, r, k)
    · cases e; exact ⟨_, h.here hy, (sent z a).1, fun d => by simpa using (sent z a).2 d⟩
    · have x := h.away _ _ _ e
      obtain ⟨y₀, a₀, u, v⟩ := b.sent s' r' k' z (x.1 ▸ a)
      obtain ⟨y', a', le, same⟩ := h.forth a₀
      exact ⟨y', a', by rw [le.o, le.tid]; exact h.l.subset u, fun d => by rw [same _ e]; exact v (x.2.2.1 ▸ d)⟩
  · by_cases e : (s', r', k') = (s, r, k)
    · cases e; exact ⟨_, h.here hy, dest d a⟩
    · obtain ⟨y₀, a₀, u⟩ := b.dest s' r' k' d ((h.away _ _ _ e).2.2.1 ▸ a)
      obtain ⟨y', a', le, -⟩ := h.forth a₀
      exact ⟨y', a', by rw [le.o]; exact u⟩
  · by_cases e : (s', r', k') = (s, r, k)
    · cases e
      obtain ⟨z, hz, got, u, v⟩ := (link x a).1
      exact ⟨_, h.here hy, z, by simpa using hz, got, u, v⟩
    · rw [(h.away _ _ _ e).2.2.2] at a
      obtain ⟨y₀, a₀, z, hz, got, u, v⟩ := b.link s' r' k' x a
      obtain ⟨y', a', le, -⟩ := h.forth a₀
      exact ⟨y', a', z, le.cap _ _ hz, got, by rw [le.o, le.tid]; exact u, v.mono m (Option.isSome_of_mem a) le⟩
  · by_cases e₁ : (s₁, r₁, k₁) = (s, r, k) <;> by_cases e₂ : (s₂, r₂, k₂) = (s, r, k)
    · cases e₁; cases e₂; rfl
    · cases e₁; have x₂ := h.away _ _ _ e₂
      rw [x₂.2.1]; exact (link x a₁).2 _ _ _ (x₂.2.2.2 ▸ a₂)
    · cases e₂; have x₁ := h.away _ _ _ e₁
      rw [x₁.2.1]; exact ((link x a₂).2 _ _ _ (x₁.2.2.2 ▸ a₁)).symm
    · have x₁ := h.away _ _ _ e₁; have x₂ := h.away _ _ _ e₂
      rw [x₁.2.1, x₂.2.1]; exact b.links _ _ _ _ _ _ x (x₁.2.2.2 ▸ a₁) (x₂.2.2.2 ▸ a₂)
  · rw [h.origin] at a; exact (b.origin s' o a).mono m ⟨_, rfl, fun e => by simp [e] at a⟩
  · simp only [Keeps, h.origin] at a a'; rw [h.held, h.held]; exact b.pairs p i j o ne a a'
end Swap
end Graupel.Reshare.Moves.Sound
