import LowerBounds.Signer.Proof.Run
/-! # The rules of Simplex on known inputs -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} {R : Simplex P}

theorem Quorum.exists {s : Set (P × Vote Pay)} {v : Vote Pay} (h : R.Quorum s v) : ∃ q, (q, v) ∈ s := by
  obtain ⟨Q, c, hQ⟩ := h
  obtain ⟨q, hq⟩ := card_pos.1 (show 0 < #Q by omega)
  exact ⟨q, hQ q hq⟩

theorem enter_none {t : ℕ} {n : Node P Pay} (h : ∀ b : Block Pay, b.view = n.view → ¬ R.Quorum n.seen (.notarize b))
    (h' : ¬ R.Quorum n.seen (.nullify n.view)) : R.enter t n = (n, ∅) := by
  rcases enter_cases (R := R) t n with ⟨b, h1, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, e⟩
  · exact absurd h2 (h b h1)
  · exact absurd h2 h'
  · exact e

theorem enter_block {t : ℕ} {n : Node P Pay} (b : Block Pay) (hv : b.view = n.view) (h : R.Quorum n.seen (.notarize b))
    (hu : ∀ b' : Block Pay, b'.view = n.view → R.Quorum n.seen (.notarize b') → b' = b) (hn : .nullify n.view ∉ n.cast) :
    R.enter t n = ({ n with view := n.view + 1, since := t, cast := insert (.finalize b) n.cast },
      {e ∈ n.seen | e.2 = .notarize b}) := by
  rcases enter_cases (R := R) t n with ⟨b', h1, h2, e⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  · obtain rfl := hu b' h1 h2
    rw [e]; congr 2; ext s; simp [hn, or_comm]
  · exact absurd ⟨b, hv, h⟩ h1
  · exact absurd ⟨b, hv, h⟩ h1

theorem enter_null {t : ℕ} {n : Node P Pay} (h : ∀ b : Block Pay, b.view = n.view → ¬ R.Quorum n.seen (.notarize b))
    (h' : R.Quorum n.seen (.nullify n.view)) :
    R.enter t n = ({ n with view := n.view + 1, since := t }, {e ∈ n.seen | e.2 = .nullify n.view}) := by
  rcases enter_cases (R := R) t n with ⟨b, h1, h2, _⟩ | ⟨_, _, e⟩ | ⟨_, h2, _⟩
  · exact absurd h2 (h b h1)
  · exact e
  · exact absurd h' h2

theorem notarize_none {n : Node P Pay}
    (h : (∃ s ∈ n.cast, s.view = n.view) ∨ ∀ a b, (a, b) ∈ n.props → b.view ≠ n.view) : R.notarize n = n := by
  rcases notarize_cases (R := R) n with ⟨h1, b, h2, ⟨a, x, rfl, _⟩, _⟩ | ⟨_, e⟩
  · rcases h with ⟨s, hs, e⟩ | h
    · exact absurd e (h1 s hs)
    · exact absurd rfl (h _ _ h2)
  · exact e

theorem notarize_some {n : Node P Pay} (a : Block Pay) (x : Pay) (h : ∀ s ∈ n.cast, s.view ≠ n.view)
    (hp : (R.lead n.view, .mk n.view a x) ∈ n.props) (he : R.Extends n.seen n.view a)
    (hu : ∀ q b, (q, b) ∈ n.props → b.view = n.view → b = .mk n.view a x) :
    R.notarize n = { n with cast := insert (.notarize (.mk n.view a x)) n.cast } := by
  rcases notarize_cases (R := R) n with ⟨_, b, h2, ⟨a', x', e', _⟩, e⟩ | ⟨h1, _⟩
  · rw [e, hu _ b h2 (by rw [e']; rfl)]
  · exact absurd ⟨h, _, hp, a, x, rfl, he⟩ h1

theorem timeout_none {t : ℕ} {n : Node P Pay} (h : t < n.since + R.T) : R.timeout t n = n := if_neg (not_le.2 h)

theorem timeout_some {t : ℕ} {n : Node P Pay} (h : n.since + R.T ≤ t) :
    R.timeout t n = { n with cast := insert (.nullify n.view) n.cast } := if_pos h

theorem parent_eq {n : Node P Pay} {a : Block Pay} (h : R.Extends n.seen n.view a)
    (hu : ∀ c, R.Extends n.seen n.view c → c = a ∨ c.view < a.view) : R.parent n = a := by
  unfold Simplex.parent
  split_ifs with h1
  · exact (hu _ h1.choose_spec.1).resolve_right (not_lt.2 (h1.choose_spec.2 a h))
  · exact absurd ⟨a, h, fun c hc => (hu c hc).elim (fun e => e ▸ le_rfl) le_of_lt⟩ h1

theorem parent_cases (n : Node P Pay) : R.parent n = .genesis ∨ R.Extends n.seen n.view (R.parent n) := by
  unfold Simplex.parent
  split_ifs with h1
  · exact .inr h1.choose_spec.1
  · exact .inl rfl

theorem extends_one (s : Set (P × Vote Pay)) : R.Extends s 1 .genesis :=
  ⟨Nat.one_pos, .inl rfl, fun w h1 h2 => by simp only [Block.view] at h1; omega⟩

theorem mem_new {α : Type} {a v : α} {c : Set α} (h : a ∉ c) : v ∈ insert a c \ c ↔ v = a :=
  ⟨fun h' => h'.1.resolve_right h'.2, fun h' => ⟨.inl h', h' ▸ h⟩⟩

/-- Two states agree on the views from `v` on. -/
structure Shows (v : ℕ) (n m : Node P Pay) : Prop where
  view : n.view = m.view
  since : n.since = m.since
  props : ∀ e : P × Block Pay, v ≤ e.2.view → (e ∈ n.props ↔ e ∈ m.props)
  seen : ∀ e : P × Vote Pay, v ≤ e.2.view → (e ∈ n.seen ↔ e ∈ m.seen)
  cast : ∀ s : Vote Pay, v ≤ s.view → (s ∈ n.cast ↔ s ∈ m.cast)

/-- Two posts agree on the views from `v` on. -/
structure Posts (v : ℕ) (k m : Post P Pay) : Prop where
  props : ∀ c : Block Pay, v ≤ c.view → (c ∈ k.props ↔ c ∈ m.props)
  votes : ∀ e : P × Vote Pay, v ≤ e.2.view → (e ∈ k.votes ↔ e ∈ m.votes)

/-- The step from its parts, when no block from view `v` on has `2f + 1` votes to finalize. -/
theorem step_eq {v : ℕ} {p : P} {t : ℕ} {pay props votes} {n m₁ m₂ m' : Node P Pay} {rel} {k : Post P Pay}
    (h₁ : R.enter t (record props votes n) = (m₁, rel)) (h₂ : R.timeout t (R.notarize m₁) = m₂)
    (hf : ∀ b : Block Pay, v ≤ b.view → ¬ R.Quorum (record props votes n).seen (.finalize b))
    (hs : Shows v m₂ m') (hp : Posts v ⟨R.propose p t pay m₁, rel ∪ {e | e.1 = p ∧ e.2 ∈ m₂.cast \ n.cast}⟩ k) :
    Shows v (R.step p t pay props votes n).1 m' ∧ Posts v (R.step p t pay props votes n).2 k := by
  have hs' : m₂.seen = (record props votes n).seen := by
    rw [← h₂, (timeout_keeps _ _).1, (notarize_keeps _).1, ← (enter_keeps (R := R) t (record props votes n)).1, h₁]
  rw [← hs'] at hf
  subst h₂
  have : R.enter t { n with props := n.props ∪ props, seen := n.seen ∪ votes } = (m₁, rel) := h₁
  simp only [Simplex.step, this]
  refine ⟨hs, hp.props, fun e he => Iff.trans ?_ (hp.votes e he)⟩
  refine or_congr_left (or_iff_left ?_)
  rintro ⟨_, b, h1, h2⟩
  exact hf b (by rw [h1] at he; exact he) (h1 ▸ h2)

theorem step_view (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) :
    (R.step p t pay props votes n).1.view = (R.enter t (record props votes n)).1.view := by
  rw [step_fst, (timeout_keeps _ _).2.2.2.1, (notarize_keeps _).2.2.2.1]

theorem step_since (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) :
    (R.step p t pay props votes n).1.since = (R.enter t (record props votes n)).1.since := by
  rw [step_fst, (timeout_keeps _ _).2.2.2.2, (notarize_keeps _).2.2.2.2]

theorem enter_view (t : ℕ) (n : Node P Pay) :
    ((R.enter t n).1.view = n.view + 1 ∧ (R.enter t n).1.since = t ∧
      ∀ s ∈ (R.enter t n).1.cast, s ∈ n.cast ∨ s.view = n.view) ∨ (R.enter t n).1 = n := by
  rcases enter_cases (R := R) t n with ⟨b, hb, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h]
  · exact .inl ⟨rfl, rfl, fun s hs => hs.imp id fun h => by rw [h.1]; exact hb⟩
  · exact .inl ⟨rfl, rfl, fun s hs => .inl hs⟩
  · exact .inr rfl

theorem step_view_le (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) :
    n.view ≤ (R.step p t pay props votes n).1.view := by
  rw [step_view]
  rcases enter_view (R := R) t (record props votes n) with h | h
  · rw [h.1]; exact Nat.le_succ _
  · rw [h]; exact le_rfl

/-- A new vote is of the party's view or a later one. -/
theorem step_new (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) {s}
    (h : s ∈ (R.step p t pay props votes n).1.cast) : s ∈ n.cast ∨ n.view ≤ s.view := by
  have hv := step_view_le (R := R) p t pay props votes n
  rw [step_view] at hv
  rw [step_fst] at h
  have h1 : s ∈ (R.notarize (R.enter t (record props votes n)).1).cast ∨ n.view ≤ s.view := by
    unfold Simplex.timeout at h
    split_ifs at h
    · exact h.symm.imp id fun e => by rw [e, Vote.view, (notarize_keeps _).2.2.2.1]; exact hv
    · exact .inl h
  refine h1.elim (fun h => ?_) .inr
  have h2 : s ∈ (R.enter t (record props votes n)).1.cast ∨ n.view ≤ s.view := by
    rcases notarize_cases (R := R) (R.enter t (record props votes n)).1 with ⟨_, b, _, ⟨a, x, e, _⟩, e'⟩ | ⟨_, e'⟩ <;>
      rw [e'] at h
    · exact h.symm.imp id fun e' => by rw [e', e]; exact hv
    · exact .inl h
  refine h2.elim (fun h => ?_) .inr
  rcases enter_view (R := R) t (record props votes n) with h' | h'
  · exact (h'.2.2 s h).imp id fun e => e.ge
  · rw [h'] at h; exact .inl h

/-- The proposal in a post. -/
theorem step_propose (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) (c : Block Pay) :
    let m := (R.step p t pay props votes n).1
    c ∈ (R.step p t pay props votes n).2.props ↔
      R.lead m.view = p ∧ m.since = t ∧ c = .mk m.view (R.parent m) (pay m.view (R.parent m)) := by
  intro m
  have e : R.parent m = R.parent (R.enter t (record props votes n)).1 := by
    have h1 : m.seen = (R.enter t (record props votes n)).1.seen := by
      rw [step_seen, (enter_keeps _ _).1]; rfl
    have h2 : m.view = _ := step_view (R := R) p t pay props votes n
    simp only [Simplex.parent, h1, h2]
  rw [e, step_view, step_since]
  rfl

end LowerBounds.Signer.Lag.Proof
