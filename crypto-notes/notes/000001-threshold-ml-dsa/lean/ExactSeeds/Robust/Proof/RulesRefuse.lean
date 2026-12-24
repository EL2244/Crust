import ExactSeeds.Robust.Proof.RulesChain
/-! # Replies that close an attempt for an audit

A reply closes an attempt at a mark on its low part, at a mark on its nonce, at the count or at Band. On one chain of views this happens
once at most for an attempt, and no later step names the attempt. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Common
variable {Γ : Profile} {r : Request Γ} {e : ℕ → Vec 6 ℤ} {u v v' w : List Reply} {x x' : Reply} {a g : ℕ} {w1 : ℕ → Tops} {s : Step}

theorem refuses_mark {side φ} (h : r.step e v = .mark side) :
    r.Refuses e v (.marks φ) a ↔ φ a ≠ 0 ∧ ∀ φ', v[2]? = some (.marks φ') → φ' a = 0 := by
  unfold Request.Refuses; rw [h]
theorem refuses_low {a' V} (h : r.step e v = .low a' g) :
    r.Refuses e v (.low V) a ↔ a = a' ∧ r.step e (v ++ [.low V]) ≠ .commit .second a g := by
  unfold Request.Refuses; rw [h]
theorem refuses_band {a' D m} (h : r.step e v = .band a' g D) :
    r.Refuses e v (.band m) a ↔ a = a' ∧ r.step e (v ++ [.band m]) ≠ .commit .third a g := by
  unfold Request.Refuses; rw [h]
/-- The step at the view and the form of the reply. -/
theorem refuses_step (h : r.Refuses e v x a) : (∃ side φ, r.step e v = .mark side ∧ x = .marks φ) ∨
    (∃ g V, r.step e v = .low a g ∧ x = .low V) ∨ ∃ g D m, r.step e v = .band a g D ∧ x = .band m := by
  unfold Request.Refuses at h
  split at h
  · exact .inl ⟨_, _, ‹_›, rfl⟩
  · obtain ⟨rfl, -⟩ := h; exact .inr (.inl ⟨_, _, ‹_›, rfl⟩)
  · obtain ⟨rfl, -⟩ := h; exact .inr (.inr ⟨_, _, _, ‹_›, rfl⟩)
  · exact h.elim
/-- A reply to Mark on the low part closes the attempts that it marks. -/
theorem refuses_low_part {w s φ} : r.Refuses e [.tops w, .shifts s] (.marks φ) a ↔ φ a ≠ 0 := by
  rw [refuses_mark (side := false) rfl]; simp
/-- A reply to Mark on the nonce closes the attempts that it marks and that are still open. -/
theorem refuses_nonce {w s φ s' φ'} (l : a < r.attempts.length) :
    r.Refuses e [.tops w, .shifts s, .marks φ, .shifts s'] (.marks φ') a ↔ φ a = 0 ∧ φ' a ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨side, _, k, -⟩ | ⟨_, _, -, k⟩ | ⟨_, _, _, -, k⟩ := refuses_step h
    · exact let ⟨p, q⟩ := (refuses_mark k).1 h; ⟨q φ rfl, p⟩
    · cases k
    · cases k
  · rw [refuses_mark (step_mark_true.2 ⟨w, s, φ, s', rfl, a, l, h.1⟩)]
    exact ⟨h.2, fun ψ k => by obtain rfl : φ = ψ := by simpa using k
                              exact h.1⟩
/-- A reply to Low closes the attempt exactly if the count shuts it. -/
theorem refuses_count {V} (h : r.step e v = .low a g) (hd : v.head? = some (.tops w1)) :
    r.Refuses e v (.low V) a ↔ Shut Γ.setting.B (w1 a) (e a) (lift V) := by
  rw [refuses_low h]
  obtain ⟨base, _, w1', a', g', rfl, A, H⟩ := step_at' h trivial
  cases H
  obtain rfl : w1' = w1 := by simpa [A.head] using hd
  rw [List.append_assoc]
  refine ⟨fun k => by_contra fun c => k.2 (A.step (.count V c)), fun c => ⟨rfl, ?_⟩⟩
  rcases A.closed (.shut V c) with k | ⟨_, _, k | k⟩ <;> simp [k]
/-- A reply to Band closes the attempt exactly if it does not pass. -/
theorem refuses_banded {V m D} (h : r.step e (u ++ [.low V, .tick, .pass]) = .band a g D) (hd : u.head? = some (.tops w1)) :
    r.Refuses e (u ++ [.low V, .tick, .pass]) (.band m) a ↔ ¬ BandPasses Γ.setting.B (w1 a) (e a) (lift V) (lift m) := by
  rw [refuses_band h]
  obtain ⟨base, _, w1', a', g', q, A, H⟩ := step_at' h trivial
  cases H with | band V' c d =>
  rw [← List.append_assoc] at q
  obtain ⟨rfl, q⟩ := List.append_inj' q rfl
  obtain rfl : V = V' := by simpa using q
  obtain rfl : w1' = w1 := by simpa [A.head] using hd
  have eq : base ++ pre r.short ++ [.low V, .tick, .pass] ++ [.band m] = base ++ (pre r.short ++ [.low V, .tick, .pass, .band m]) := by
    simp
  rw [eq]
  refine ⟨fun k p => k.2 (A.step (.passes V m c d p)), fun p => ⟨rfl, ?_⟩⟩
  rcases A.closed (.band V m c d p) with k | ⟨_, _, k | k⟩ <;> simp [k]
/-- The three forms of a view on which an attempt closes for an audit: after a mark on the low part, after a mark on the nonce, or after
a closed block. -/
theorem refuses_cases (h : r.Refuses e v x a) : (∃ w s φ, v = [.tops w, .shifts s] ∧ x = .marks φ ∧ φ a ≠ 0) ∨
    (∃ w s φ s' φ', v = [.tops w, .shifts s, .marks φ, .shifts s'] ∧ x = .marks φ' ∧ φ a = 0 ∧ φ' a ≠ 0) ∨
    ∃ base blk w1 g, v ++ [x] = base ++ blk ∧ At r e base w1 a g ∧ Closed Γ.setting.B r.short (w1 a) (e a) blk := by
  obtain ⟨side, φ, k, rfl⟩ | ⟨g, V, k, rfl⟩ | ⟨g, D, m, k, rfl⟩ := refuses_step h
  · have h := (refuses_mark k).1 h
    cases side
    · obtain ⟨w, s, rfl⟩ := step_mark_false.1 k
      exact .inl ⟨w, s, φ, rfl, rfl, h.1⟩
    · obtain ⟨w, s, ψ, s', rfl, -⟩ := step_mark_true.1 k
      exact .inr (.inl ⟨w, s, ψ, s', φ, rfl, rfl, h.2 ψ rfl, h.1⟩)
  · obtain ⟨base, _, w1, a', g', rfl, A, H⟩ := step_at' k trivial
    cases H
    exact .inr (.inr ⟨base, _, w1, _, by simp, A, .shut V ((refuses_count k (A.head _)).1 h)⟩)
  · obtain ⟨base, _, w1, a', g', rfl, A, H⟩ := step_at' k trivial
    cases H with | band V c d =>
    rw [← List.append_assoc] at k h
    exact .inr (.inr ⟨base, _, w1, _, by simp, A, .band V m c d ((refuses_banded k (A.head _)).1 h)⟩)
/-- A view on which an attempt closes at the count or at Band has its five first replies, with no mark on the attempt. -/
theorem refuses_shape (h : r.Refuses e v x a) : v.length = 2 ∨ v.length = 4 ∨ ∃ g, Shape r v a g := by
  obtain ⟨side, φ, k, rfl⟩ | ⟨g, V, k, rfl⟩ | ⟨g, D, m, k, rfl⟩ := refuses_step h
  · cases side
    · obtain ⟨w, s, rfl⟩ := step_mark_false.1 k; exact .inl rfl
    · obtain ⟨w, s, ψ, s', rfl, -⟩ := step_mark_true.1 k; exact .inr (.inl rfl)
  · exact .inr (.inr ⟨g, step_tail (by rw [k]; rfl)⟩)
  · exact .inr (.inr ⟨g, step_tail (by rw [k]; rfl)⟩)
theorem refuses_ne_nil (h : r.Refuses e v x a) : v ≠ [] := by
  rintro rfl
  rcases refuses_shape h with k | k | ⟨_, k⟩
  exacts [by simp at k, by simp at k, by simpa using k.length]
/-- If checks start on an attempt on a chain, a reply on this chain closes the attempt only at the end of its block. -/
theorem At.refused {base} (A : At r e base w1 a g) (h : r.Refuses e v x a) (p : v ++ [x] <+: w) (q : base <+: w) :
    ∃ blk, v ++ [x] = base ++ blk ∧ Closed Γ.setting.B r.short (w1 a) (e a) blk := by
  obtain ⟨_, _, φ, rfl, rfl, n⟩ | ⟨_, _, _, _, φ, rfl, rfl, -, n⟩ | ⟨b, blk, w1', g', k, A', c⟩ := refuses_cases h
  · obtain ⟨_, _, ψ, _, _, _, rfl, -, -, z, -⟩ := (A.shape []).append (by simpa using q)
    obtain ⟨_, p⟩ := p
    obtain rfl : φ = ψ := by simp at p; tauto
    exact (n z).elim
  · obtain ⟨_, _, _, _, ψ, _, rfl, -, -, -, z, -⟩ := (A.shape []).append (by simpa using q)
    obtain ⟨_, p⟩ := p
    obtain rfl : φ = ψ := by simp at p; tauto
    exact (n z).elim
  · obtain ⟨rfl, rfl, -, -⟩ := A.unique A' q ((List.prefix_append _ _).trans (k ▸ p)) (.inl rfl)
    exact ⟨blk, k, c⟩
/-- On one chain of views, one reply at most closes an attempt for an audit. -/
theorem refuses_unique (h : r.Refuses e v x a) (h' : r.Refuses e v' x' a) (p : v ++ [x] <+: w) (p' : v' ++ [x'] <+: w) :
    v = v' ∧ x = x' := by
  suffices v ++ [x] = v' ++ [x'] by simpa using this
  have late {v v' x x' b blk w1 g} (h : r.Refuses e v x a) (p : v ++ [x] <+: w) (p' : v' ++ [x'] <+: w) (k : v' ++ [x'] = b ++ blk)
      (A : At r e b w1 a g) (c : Closed Γ.setting.B r.short (w1 a) (e a) blk) : v ++ [x] = v' ++ [x'] := by
    rw [k] at p' ⊢
    obtain ⟨blk', k', c'⟩ := A.refused h p ((List.prefix_append _ _).trans p')
    rw [k'] at p ⊢
    obtain ⟨y, rfl⟩ := p
    rw [closed_unique (x := []) (x' := []) (u := blk' ++ y) c' c (by simp) (by simpa [List.append_assoc] using p')]
  obtain ⟨_, _, φ, rfl, rfl, n⟩ | ⟨_, _, φ, _, ψ, rfl, rfl, z, n⟩ | ⟨b, blk, w1, g, k, A, c⟩ := refuses_cases h
  · obtain ⟨_, _, φ', rfl, rfl, n'⟩ | ⟨_, _, φ', _, ψ', rfl, rfl, z', n'⟩ | ⟨b, blk, w1, g, k, A, c⟩ := refuses_cases h'
    · exact prefix_eq_of_length p p' rfl
    · obtain ⟨_, rfl⟩ := p'
      obtain ⟨_, p⟩ := p
      obtain rfl : φ = φ' := by simp at p; tauto
      exact (n z').elim
    · exact late h p p' k A c
  · obtain ⟨_, _, φ', rfl, rfl, n'⟩ | ⟨_, _, φ', _, ψ', rfl, rfl, z', n'⟩ | ⟨b, blk, w1, g, k, A, c⟩ := refuses_cases h'
    · obtain ⟨_, rfl⟩ := p
      obtain ⟨_, p'⟩ := p'
      obtain rfl : φ' = φ := by simp at p'; tauto
      exact (n' z).elim
    · exact prefix_eq_of_length p p' rfl
    · exact late h p p' k A c
  · exact (late h' p' p k A c).symm
/-- After the reply that closes an attempt for an audit, no stretch of replies on this attempt is followed by a step. -/
theorem refuses_later {base hd} (h : r.Refuses e v x a) (p : v ++ [x] <+: base ++ hd) (A : At r e base w1 a g)
    (H : Head Γ.setting.B r.short (w1 a) (e a) a g hd s) : False := by
  obtain ⟨blk, k, c⟩ := A.refused h p (List.prefix_append _ _)
  exact H.not_closed c (by simpa [k] using p)
/-- No later step takes levels, a commit, a reveal, Low or Band on an attempt that closed for an audit. -/
theorem refuses_spot (h : r.Refuses e v x a) (p : v ++ [x] <+: u) : spot (r.step e u) ≠ some (a, g) := fun k => by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at (late_of_spot k)
  obtain ⟨rfl, rfl⟩ := H.spot k
  exact refuses_later h p A H
/-- No later step releases an attempt that closed for an audit. -/
theorem refuses_release (h : r.Refuses e v x a) (p : v ++ [x] <+: u) : r.step e u ≠ .release a := fun k => by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' k trivial
  obtain rfl : a = a' := by cases H <;> rfl
  exact refuses_later h p A H
/-- On one chain of views, an attempt is not both released and closed for an audit. -/
theorem refuses_not_released (h : r.Refuses e v x a) (p : v ++ [x] <+: w) (q : u <+: w) : r.step e u ≠ .release a := fun k => by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' k trivial
  obtain rfl : a = a' := by cases H <;> rfl
  obtain ⟨blk, k', c⟩ := A.refused h p ((List.prefix_append _ _).trans q)
  obtain ⟨y, rfl⟩ := q
  obtain ⟨y', p⟩ := p
  rw [k', List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at p
  cases H <;> cases c <;> simp_all
end ExactSeeds.Robust.Proof
