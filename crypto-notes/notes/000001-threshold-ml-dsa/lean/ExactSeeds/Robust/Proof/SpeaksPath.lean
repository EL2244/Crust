import ExactSeeds.Robust.Proof.SpeaksDefs
/-! Views that lie before a view of the table. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}
variable {m : X.Mem} {T : X.Tb}

theorem act_skips (u : X.G.Sight) : u.skips X.t = [] ∨ u.skips X.t = [.tick] := by
  unfold Sight.skips
  split_ifs
  exacts [.inr rfl, .inl rfl]
theorem act_first (h : X.First u) : (u.view = [] ∨ u.view = [.tick]) ∧ u.sub = 0 := by
  rcases h with ⟨m, r, l, -, -, e⟩ | ⟨w, ws, g, rfl, -⟩
  · rw [e]; exact ⟨.inl rfl, rfl⟩
  · exact ⟨act_skips _, rfl⟩
theorem act_sub {e y} : (X.next u e y).sub = if u.Ends X.t then 0 else u.sub + 1 := rfl
/-- The step of a run is that of its request. -/
theorem act_step (h : u.key = .inl r) : u.step X.t = r.step (u.hints X.t) u.view := by
  unfold Sight.key at h
  unfold Sight.step
  rcases e : u.task with ⟨r', l⟩ | l
  · rw [e] at h; cases h; rfl
  · rw [e] at h; cases h
/-- The steps of an audit are levels, commit, reveal and stop. -/
theorem act_early (h : u.step X.t = .top ∨ ∃ side, u.step X.t = .shift side ∨ u.step X.t = .mark side) : ∃ r, u.key = .inl r := by
  unfold Sight.key
  unfold Sight.step at h
  rcases e : u.task with ⟨r', l⟩ | l
  · exact ⟨r', rfl⟩
  · rw [e] at h
    rcases e' : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [e'] at h
/-- Each reply other than a tick ended a round on the path. -/
theorem Leads.earlier (h : X.Leads m T v) {w : List Reply} {b : Reply} (l : w ++ [b] <+: v.view) (t : b ≠ .tick) :
    ∃ u, X.Leads m T u ∧ TransGen (X.Steps T) u v ∧ u.view = w ∧ u.Ends X.t := by
  obtain ⟨u₀, f, l₀, s⟩ := h.before
  induction s with
  | refl =>
    obtain ⟨rest, e⟩ := l
    rcases (act_first f).1 with k | k <;> rw [k] at e
    · simp at e
    · rcases w with _ | ⟨_, w⟩
      · simp [t] at e
      · simp at e
  | @tail u v s k ih =>
    have lu := l₀.path s
    by_cases c : (w ++ [b]).length ≤ u.view.length
    · obtain ⟨u', l', s', q⟩ := ih lu (List.prefix_of_prefix_length_le l (after_view (.single (act_follows k))) c)
      exact ⟨u', l', s'.tail k, q⟩
    obtain ⟨w', rfl⟩ : u.view <+: w := List.prefix_of_prefix_length_le (after_view (.single (act_follows k)))
      ((List.prefix_append w [b]).trans l) (by simp at c; omega)
    obtain ⟨e, y, tk, hT, rfl⟩ := id k
    rw [next_view, List.append_assoc, List.prefix_append_right_inj, Sight.replies] at l
    obtain ⟨rest, l⟩ := l
    by_cases en : u.Ends X.t
    · refine ⟨u, lu, .single k, ?_, en⟩
      rw [if_pos en] at l
      rcases w' with _ | ⟨_, _ | ⟨_, w'⟩⟩
      · simp
      · rcases act_skips (u.took X.t e (X.ch u e)) with q | q <;> simp [q, t] at l
      · rcases act_skips (u.took X.t e (X.ch u e)) with q | q <;> simp [q] at l
    · rw [if_neg en] at l
      rcases w' with _ | ⟨_, w'⟩ <;> rcases act_skips (u.took X.t e (X.ch u e)) with q | q <;> simp [q, t] at l
/-- With folds, the round before Shift holds Fetch. -/
theorem Leads.fetch (h : X.Leads m T v) {side : Bool} (s : v.step X.t = .shift side) (f : v.full = false) (e : v.Ends X.t) :
    ∃ u, X.Leads m T u ∧ X.Steps T u v ∧
      ∀ a (w : Seat X.Γ.σ) l, v.Active a → OnSide side w.1 → u.Holds X.t a (.plain .short (.fetch w l)) := by
  have s1 : v.sub = 1 := by simpa [Sight.Ends, s, f] using e
  rcases h.back with z | ⟨u, lu, k⟩
  · rw [(act_first (h.grown.first z)).2] at s1; cases s1
  have af : X.After u v := .single (act_follows k)
  obtain ⟨r, kv⟩ := act_early (.inr ⟨side, .inl s⟩)
  have ku : u.key = .inl r := (after_key af).1.symm.trans kv
  obtain ⟨b, y, tk, hT, rfl⟩ := id k
  have n : ¬ u.Ends X.t := fun n => by simp [act_sub, n] at s1
  have s0 : u.sub = 0 := by simpa [act_sub, n] using s1
  have vw := next_view (u := u) (e := b) (y := y)
  rw [Sight.replies, if_neg n, List.nil_append] at vw
  rw [act_step kv] at s
  have su : u.step X.t = .shift side := by
    rw [act_step ku]
    rcases act_skips (u.took X.t b (X.ch u b)) with q | q <;> rw [q] at vw
    · rw [List.append_nil] at vw
      rw [vw] at s
      cases side
      exacts [step_shift_false.2 (step_shift_false.1 s), step_shift_true.2 (step_shift_true.1 s)]
    · have lst := congrArg List.getLast? vw
      cases side
      · obtain ⟨w, q⟩ := step_shift_false.1 s
        simp [q] at lst
      · obtain ⟨w, _, φ, q, -⟩ := step_shift_true.1 s
        simp [q] at lst
  exact ⟨u, lu, k, fun a w l ac o => ⟨act_back af ac, .inr s0, side, su, o⟩⟩
/-- A round that ends its step makes the view longer. -/
theorem act_longer (h : TransGen X.Follows u v) (e : u.Ends X.t) : u.view.length < v.view.length := by
  obtain ⟨w, ⟨b, y, -, rfl⟩, q⟩ := TransGen.head'_iff.1 h
  have := (after_view q).length_le
  rw [next_view, Sight.replies, if_pos e] at this
  simp only [List.length_append, List.length_singleton] at this
  omega
end ExactSeeds.Robust.Proof.Setup
