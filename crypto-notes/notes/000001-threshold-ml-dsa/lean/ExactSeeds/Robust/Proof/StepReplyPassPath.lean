import ExactSeeds.Robust.Proof.StepReplyDefs
/-! The views on the path to a commit and to its reveal. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}
open Shares (Rg Seat Place)

namespace Pass
variable {w : X.G.Sight} {c : Rg}
theorem task_of (key : u.key = .inl r) : ∃ l, u.task = .run r l := by
  unfold Sight.key at key
  split at key
  · rename_i r' l h
    cases key; exact ⟨l, h⟩
  · cases key
theorem au_false (key : u.key = .inl r) : u.au = false := by
  cases h : u.au
  · rfl
  · obtain ⟨l, e⟩ := au_iff.1 h
    rw [key] at e; cases e
theorem count_eq (key : u.key = .inl r) : u.count = r.attempts.length := by rw [Sight.count, key]; rfl
theorem test_seen' (key : u.key = .inl r) (i) : (u.test k a).seen i = u.seen a := by
  obtain ⟨l, h⟩ := task_of key
  simp only [Sight.test, h]
theorem test_covers (key : u.key = .inl r) {z} : (u.test k a).covers 0 c z ↔ Covers r.short k c z := by
  obtain ⟨l, h⟩ := task_of key
  simp only [Sight.test, h, true_and]
theorem step_run (key : u.key = .inl r) : u.step X.t = r.step (u.hints X.t) u.view := by
  obtain ⟨l, h⟩ := task_of key
  simp only [Sight.step, h]
theorem follows (h : X.Steps T u v) : X.Follows u v := let ⟨e, y, a, _, b⟩ := h; ⟨e, y, a, b⟩
theorem key_back (h : X.After u v) (key : v.key = .inl r) : u.key = .inl r := (after_key h).1 ▸ key
theorem slots_congr {α : Type} [Zero α] {side} {f f' : Seat X.Γ.σ → α} (h : ∀ z, OnSide side z.1 → f z = f' z) :
    bySlot side f = bySlot side f' := by
  funext P j
  unfold bySlot
  split_ifs with b
  exacts [h _ b.1, rfl]
theorem active (h : X.After u v) (q : v.Active a) : u.Active a := by
  obtain ⟨r, l, t, b, q⟩ := q
  refine ⟨r, l, after_task h ▸ t, b, fun φ e => q φ ?_⟩
  obtain ⟨l, k⟩ := after_view h
  rw [← k, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem name (h : X.Grown u) (key : u.key = .inl r) (l : a < r.attempts.length) : r.name a = (u.seen a).name := name_eq (h.name key l)
theorem on_zero (t : X.Takes u e y) {z} (n : ¬ u.Holds X.t a z) : e.on a z = 0 := by
  unfold Msg.on
  split_ifs with b
  · rw [← t.2.1]; exact if_neg n
  · rfl
theorem skips_tick (u : X.G.Sight) : u.skips X.t = [] ∨ (u.skips X.t = [.tick] ∧ ∃ a g, u.step X.t = .levels a g) := by
  unfold Sight.skips
  split_ifs with h
  exacts [.inr ⟨rfl, h.1⟩, .inl rfl]
theorem row_append {v l : List Reply} {w1 n} (b : n < v.length) (h : Row st r v a w1 n) : Row st r (v ++ l) a w1 n := by
  unfold Row at h ⊢
  rwa [List.getElem?_append_left b, List.take_append_of_le_length b.le]

/-- The first view of a run of the table. -/
theorem opening (h : X.Leads m T v) (key : v.key = .inl r) :
    ∃ u₀, X.Opening u₀ ∧ X.Leads m T u₀ ∧ ReflTransGen (X.Steps T) u₀ v := by
  obtain ⟨r', l, g, nm, call, path⟩ := h.inRun (au_false key)
  exact ⟨_, ⟨m, r', l, nm.1, nm.2.2.1, rfl⟩, .inl ⟨r', l, g, nm, call, .refl⟩, path⟩
/-- The round that gave a reply of the view. -/
theorem earlier (h : X.Leads m T v) (key : v.key = .inl r) {l : ℕ} {z} (q : v.view[l]? = some z) (nz : z ≠ .tick) :
    ∃ w e y, X.Leads m T w ∧ X.Takes w e y ∧ X.Steps T w (X.next w e y) ∧ ReflTransGen (X.Steps T) (X.next w e y) v ∧
      w.view = v.view.take l ∧ w.Ends X.t ∧ z = w.said X.t e := by
  obtain ⟨u₀, o, l₀, path⟩ := opening h key
  clear h key
  induction path with
  | refl => simp [o.step.1] at q
  | @tail u v path s ih =>
    have s' := s
    obtain ⟨e, y, tk, -, rfl⟩ := s'
    rw [next_view] at q ⊢
    by_cases b : l < u.view.length
    · rw [List.getElem?_append_left b] at q
      obtain ⟨w, e', y', a₁, a₂, a₃, a₄, a₅, a₆⟩ := ih q
      exact ⟨w, e', y', a₁, a₂, a₃, a₄.tail s, by rw [a₅, List.take_append_of_le_length b.le], a₆⟩
    · rw [List.getElem?_append_right (not_lt.1 b), Sight.replies] at q
      have mem := List.mem_of_getElem? q
      have : u.Ends X.t ∧ l = u.view.length ∧ z = u.said X.t e := by
        by_cases d : u.Ends X.t
        · rw [if_pos d] at q
          rcases hl : l - u.view.length with _ | n
          · rw [hl] at q
            exact ⟨d, by omega, by simpa using q.symm⟩
          · rw [hl] at q
            have mem := List.mem_of_getElem? (show ((u.took X.t e (X.ch u e)).skips X.t)[n]? = some z by simpa using q)
            rcases skips_tick (u.took X.t e (X.ch u e)) with k | ⟨k, -⟩ <;> simp_all
        · rw [if_neg d] at mem
          rcases skips_tick (u.took X.t e (X.ch u e)) with k | ⟨k, -⟩ <;> simp_all
      obtain ⟨d, rfl, rfl⟩ := this
      exact ⟨u, e, y, l₀.path path, tk, s, .refl, by simp, d, rfl⟩
/-- A later view after a round that ends its step is longer. -/
theorem longer (h : X.After w u) (d : w.Ends X.t) : u = w ∨ w.view.length < u.view.length := by
  rcases h.cases_head with rfl | ⟨v, ⟨e, y, -, rfl⟩, b⟩
  · exact .inl rfl
  · have := (after_view b).length_le
    rw [next_view, Sight.replies, if_pos d] at this
    simp only [List.length_append, List.length_singleton] at this
    exact .inr (by omega)
theorem check_ends (q : v.check X.t ≠ none) : v.Ends X.t := by
  unfold Sight.check at q
  unfold Sight.Ends
  split at q <;> simp_all
/-- The view of a reveal has one reply more than the view of its commit. -/
theorem reveal_view (key : v.key = .inl r) (q : v.check X.t ≠ none) (s : (X.next v e y).step X.t = .reveal k a g) :
    (X.next v e y).view = v.view ++ [v.said X.t e] := by
  have d := check_ends q
  rw [next_view, Sight.replies, if_pos d]
  rcases skips_tick (v.took X.t e (X.ch v e)) with b | ⟨b, a', g', b'⟩
  · rw [b, List.append_nil]
  · have key₁ : (v.took X.t e (X.ch v e)).key = .inl r := key
    have key₂ : (X.next v e y).key = .inl r := key
    have hh : (X.next v e y).hints X.t = (v.took X.t e (X.ch v e)).hints X.t := rfl
    have vw : (v.took X.t e (X.ch v e)).view = v.view ++ [v.said X.t e] := if_pos d
    rw [step_run key₁, vw] at b'
    rw [step_run key₂, hh, next_view, Sight.replies, if_pos d, b, ← List.append_assoc] at s
    obtain ⟨c, w1, A⟩ := step_levels b'
    rw [A.step (.commit c)] at s
    cases s
end Pass
end ExactSeeds.Robust.Proof.Setup.Taking
