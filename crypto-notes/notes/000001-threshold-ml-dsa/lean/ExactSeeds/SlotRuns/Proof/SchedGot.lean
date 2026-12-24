import ExactSeeds.SlotRuns.Proof.SchedOnce
/-! What a party holds of the replies, the gate and the places in doubt. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open ExactSeeds.Proof hiding Holds Facts Shape.length
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply}

/-- A value stays while no round holds its place. -/
theorem got_stays (p : X.After u v) (n : ∀ w, X.After u w → TransGen X.Follows w v → ¬ w.Holds X.t a z) :
    (v.seen a).got z = (u.seen a).got z := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    obtain ⟨e, y, t, rfl⟩ := id s
    rw [next_got, Pi.add_apply, on_zero t (n _ p (.single s)), add_zero]
    exact ih fun w a b => n w a (b.tail s)
theorem got_zero (h : X.First u₀) (p : X.After u₀ v) (n : ∀ u, X.After u₀ u → TransGen X.Follows u v → ¬ u.Holds X.t a z) :
    (v.seen a).got z = 0 := by rw [got_stays p n, first_got h]; rfl
theorem got_held (h : X.Grown u) (t : X.Takes u e y) (p : X.After (X.next u e y) v) (q : u.Holds X.t a z) :
    (v.seen a).got z = e.on a z := by
  obtain ⟨u₀, f, r⟩ := id h
  have s : X.Follows u (X.next u e y) := ⟨e, y, t, rfl⟩
  rw [got_stays p fun w a _ => once h (.head' s a) q, next_got, Pi.add_apply,
    got_zero f r fun w a b c => once (grown_of f a) b c q, zero_add]
/-- The same, if the round holds the place whenever any round before the view does. -/
theorem got_only (f : X.First u₀) (r : X.After u₀ u) (t : X.Takes u e y) (p : X.After (X.next u e y) v)
    (n : ∀ w, X.After u₀ w → TransGen X.Follows w v → w.Holds X.t a z → u.Holds X.t a z) : (v.seen a).got z = e.on a z := by
  by_cases q : u.Holds X.t a z
  · exact got_held (grown_of f r) t p q
  · rw [on_zero t q, got_zero f ((r.tail ⟨e, y, t, rfl⟩).trans p) fun w a b c => q (n w a b c)]
/-- A reply in a view was taken in the last round of its step, but for the steps that take no round. -/
theorem said_at (f : X.First u₀) (p : X.After u₀ v) {x} (q : w ++ [x] <+: v.view) (k : skipOf X.Γ (stepOn v w) = []) :
    ∃ u e y, X.After u₀ u ∧ X.Takes u e y ∧ X.After (X.next u e y) v ∧ u.view = w ∧ u.Ends X.t ∧ u.step X.t = stepOn v w ∧
      u.said X.t e = x := by
  have l := q.length_le
  obtain ⟨u, a, b, c, d, s⟩ := reach f p ((List.prefix_append _ _).trans q) k le_rfl (.inl (by simpa using l))
  obtain ⟨e, y, t, r⟩ := opens b
  have n : u.Ends X.t := (ends (grown_of f a)).2 (by rw [d, s, after_one b.to_reflTransGen])
  have m := after_view r
  rw [moves n, c] at m
  have := prefix_eq_of_length ((List.prefix_append _ _).trans m) q (by simp)
  exact ⟨u, e, y, a, t, r, c, n, s, by simpa using this⟩
section Steps
variable {Γ : Profile} {r : RunReq Γ.N} {E : ℕ → Vec 6 ℤ}
theorem skip_short (l : w.length < 5) : skipOf Γ (step Γ r E w) = [] := by
  rcases skip_cases (Γ := Γ) (step Γ r E w) with h | ⟨-, -, a, g, s⟩ | ⟨-, a, g, s⟩
  · exact h
  all_goals exact absurd (step_tail (a := a) (g := g) (by rw [s]; rfl)).length (by omega)
end Steps
theorem slots_eq {α : Type} [Zero α] {side : Bool} {g g' : Seat X.Γ.σ → α} (yes : ∀ x, OnSide side x.1 → g' x = g x)
    (off : ∀ x, ¬ OnSide side x.1 → g x = 0) :
    (fun P j => if h : j < X.Γ.σ.count P then g ⟨P, j, h⟩ else 0) = bySlot side g' := by
  funext P j
  unfold bySlot
  by_cases i : j < X.Γ.σ.count P
  · rw [dif_pos i]
    by_cases o : OnSide side P
    · rw [dif_pos ⟨o, i⟩, yes _ o]
    · rw [dif_neg fun h => o h.1, off _ o]
  · rw [dif_neg i, dif_neg fun h => i h.2]
/-- The round that took the reply at one of the first five positions. -/
theorem said_early (f : X.First u₀) (p : X.After u₀ v) {x} {i : ℕ} (q : v.view[i]? = some x) (l : i < 5) :
    ∃ u e y, X.After u₀ u ∧ X.Takes u e y ∧ X.After (X.next u e y) v ∧ u.view.length = i ∧ u.Ends X.t ∧ u.said X.t e = x := by
  have hi := (List.getElem?_eq_some_iff.1 q).1
  have : v.view.take i ++ [x] <+: v.view := by
    have := List.take_prefix (i + 1) v.view
    rwa [List.take_add_one, q] at this
  obtain ⟨u, e, y, a, t, b, c, n, -, s⟩ := said_at f p this (skip_short (by simp; omega))
  exact ⟨u, e, y, a, t, b, by simp [c, hi.le], n, s⟩
/-- Two views before one view with as many replies have the same attempts with no mark. -/
theorem active_length (p : X.After u v) (p' : X.After u' v) (l : u.view.length = u'.view.length) (q : u.Active a) : u'.Active a := by
  unfold Sight.Active at q ⊢
  rwa [← prefix_eq_of_length (after_view p) (after_view p') l, ← after_req p', after_req p]
theorem tops (h : X.Grown u) {w} (p : u.view[0]? = some (.tops w)) (a : ℕ) : w a = (u.seen a).tops := by
  obtain ⟨u₀, f, r⟩ := h
  obtain ⟨u', e, y, b, t, c, l, -, s⟩ := said_early f r p (by omega)
  have n := step_nil (List.length_eq_zero_iff.1 l)
  unfold Sight.said at s
  rw [n] at s
  obtain rfl := Reply.tops.inj s
  funext k
  refine sum_congr rfl fun i _ => ?_
  have : (u.seen a).got (.plain .two (.top k i)) = e.on a (.plain .two (.top k i)) := got_only f b t c fun w _ q j =>
    ⟨n, active_length q.to_reflTransGen (.head ⟨e, y, t, rfl⟩ c) (by rw [l, step_top.1 j.1]; rfl) j.2⟩
  rw [this]
theorem shifts (h : X.Grown u) (side : Bool) {s} (p : u.view[if side then 3 else 1]? = some (.shifts s)) (a : ℕ) :
    s a = bySlot side fun x => (u.seen a).got (.plain .short (.shift x)) := by
  obtain ⟨u₀, f, r⟩ := h
  obtain ⟨u', e, y, b, t, c, l, n, s⟩ := said_early f r p (by split <;> omega)
  unfold Sight.said at s
  split at s <;> try cases s
  rename_i side' m
  obtain rfl : side' = side := by
    have := l.symm.trans (shift_length m)
    cases side <;> cases side' <;> simp at this ⊢
  unfold Sight.Ends at n
  rw [m] at n
  refine slots_eq (α := Fp) (g := fun x => e.on a (.plain .short (.shift x)))
    (fun x o => got_only (z := .plain .short (.shift x)) f b t c ?_) fun x o => on_zero (z := .plain .short (.shift x)) t ?_
  · rintro w - q ⟨A, -, side, m', o'⟩
    obtain rfl := side_unique o o'
    exact ⟨active_length q.to_reflTransGen (.head ⟨e, y, t, rfl⟩ c) ((shift_length m').trans l.symm) A, n, _, m, o⟩
  · rintro ⟨-, -, side, m', o'⟩
    obtain rfl := Step.shift.inj (m.symm.trans m')
    exact o o'
theorem marks (h : X.Grown u) (side : Bool) {φ} (p : u.view[if side then 4 else 2]? = some (.marks φ)) (a : ℕ) :
    φ a = bySlot side fun x => (u.seen a).got (.plain .two (.mark x)) := by
  obtain ⟨u₀, f, r⟩ := h
  obtain ⟨u', e, y, b, t, c, l, -, s⟩ := said_early f r p (by split <;> omega)
  unfold Sight.said at s
  split at s <;> try cases s
  rename_i side' m
  obtain rfl : side' = side := by
    have := l.symm.trans (mark_length m)
    cases side <;> cases side' <;> simp at this ⊢
  refine slots_eq (α := ZMod 2) (g := fun x => e.on a (.plain .two (.mark x)))
    (fun x o => got_only (z := .plain .two (.mark x)) f b t c ?_) fun x o => on_zero (z := .plain .two (.mark x)) t ?_
  · rintro w - q ⟨A, side, m', o'⟩
    obtain rfl := side_unique o o'
    exact ⟨active_length q.to_reflTransGen (.head ⟨e, y, t, rfl⟩ c) ((mark_length m').trans l.symm) A, _, m, o⟩
  · rintro ⟨-, side, m', o'⟩
    obtain rfl := Step.mark.inj (m.symm.trans m')
    exact o o'
theorem second (h : X.Grown u) (p : u.step X.t = .verdict .second a g) :
    u.view.getLast? = some (.low fun i => (u.seen a).got (.plain .long (.low i))) := by
  obtain ⟨u₀, f, r⟩ := h
  obtain ⟨w, V, -, q, m, -⟩ := step_second p
  have m : stepOn u w = .low a g := m
  obtain ⟨u', e, y, b, t, c, -, -, m', s⟩ := said_at f r ⟨[], (List.append_nil _).trans q.symm⟩ (by rw [m]; rfl)
  rw [m] at m'
  unfold Sight.said at s
  rw [m'] at s
  obtain rfl := Reply.low.inj s
  rw [q, List.getLast?_concat]
  congr 2
  funext i
  exact (got_held (a := a) (z := .plain .long (.low i)) (grown_of f b) t c ⟨g, m'⟩).symm
theorem third (h : X.Grown u) (p : u.step X.t = .verdict .third a g) :
    u.view.getLast? = some (.band fun i => (u.seen a).got (.plain .long (.band i))) := by
  obtain ⟨u₀, f, r⟩ := h
  obtain ⟨w, V, x, w1, q, -, -, m, -⟩ := step_third p
  generalize doubt _ _ _ _ = D at m
  generalize w ++ [.low V] ++ [.pass] = w at q m
  have m : stepOn u w = .band a g D := m
  obtain ⟨u', e, y, b, t, c, -, -, m', s⟩ := said_at f r ⟨[], (List.append_nil _).trans q.symm⟩ (by rw [m]; rfl)
  rw [m] at m'
  unfold Sight.said at s
  rw [m'] at s
  obtain rfl := Reply.band.inj s
  rw [q, List.getLast?_concat]
  congr 2
  funext i
  refine (got_only f b t c ?_).symm
  rintro v d j ⟨g', D', n, hi⟩
  rw [step_on (grown_of f d) j.to_reflTransGen] at n
  have := (band_unique n m (after_view j.to_reflTransGen) (q ▸ List.prefix_append _ _) (.inl rfl)).1
  rw [this, m] at n
  cases n
  exact ⟨g, D, m', hi⟩
/-- The replies up to some point of the next view are old, or all, or those before a step that takes no round. -/
theorem prefix_next (h : X.Grown u) (t : X.Takes u e y) (q : w <+: (X.next u e y).view) :
    w <+: u.view ∨ w = (X.next u e y).view ∨ skipOf X.Γ (stepOn (X.next u e y) w) ≠ [] := by
  by_cases n : u.Ends X.t
  · by_cases c : w.length ≤ u.view.length
    · exact .inl (List.prefix_of_prefix_length_le q (after_view (.single ⟨e, y, t, rfl⟩)) c)
    by_cases c' : w.length = (X.next u e y).view.length
    · exact .inr (.inl (q.eq_of_length c'))
    have m := moves (e := e) (y := y) n
    have l := q.length_le
    have : w.length = (u.view ++ [u.said X.t e]).length := by
      rw [m] at c' l
      rcases skip_cases (Γ := X.Γ) (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) with j | ⟨-, j, -⟩ | ⟨j, -⟩ <;>
        rw [j] at c' l <;> simp at c' l ⊢ <;> omega
    obtain rfl := prefix_eq_of_length q (m ▸ List.prefix_append _ _) this
    refine .inr (.inr fun k => c' ?_)
    rw [m, k, List.append_nil]
  · exact .inl ((stays h t n).1 ▸ q)
/-- The gate of an attempt is noted at Low and stays. -/
theorem gate_of (h : X.Grown u) (q : w <+: u.view) (p : stepOn u w = .low a g) : u.req.gates[g]? = some (u.seen a).gate := by
  refine grown_ind (I := fun u => w <+: u.view → stepOn u w = .low a g → u.req.gates[g]? = some (u.seen a).gate) h
    (fun u f q p => ?_) (fun u e y G t ih q p => ?_) q p
  · obtain rfl : w = [] := by simpa [first_view f] using q
    cases p
  · have old (n : (X.next u e y).step X.t ≠ .low a g) : u.req.gates[g]? = some (u.seen a).gate := by
      rcases prefix_next G t q with c | rfl | c
      · exact ih c (stepOn_after G (.single ⟨e, y, t, rfl⟩) c ▸ p)
      · exact (n p).elim
      · rw [p] at c; exact (c rfl).elim
    rw [next_gate, next_req]
    split
    · rename_i a' g' m
      split_ifs with i
      · subst i
        obtain ⟨-, -, rfl⟩ := low_unique p m q List.prefix_rfl (.inl rfl)
        obtain ⟨_, _, _, _, _, _, -, -, l, -⟩ := spot_shape (u := X.next u e y) (a := a) (g := g) (by rw [m]; rfl)
        rw [next_req] at l
        simp [l]
      · exact old fun n => i (Step.low.inj (n.symm.trans m)).1
    · rename_i m
      exact old (m a g)
/-- The places in doubt are noted at Band and stay. -/
theorem doubt_of (h : X.Grown u) {D} (q : w <+: u.view) (p : stepOn u w = .band a g D) : (u.seen a).doubt = D := by
  refine grown_ind (I := fun u => w <+: u.view → stepOn u w = .band a g D → (u.seen a).doubt = D) h
    (fun u f q p => ?_) (fun u e y G t ih q p => ?_) q p
  · obtain rfl : w = [] := by simpa [first_view f] using q
    cases p
  · have old (n : (X.next u e y).step X.t ≠ .band a g D) : (u.seen a).doubt = D := by
      rcases prefix_next G t q with c | rfl | c
      · exact ih c (stepOn_after G (.single ⟨e, y, t, rfl⟩) c ▸ p)
      · exact (n p).elim
      · rw [p] at c; exact (c rfl).elim
    rw [next_doubt]
    split
    · rename_i a' g' D' m
      split_ifs with i
      · subst i
        obtain ⟨rfl, -⟩ := band_unique p m q List.prefix_rfl (.inl rfl)
        exact (Step.band.inj (m.symm.trans p)).2.2
      · exact old fun n => i (Step.band.inj (n.symm.trans m)).1
    · rename_i m
      exact old (m a g D)
theorem gate (h : X.Grown u) (p : u.step X.t = .low a g ∨ (∃ D, u.step X.t = .band a g D) ∨ u.step X.t = .verdict .second a g ∨
    u.step X.t = .verdict .third a g) : u.req.gates[g]? = some (u.seen a).gate := by
  rcases p with p | ⟨D, p⟩ | p | p
  · exact gate_of h List.prefix_rfl p
  · obtain ⟨w, V, -, q, m, -⟩ := step_band p
    exact gate_of h (by simp [q]) m
  · obtain ⟨w, V, -, q, m, -⟩ := step_second p
    exact gate_of h (by simp [q]) m
  · obtain ⟨w, V, x, -, q, m, -⟩ := step_third p
    exact gate_of h (by simp [q]) m
end ExactSeeds.SlotRuns.Proof.Sched
