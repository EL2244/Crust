import ExactSeeds.Robust.Proof.SchedAudit
/-! What a party holds of the replies, the gate and the places in doubt. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

/-- A first view has no reply yet at a place that a view of its task holds. -/
theorem first_zero (f : X.First u₀) (p : X.After u₀ u) (q : u.Holds X.t a z) : (u₀.seen a).got z = 0 := by
  cases n : u₀.au
  · rw [open_got (first_run f n)]; rfl
  · have n' := (after_au p).trans n
    obtain ⟨l, k⟩ := au_iff.1 n'
    rcases z with ⟨c, x⟩ | ⟨au, c, _⟩ | ⟨au, c, _⟩
    · exact ((holds_audit k q).2.2 c x rfl).elim
    · obtain rfl : au = true := q.1.trans n'
      exact (first_got f n a).1 ..
    · obtain rfl : au = true := q.1.trans n'
      exact (first_got f n a).2 ..
theorem got_zero (h : X.Opening u₀) (p : X.After u₀ v) (n : ∀ u, X.After u₀ u → TransGen X.Follows u v → ¬ u.Holds X.t a z) :
    (v.seen a).got z = 0 := by rw [got_stays p n, open_got h]; rfl
theorem got_held (h : X.Grown u) (t : X.Takes u e y) (p : X.After (X.next u e y) v) (q : u.Holds X.t a z) :
    (v.seen a).got z = e.on a z := by
  obtain ⟨u₀, f, r⟩ := id h
  have s : X.Follows u (X.next u e y) := ⟨e, y, t, rfl⟩
  rw [got_stays p fun w a _ => once h (.head' s a) q, next_got, Pi.add_apply,
    got_stays r fun w a b c => once (grown_of f a) b c q, first_zero f r q, zero_add]
/-- The same in a run, if the round holds the place whenever any round before the view does. -/
theorem got_only (f : X.Opening u₀) (r : X.After u₀ u) (t : X.Takes u e y) (p : X.After (X.next u e y) v)
    (n : ∀ w, X.After u₀ w → TransGen X.Follows w v → w.Holds X.t a z → u.Holds X.t a z) : (v.seen a).got z = e.on a z := by
  by_cases q : u.Holds X.t a z
  · exact got_held (grown_open f r) t p q
  · rw [on_zero t q, got_zero f ((r.tail ⟨e, y, t, rfl⟩).trans p) fun w a b c => q (n w a b c)]
/-- A reply in a view was taken in the last round of its step, but for the steps that take no round. -/
theorem said_at (f : X.First u₀) (p : X.After u₀ v) {x} (q : w ++ [x] <+: v.view) (k : skipOf v (stepOn v w) = []) :
    ∃ u e y, X.After u₀ u ∧ X.Takes u e y ∧ X.After (X.next u e y) v ∧ u.view = w ∧ u.Ends X.t ∧ u.step X.t = stepOn v w ∧
      u.said X.t e = x := by
  have l := q.length_le
  obtain ⟨u, a, b, c, d, s⟩ := reach f p ((List.prefix_append _ _).trans q) k le_rfl (.inl (by simpa using l))
  obtain ⟨e, y, t, r⟩ := opens b
  have n : u.Ends X.t := (ends (grown_of f a)).2 (by rw [d, s, lastOf_eq (after_task b.to_reflTransGen)])
  have m := after_view r
  rw [moves n, c] at m
  have := prefix_eq_of_length ((List.prefix_append _ _).trans m) q (by simp)
  exact ⟨u, e, y, a, t, r, c, n, s, by simpa using this⟩
theorem skip_short (q : v.key = .inl r) (l : w.length < 5) : skipOf v (stepOn v w) = [] := by
  rcases skip_cases (u := v) (stepOn v w) with h | ⟨-, -, a, g, s⟩
  · exact h
  · exact absurd (spot_length (a := a) (g := g) q (by rw [s]; rfl)) (by omega)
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
/-- The round of a run that took the reply at one of the first five positions. -/
theorem said_early (h : X.Grown v) (k : v.au = false) {x} {i : ℕ} (q : v.view[i]? = some x) (l : i < 5) :
    ∃ u₀ u e y, X.Opening u₀ ∧ X.After u₀ u ∧ X.Takes u e y ∧ X.After (X.next u e y) v ∧ u.view.length = i ∧ u.Ends X.t ∧
      u.said X.t e = x := by
  obtain ⟨u₀, f, p⟩ := h
  obtain ⟨r, n⟩ := au_false.1 k
  have hi := (List.getElem?_eq_some_iff.1 q).1
  have : v.view.take i ++ [x] <+: v.view := by
    have := List.take_prefix (i + 1) v.view
    rwa [List.take_add_one, q] at this
  obtain ⟨u, e, y, a, t, b, c, n, -, s⟩ := said_at f p this (skip_short n (by simp; omega))
  exact ⟨u₀, u, e, y, first_run f ((after_au p).symm.trans k), a, t, b, by simp [c, hi.le], n, s⟩
/-- Two views before one view with as many replies have the same attempts with no mark. -/
theorem active_length (p : X.After u v) (p' : X.After u' v) (l : u.view.length = u'.view.length) (q : u.Active a) : u'.Active a := by
  unfold Sight.Active at q ⊢
  rwa [← view_same p p' l, ← after_task p', after_task p]
theorem tops (h : X.Grown u) (k : u.au = false) {w} (p : u.view[0]? = some (.tops w)) (a : ℕ) : w a = (u.seen a).tops := by
  obtain ⟨u₀, u', e, y, f, b, t, c, l, -, s⟩ := said_early h k p (by omega)
  obtain ⟨r, q, -⟩ := open_run f
  have n := step_nil ((after_key b).trans q) (List.length_eq_zero_iff.1 l)
  unfold Sight.said at s
  rw [n] at s
  obtain rfl := Reply.tops.inj s
  funext k
  refine sum_congr rfl fun i _ => ?_
  have : (u.seen a).got (.plain .two (.top k i)) = e.on a (.plain .two (.top k i)) := got_only f b t c fun w _ q j =>
    ⟨n, active_length q.to_reflTransGen (.head ⟨e, y, t, rfl⟩ c) (by rw [l, show w.view = [] from top_nil j.1]; rfl) j.2⟩
  rw [this]
theorem shifts (h : X.Grown u) (k : u.au = false) (side : Bool) {s} (p : u.view[if side then 3 else 1]? = some (.shifts s)) (a : ℕ) :
    s a = bySlot side fun x => (u.seen a).got (.plain .short (.shift x)) := by
  obtain ⟨u₀, u', e, y, f, b, t, c, l, n, s⟩ := said_early h k p (by split <;> omega)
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
theorem marks (h : X.Grown u) (k : u.au = false) (side : Bool) {φ} (p : u.view[if side then 4 else 2]? = some (.marks φ)) (a : ℕ) :
    φ a = bySlot side fun x => (u.seen a).got (.plain .two (.mark x)) := by
  obtain ⟨u₀, u', e, y, f, b, t, c, l, -, s⟩ := said_early h k p (by split <;> omega)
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
theorem second (h : X.Grown u) (p : u.step X.t = .commit .second a g) :
    u.view.getLast? = some (.low fun i => (u.seen a).got (.plain .long (.low i))) := by
  obtain ⟨u₀, f, r⟩ := h
  obtain ⟨ρ, k, p⟩ := step_own p trivial
  obtain ⟨w, V, -, q, m, -⟩ := step_commit_second p
  have m : stepOn u w = .low a g := (on_run k).trans m
  obtain ⟨u', e, y, b, t, c, -, -, m', s⟩ := said_at f r ⟨[], (List.append_nil _).trans q.symm⟩ (by rw [m]; rfl)
  rw [m] at m'
  unfold Sight.said at s
  rw [m'] at s
  obtain rfl := Reply.low.inj s
  rw [q, List.getLast?_concat]
  congr 2
  funext i
  exact (got_held (a := a) (z := .plain .long (.low i)) (grown_of f b) t c ⟨g, m'⟩).symm
/-- The commit of check 3 follows the reply to Band. -/
theorem third_back (p : u.step X.t = .commit .third a g) : ∃ w D x, u.view = w ++ [.band x] ∧ stepOn u w = .band a g D := by
  obtain ⟨ρ, k, p⟩ := step_own p trivial
  obtain ⟨w, V, x, w1, q, -, -, -, m, -⟩ := step_commit_third p
  exact ⟨_, _, x, by simp [q], (on_run k).trans m⟩
theorem third (h : X.Grown u) (p : u.step X.t = .commit .third a g) :
    u.view.getLast? = some (.band fun i => (u.seen a).got (.plain .long (.band i))) := by
  obtain ⟨u₀, f, r⟩ := h
  obtain ⟨w, D, x, q, m⟩ := third_back p
  obtain ⟨ρ, k, -⟩ := step_own p trivial
  obtain ⟨u', e, y, b, t, c, -, -, m', s⟩ := said_at f r ⟨[], (List.append_nil _).trans q.symm⟩ (by rw [m]; rfl)
  rw [m] at m'
  unfold Sight.said at s
  rw [m'] at s
  obtain rfl := Reply.band.inj s
  rw [q, List.getLast?_concat]
  congr 2
  funext i
  refine (got_only (first_run f ((after_au r).symm.trans (run_au k))) b t c ?_).symm
  rintro v d j ⟨g', D', n, hi⟩
  rw [step_on (grown_of f d) j.to_reflTransGen] at n
  have := on_band_unique n m (after_view j.to_reflTransGen) (q ▸ List.prefix_append _ _)
  rw [this, m] at n
  cases n
  exact ⟨g, D, m', hi⟩
/-- The replies up to some point of the next view are old, or all, or those before a step that takes no round. -/
theorem prefix_next (h : X.Grown u) (t : X.Takes u e y) (q : w <+: (X.next u e y).view) :
    w <+: u.view ∨ w = (X.next u e y).view ∨ skipOf u (stepOn (X.next u e y) w) ≠ [] := by
  by_cases n : u.Ends X.t
  · by_cases c : w.length ≤ u.view.length
    · exact .inl (List.prefix_of_prefix_length_le q (after_view (.single ⟨e, y, t, rfl⟩)) c)
    by_cases c' : w.length = (X.next u e y).view.length
    · exact .inr (.inl (q.eq_of_length c'))
    have m := moves (e := e) (y := y) n
    have l := q.length_le
    have : w.length = (u.view ++ [u.said X.t e]).length := by
      rw [m] at c' l
      rcases skip_cases (u := u) (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) with j | ⟨-, j, -⟩ <;>
        rw [j] at c' l <;> simp at c' l ⊢ <;> omega
    obtain rfl := prefix_eq_of_length q (m ▸ List.prefix_append _ _) this
    refine .inr (.inr fun k => c' ?_)
    rw [m, k, List.append_nil]
  · exact .inl ((stays h t n).1 ▸ q)
/-- No step of a run but Top comes at or before a first view. -/
theorem first_top (f : X.First u) (q : w <+: u.view) (p : stepOn u w = s) (n : Own s) : s = .top := by
  obtain ⟨r, k, p⟩ := own_run p n
  obtain rfl : w = [] := by simpa [open_view (first_run f (run_au k))] using q
  exact p.symm
/-- The gate of an attempt is noted at Low and stays. -/
theorem gate_of (h : X.Grown u) (k : u.key = .inl r) (q : w <+: u.view) (p : stepOn u w = .low a g) :
    r.gates[g]? = some (u.seen a).gate := by
  refine grown_ind (I := fun u => u.key = .inl r → w <+: u.view → stepOn u w = .low a g → r.gates[g]? = some (u.seen a).gate) h
    (fun u f _ q p => ?_) (fun u e y G t ih k q p => ?_) k q p
  · cases first_top f q p trivial
  by_cases m : ∃ g', (X.next u e y).step X.t = .low a g'
  · obtain ⟨g', m⟩ := m
    rw [on_low_unique (w' := (X.next u e y).view) p m q List.prefix_rfl, stepOn_self] at p
    obtain ⟨_, _, _, _, _, _, -, l, -⟩ := spot_shape (u := X.next u e y) (a := a) (g := g) k (by rw [p]; rfl)
    rw [next_gate (u := u) k p]
    simp [l]
  · rw [next_gate_old (not_exists.1 m)]
    rcases prefix_next G t q with c | rfl | c
    · exact ih k c (stepOn_after G (.single ⟨e, y, t, rfl⟩) c ▸ p)
    · exact (m ⟨g, p⟩).elim
    · rw [p] at c; exact (c rfl).elim
/-- The places in doubt are noted at Band and stay. -/
theorem doubt_of (h : X.Grown u) {D} (q : w <+: u.view) (p : stepOn u w = .band a g D) : (u.seen a).doubt = D := by
  refine grown_ind (I := fun u => w <+: u.view → stepOn u w = .band a g D → (u.seen a).doubt = D) h
    (fun u f q p => ?_) (fun u e y G t ih q p => ?_) q p
  · cases first_top f q p trivial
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
        obtain rfl := on_band_unique p m q List.prefix_rfl
        exact (Step.band.inj (m.symm.trans p)).2.2
      · exact old fun n => i (Step.band.inj (n.symm.trans m)).1
    · rename_i m
      exact old (m a g D)
theorem gate (h : X.Grown u) (k : u.key = .inl r) (p : u.step X.t = .low a g ∨ (∃ D, u.step X.t = .band a g D) ∨
    u.step X.t = .commit .second a g ∨ u.step X.t = .commit .third a g) : r.gates[g]? = some (u.seen a).gate := by
  rw [step_run k] at p
  rcases p with p | ⟨D, p⟩ | p | p
  · exact gate_of h k List.prefix_rfl ((on_run k).trans p)
  · obtain ⟨w, V, -, q, m, -⟩ := step_band p
    exact gate_of h k (by simp [q]) ((on_run k).trans m)
  · obtain ⟨w, V, -, q, m, -⟩ := step_commit_second p
    exact gate_of h k (by simp [q]) ((on_run k).trans m)
  · obtain ⟨w, V, x, -, q, m, -⟩ := step_commit_third p
    exact gate_of h k (by simp [q]) ((on_run k).trans m)
end ExactSeeds.Robust.Proof.Sched
