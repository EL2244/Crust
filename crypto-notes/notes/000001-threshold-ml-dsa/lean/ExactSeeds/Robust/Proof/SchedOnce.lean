import ExactSeeds.Robust.Proof.SchedBase
/-! Each place stands in one round of a path. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

theorem shape_active (q : u.key = .inl r) (h : Shape r u.view a g) : u.Active a := by
  obtain ⟨_, _, φ, _, _, _, e, -, l, z, -⟩ := h
  refine (active_iff q).2 ⟨l, fun ψ p => ?_⟩
  rw [e] at p
  obtain rfl : φ = ψ := by simpa using p
  exact z
theorem spot_shape (q : u.key = .inl r) (h : spot (u.step X.t) = some (a, g)) : Shape r u.view a g := step_tail (step_run q ▸ h)
theorem spot_active (q : u.key = .inl r) (h : spot (u.step X.t) = some (a, g)) : u.Active a := shape_active q (spot_shape q h)
theorem mark_active (s : u.step X.t = .mark true) (o : u.mode = .one) : u.Active 0 := by
  obtain ⟨r, q, s⟩ := step_own s trivial
  obtain ⟨_, _, φ, _, e, a, l, z⟩ := step_mark_true.1 s
  rw [run_one q] at o
  obtain rfl : a = 0 := by omega
  refine (active_iff q).2 ⟨l, fun ψ p => ?_⟩
  rw [e] at p
  obtain rfl : φ = ψ := by simpa using p
  exact z
theorem clock_active {n : ℕ} (k : u.key = .inl r) (q : u.clock X.t = some (a, n)) : u.Active a := by
  rcases clock_iff.1 q with ⟨s, o, rfl, -⟩ | ⟨g, s, -⟩
  exacts [mark_active s o, spot_active (g := g) k (by rw [s]; rfl)]
theorem clock_audit {n : ℕ} (k : u.key = .inr l) (q : u.clock X.t = some (a, n)) : a = 0 ∧ u.view = [] := by
  rcases clock_iff.1 q with ⟨s, -⟩ | ⟨g, s, -⟩
  · obtain ⟨r, q, -⟩ := step_own s trivial
    cases k.symm.trans q
  · have := audit_levels.1 ((step_audit k).symm.trans s)
    exact ⟨this.2.1, this.1⟩
/-- The places of Table 2 stand in runs, on attempts with no mark. -/
theorem plain_active {x} (p : u.Holds X.t a (.plain c x)) : u.Active a := by
  cases c <;> cases x
  · exact p.2
  · exact p.1
  · exact p.1
  · exact p.1
  · obtain ⟨g, s⟩ := p
    obtain ⟨r, q, -⟩ := step_own s trivial
    exact spot_active (g := g) q (by rw [s]; rfl)
  · obtain ⟨g, D, s, -⟩ := p
    obtain ⟨r, q, -⟩ := step_own s trivial
    exact spot_active (g := g) q (by rw [s]; rfl)
  · obtain ⟨r, q, s⟩ := step_own (show u.step X.t = _ from p) trivial
    obtain ⟨g, s⟩ := step_tail_release s
    exact shape_active q s
theorem holds_active (q : u.key = .inl r) (p : u.Holds X.t a z) : u.Active a := by
  by_cases n : ∀ c x, z ≠ .plain c x
  · obtain ⟨i, k⟩ := (holds_clock p n).1
    exact clock_active q k
  · simp only [ne_eq, not_forall, not_not] at n
    obtain ⟨c, x, rfl⟩ := n
    exact plain_active p
theorem holds_audit (q : u.key = .inr l) (p : u.Holds X.t a z) : a = 0 ∧ X.Masked z ∧ ∀ c x, z ≠ .plain c x := by
  have n : ∀ c x, z ≠ .plain c x := by
    rintro c x rfl
    obtain ⟨r, k⟩ := active_run (plain_active p)
    cases q.symm.trans k
  obtain ⟨i, k⟩ := (holds_clock p n).1
  refine ⟨(clock_audit q k).1, ?_, n⟩
  rcases z with ⟨c, x⟩ | _ | _
  exacts [(n c x rfl).elim, trivial, trivial]

/-! ## Steps on one chain of views -/

section Steps
variable {w' b : List Reply} {side : Bool}
theorem top_nil (h : stepOn v w = .top) : w = [] := let ⟨_, _, s⟩ := own_run h trivial; step_top.1 s
theorem shift_length (h : stepOn v w = .shift side) : w.length = if side then 3 else 1 := by
  obtain ⟨r, -, h⟩ := own_run h trivial
  cases side
  · obtain ⟨_, rfl⟩ := step_shift_false.1 h; rfl
  · obtain ⟨_, _, _, rfl, -⟩ := step_shift_true.1 h; rfl
theorem mark_length (h : stepOn v w = .mark side) : w.length = if side then 4 else 2 := by
  obtain ⟨r, -, h⟩ := own_run h trivial
  cases side
  · obtain ⟨_, _, rfl⟩ := step_mark_false.1 h; rfl
  · obtain ⟨_, _, _, _, rfl, -⟩ := step_mark_true.1 h; rfl
theorem spot_length (q : v.key = .inl r) (h : spot (stepOn v w) = some (a, g)) : 5 ≤ w.length := (step_tail (on_run q ▸ h)).length
/-- The levels of an attempt come first among its steps after the last Mark. -/
theorem levels_first (h : stepOn v w = .levels a g) (h' : spot (stepOn v w') = some (a, g')) (p : w <+: b) (p' : w' <+: b) : w <+: w' := by
  rcases q : v.key with r | l
  · rw [on_run q] at h h'
    obtain ⟨-, w1, A⟩ := step_levels h
    obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at (late_of_spot h')
    obtain ⟨rfl, rfl⟩ := H'.spot h'
    obtain ⟨rfl, -⟩ := A.unique A' p ((List.prefix_append _ _).trans p') (.inl rfl)
    exact List.prefix_append _ _
  · rw [on_audit q] at h
    rw [(audit_levels.1 h).1]; exact List.nil_prefix
theorem on_levels_unique (h : stepOn v w = .levels a g) (h' : stepOn v w' = .levels a g') (p : w <+: b) (p' : w' <+: b) : w = w' :=
  (levels_first h (by rw [h']; rfl) p p').eq_of_length_le (levels_first h' (by rw [h]; rfl) p' p).length_le
theorem on_low_unique (h : stepOn v w = .low a g) (h' : stepOn v w' = .low a g') (p : w <+: b) (p' : w' <+: b) : w = w' := by
  obtain ⟨r, q, h⟩ := own_run h trivial
  exact (low_unique h ((on_run q).symm.trans h') p p' (.inl rfl)).1
theorem on_band_unique {D D'} (h : stepOn v w = .band a g D) (h' : stepOn v w' = .band a g' D') (p : w <+: b) (p' : w' <+: b) : w = w' := by
  obtain ⟨r, q, h⟩ := own_run h trivial
  exact (band_unique h ((on_run q).symm.trans h') p p' (.inl rfl)).1
theorem on_release_unique (h : stepOn v w = .release a) (h' : stepOn v w' = .release a) (p : w <+: b) (p' : w' <+: b) : w = w' := by
  obtain ⟨r, q, h⟩ := own_run h trivial
  exact release_unique h ((on_run q).symm.trans h') p p'
theorem on_commit_unique (h : stepOn v w = .commit k a g) (h' : stepOn v w' = .commit k a g') (p : w <+: b) (p' : w' <+: b) : w = w' := by
  rcases q : v.key with r | l
  · exact (commit_unique ((on_run q).symm.trans h) ((on_run q).symm.trans h') p p' (.inl rfl)).1
  · rw [on_audit q] at h h'
    exact prefix_eq_of_length p p' ((audit_commit.1 h).1.trans (audit_commit.1 h').1.symm)
theorem side_unique {side' : Bool} {P : Part} (h : OnSide side P) (h' : OnSide side' P) : side = side' := by
  cases side <;> cases side' <;> simp_all [OnSide]
end Steps

section Two
variable (h : X.Grown u) (h' : X.Grown u') (p : X.After u v) (p' : X.After u' v)
include p p'
theorem view_same (l : u.view.length = u'.view.length) : u.view = u'.view := prefix_eq_of_length (after_view p) (after_view p') l
theorem shift_same {side} (s : u.step X.t = .shift side) (s' : u'.step X.t = .shift side) : u.view = u'.view :=
  view_same p p' ((shift_length s).trans (shift_length s').symm)
include h h'
theorem mark_same {side} (s : u.step X.t = .mark side) (s' : u'.step X.t = .mark side) : u.view = u'.view ∧ u.sub = u'.sub :=
  ⟨view_same p p' ((mark_length s).trans (mark_length s').symm), (sub_zero h s rfl).trans (sub_zero h' s' rfl).symm⟩
theorem low_same (s : u.step X.t = .low a g) (s' : u'.step X.t = .low a g') : u.view = u'.view ∧ u.sub = u'.sub :=
  ⟨on_low_unique ((step_on h p).symm.trans s) ((step_on h' p').symm.trans s') (after_view p) (after_view p'),
    (sub_zero h s rfl).trans (sub_zero h' s' rfl).symm⟩
theorem levels_same (s : u.step X.t = .levels a g) (s' : u'.step X.t = .levels a g') : u.view = u'.view :=
  on_levels_unique ((step_on h p).symm.trans s) ((step_on h' p').symm.trans s') (after_view p) (after_view p')
end Two
/-- Two views before one view with the same clock have the same replies and round. -/
theorem clock_same (h : X.Grown u) (h' : X.Grown u') (p : X.After u v) (p' : X.After u' v) {n : ℕ}
    (q : u.clock X.t = some (a, n)) (q' : u'.clock X.t = some (a, n)) : u.view = u'.view ∧ u.sub = u'.sub := by
  rcases clock_iff.1 q with ⟨s, -, -, n0⟩ | ⟨g, s, n0⟩ <;> rcases clock_iff.1 q' with ⟨s', -, -, n1⟩ | ⟨g', s', n1⟩
  · exact mark_same h h' p p' s s'
  · omega
  · omega
  · exact ⟨levels_same h h' p p' s s', by omega⟩
/-- No step on an attempt and a gate comes before the last Mark. -/
theorem spot_not_mark {side} (p : X.After u v) (s : spot (u.step X.t) = some (a, g)) : v.step X.t ≠ .mark side := fun s' => by
  obtain ⟨r, q, -⟩ := step_own s' trivial
  have := spot_length ((after_key p).symm.trans q) s
  have := mark_length s'
  have := (after_view p).length_le
  split at * <;> omega
/-- The clock of an attempt rises along a path. -/
theorem clock_rises (h : X.Grown u) (p : TransGen X.Follows u v) {n n' : ℕ} (q : u.clock X.t = some (a, n))
    (q' : v.clock X.t = some (a, n')) : n < n' := by
  have A := p.to_reflTransGen
  have G := grown_after h A
  have R := rises p
  rcases clock_iff.1 q with ⟨s, -, -, n0⟩ | ⟨g, s, n0⟩ <;> rcases clock_iff.1 q' with ⟨s', -, -, n1⟩ | ⟨g', s', n1⟩
  · obtain ⟨e, e'⟩ := mark_same h G A .refl s s'
    rw [e] at R; omega
  · omega
  · exact (spot_not_mark (a := a) (g := g) A (by rw [s]; rfl) s').elim
  · rw [levels_same h G A .refl s s'] at R; omega
/-- Two views before one view that hold the same place have the same replies and round. -/
theorem holds_same (h : X.Grown u) (h' : X.Grown u') (p : X.After u v) (p' : X.After u' v) (q : u.Holds X.t a z)
    (q' : u'.Holds X.t a z) : u.view = u'.view ∧ u.sub = u'.sub := by
  have o : u.task = u'.task := (after_task p).symm.trans (after_task p')
  have shift {side n} (s : u.step X.t = .shift side) (s' : u'.step X.t = .shift side) (b : u.full ∨ u.sub = n) (b' : u'.full ∨ u'.sub = n) :
      u.view = u'.view ∧ u.sub = u'.sub := by
    refine ⟨shift_same p p' s s', ?_⟩
    have f' := (task_eq o).2.2.1.symm
    cases f : u.full <;> rw [f] at f'
    · simp only [f, f', Bool.false_eq_true, false_or] at b b'
      exact b.trans b'.symm
    · exact (sub_zero h s (by simp [lastOf, f])).trans (sub_zero h' s' (by simp [lastOf, f'])).symm
  rcases z with ⟨c, x⟩ | _ | _ <;> [cases c <;> cases x; skip; skip]
  · exact ⟨(top_nil q.1).trans (top_nil q'.1).symm, (sub_zero h q.1 rfl).trans (sub_zero h' q'.1 rfl).symm⟩
  · obtain ⟨-, side, s, n⟩ := q
    obtain ⟨-, side', s', n'⟩ := q'
    obtain rfl := side_unique n n'
    exact mark_same h h' p p' s s'
  · obtain ⟨-, b, side, s, n⟩ := q
    obtain ⟨-, b', side', s', n'⟩ := q'
    obtain rfl := side_unique n n'
    exact shift s s' b b'
  · obtain ⟨-, b, side, s, n⟩ := q
    obtain ⟨-, b', side', s', n'⟩ := q'
    obtain rfl := side_unique n n'
    exact shift s s' b b'
  · obtain ⟨g, s⟩ := q
    obtain ⟨g', s'⟩ := q'
    exact low_same h h' p p' s s'
  · obtain ⟨g, D, s, -⟩ := q
    obtain ⟨g', D', s', -⟩ := q'
    exact ⟨on_band_unique ((step_on h p).symm.trans s) ((step_on h' p').symm.trans s') (after_view p) (after_view p'),
      (sub_zero h s rfl).trans (sub_zero h' s' rfl).symm⟩
  · exact ⟨on_release_unique ((step_on h p).symm.trans q) ((step_on h' p').symm.trans q') (after_view p) (after_view p'),
      (sub_zero h q rfl).trans (sub_zero h' q' rfl).symm⟩
  · obtain ⟨-, i, k, -, n⟩ := level_iff.1 q.2.1
    obtain ⟨-, i', k', -, n'⟩ := level_iff.1 q'.2.1
    rw [← blocks_eq o, ← (task_eq o).2.2.2.2.2.2] at n'
    obtain rfl : i = i' := by omega
    exact clock_same h h' p p' k k'
  · exact clock_same h h' p p' q.2.1 ((task_eq o).2.2.2.2.2.2 ▸ q'.2.1)
theorem once (h : X.Grown u) (p : TransGen X.Follows u v) (q : u.Holds X.t a z) : ¬ v.Holds X.t a z := fun q' => by
  have := holds_same h (grown_after h p.to_reflTransGen) p.to_reflTransGen .refl q q'
  have := rises p
  have := congrArg List.length ‹_ ∧ _›.1
  omega
/-- A value stays while no round holds its place. -/
theorem got_stays (p : X.After u v) (n : ∀ w, X.After u w → TransGen X.Follows w v → ¬ w.Holds X.t a z) :
    (v.seen a).got z = (u.seen a).got z := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    obtain ⟨e, y, t, rfl⟩ := id s
    rw [next_got, Pi.add_apply, on_zero t (n _ p (.single s)), add_zero]
    exact ih fun w a b => n w a (b.tail s)
end ExactSeeds.Robust.Proof.Sched
