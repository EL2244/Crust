import ExactSeeds.SlotRuns.Proof.SchedBase
/-! Each place and each check stands in one round of a path. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open ExactSeeds.Proof hiding Holds Facts Shape.length
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply}

theorem shape_active (h : Shape X.Γ u.req u.view a g) : u.Active a := by
  obtain ⟨_, _, φ, _, _, _, e, -, -, l, z, -⟩ := h
  refine ⟨l, fun ψ p => ?_⟩
  rw [e] at p
  obtain rfl : φ = ψ := by simpa using p
  exact z
theorem spot_shape (h : spot (u.step X.t) = some (a, g)) : Shape X.Γ u.req u.view a g := step_tail h
theorem one_iff : u.one = true ↔ u.req.attempts.length = 1 := by simp [Sight.one]
theorem short_eq : X.Γ.short u.req = (X.Γ.fast && u.one) := rfl
theorem clock_iff {n : ℕ} : u.clock X.t = some (a, n) ↔
    (u.step X.t = .mark true ∧ u.one = true ∧ X.Γ.fast = false ∧ a = 0 ∧ n = 0) ∨ ∃ g, u.step X.t = .levels a g ∧ n = u.sub + 1 := by
  unfold Sight.clock
  generalize u.step X.t = s
  rcases s with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp
  · exact ⟨fun ⟨h, h'⟩ => ⟨h.1, h.2, h'.1.symm, h'.2.symm⟩, fun ⟨h, h', a, b⟩ => ⟨⟨h, h'⟩, a.symm, b.symm⟩⟩
  · exact fun _ => eq_comm
theorem level_iff {n : ℕ} : u.level X.t c = some (a, n) ↔ c ≠ .long ∧ ∃ i, u.clock X.t = some (a, i) ∧
    i ≤ X.G.levels u.one ∧ n + (X.G.levels u.one + 1) = i + (X.G.blocks u.one c).length := by
  unfold Sight.level
  rcases u.clock X.t with _ | ⟨a', i⟩
  · simp
  · simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h, h', h''⟩, rfl, rfl⟩; exact ⟨h, i, ⟨rfl, rfl⟩, h'', by omega⟩
    · rintro ⟨h, _, ⟨rfl, rfl⟩, h', h''⟩; exact ⟨⟨h, by omega, h'⟩, rfl, by omega⟩
theorem check_iff : u.check X.t = some (k, a) ↔
    (∃ g, u.step X.t = .verdict k a g) ∨ (u.step X.t = .mark true ∧ X.Γ.short u.req = true ∧ k = .early ∧ a = 0) := by
  unfold Sight.check
  generalize u.step X.t = s
  rcases s with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp
  intro _
  constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
/-- A view with a clock belongs to a profile in which check 1 folds. -/
theorem clock_slow (h : X.Grown u) {n : ℕ} (q : u.clock X.t = some (a, n)) : X.Γ.fast = false := by
  rcases clock_iff.1 q with q | ⟨g, q, -⟩
  exacts [q.2.2.1, levels_slow h q]
theorem mark_active (s : u.step X.t = .mark true) (o : u.one = true) : u.Active 0 := by
  obtain ⟨_, _, φ, _, e, a, l, z⟩ := step_mark_true.1 s
  rw [one_iff] at o
  obtain rfl : a = 0 := by omega
  refine ⟨l, fun ψ p => ?_⟩
  rw [e] at p
  obtain rfl : φ = ψ := by simpa using p
  exact z
theorem clock_active {n : ℕ} (q : u.clock X.t = some (a, n)) : u.Active a := by
  rcases clock_iff.1 q with ⟨s, o, -, rfl, -⟩ | ⟨g, s, -⟩
  exacts [mark_active s o, shape_active (spot_shape (g := g) (by rw [s]; rfl))]
theorem holds_lt (p : u.Holds X.t a z) : u.Active a := by
  rcases z with ⟨c, x⟩ | _ | _ <;> [cases c <;> cases x; skip; skip]
  · exact p.2
  · exact p.1
  · exact p.1
  · exact p.1
  · obtain ⟨g, s⟩ := p; exact shape_active (spot_shape (g := g) (by rw [s]; rfl))
  · obtain ⟨g, D, s, -⟩ := p; exact shape_active (spot_shape (g := g) (by rw [s]; rfl))
  · obtain ⟨g, s⟩ := step_tail_release (show u.step X.t = _ from p); exact shape_active s
  · obtain ⟨-, i, q, -⟩ := level_iff.1 p.1; exact clock_active q
  · exact clock_active p.2.1
theorem check_lt (p : u.check X.t = some (k, a)) : u.Active a ∧ ∃ c, u.Tests X.t c := by
  constructor
  · rcases check_iff.1 p with ⟨g, s⟩ | ⟨s, o, -, rfl⟩
    exacts [shape_active (spot_shape (g := g) (by rw [s]; rfl)), mark_active s (one_iff.2 (short_length o))]
  · cases k
    exacts [⟨.two, _, _, p, .top 0 0, trivial⟩, ⟨.two, _, _, p, .top 0 0, trivial⟩, ⟨.long, _, _, p, .low 0, trivial⟩,
      ⟨.long, _, _, p, .band 0, trivial⟩]

/-! ## Steps on one chain of views -/

section Steps
variable {Γ : Profile} {r : RunReq Γ.N} {E : ℕ → Vec 6 ℤ} {w' l : List Reply} {side : Bool}
theorem shift_length (h : step Γ r E w = .shift side) : w.length = if side then 3 else 1 := by
  cases side
  · obtain ⟨_, rfl⟩ := step_shift_false.1 h; rfl
  · obtain ⟨_, _, _, rfl, -⟩ := step_shift_true.1 h; rfl
theorem mark_length (h : step Γ r E w = .mark side) : w.length = if side then 4 else 2 := by
  cases side
  · obtain ⟨_, _, rfl⟩ := step_mark_false.1 h; rfl
  · obtain ⟨_, _, _, _, rfl, -⟩ := step_mark_true.1 h; rfl
theorem spot_length (h : spot (step Γ r E w) = some (a, g)) : 5 ≤ w.length := (step_tail h).length
/-- The levels of an attempt come first among its steps after the last Mark. -/
theorem levels_first (h : step Γ r E w = .levels a g) (h' : spot (step Γ r E w') = some (a, g')) (p : w <+: l) (p' : w' <+: l) :
    w <+: w' ∧ (w = w' → step Γ r E w' = .levels a g) := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at (late_of_spot h')
  obtain ⟨rfl, rfl⟩ := H'.spot h'
  cases H
  obtain ⟨rfl, -⟩ := A.unique A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p') (.inl rfl)
  exact ⟨by simp, fun e => e ▸ h⟩
theorem levels_unique (h : step Γ r E w = .levels a g) (h' : step Γ r E w' = .levels a g') (p : w <+: l) (p' : w' <+: l) : w = w' :=
  (levels_first h (by rw [h']; rfl) p p').1.eq_of_length_le (levels_first h' (by rw [h]; rfl) p' p).1.length_le
theorem side_unique {side' : Bool} {P : Part} (h : OnSide side P) (h' : OnSide side' P) : side = side' := by
  cases side <;> cases side' <;> simp_all [OnSide]
end Steps
theorem sub_zero (h : X.Grown u) {s} (e : u.step X.t = s) (n : lastOf X.G u.one s = 0) : u.sub = 0 := by
  have := sub_le h
  rw [e, n] at this
  omega
theorem holds_fetch {x i} : u.Holds X.t a (.plain .short (.fetch x i)) ↔ u.Active a ∧
    ((u.step X.t = .shift true ∧ X.Γ.fast = true ∧ x.1 = .low) ∨
      (∃ side, u.step X.t = .shift side ∧ X.Γ.fast = false ∧ u.sub = 0 ∧ OnSide side x.1) ∨
      (u.step X.t = .mark true ∧ X.Γ.fast = true ∧ u.one = false ∧ x.1 ≠ .low) ∨
      ∃ a' g, u.step X.t = .low a' g ∧ X.Γ.fast = true ∧ u.one = true ∧ x.1 ≠ .low) := by
  refine and_congr_right fun _ => ?_
  generalize u.step X.t = s
  cases s <;> cases X.Γ.fast <;> simp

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
  ⟨(low_unique ((step_on h p).symm.trans s) ((step_on h' p').symm.trans s') (after_view p) (after_view p') (.inl rfl)).1,
    (sub_zero h s rfl).trans (sub_zero h' s' rfl).symm⟩
theorem levels_same (s : u.step X.t = .levels a g) (s' : u'.step X.t = .levels a g') : u.view = u'.view :=
  levels_unique ((step_on h p).symm.trans s) ((step_on h' p').symm.trans s') (after_view p) (after_view p')
end Two
/-- Two views before one view with the same clock have the same replies and round. -/
theorem clock_same (h : X.Grown u) (h' : X.Grown u') (p : X.After u v) (p' : X.After u' v) {n : ℕ}
    (q : u.clock X.t = some (a, n)) (q' : u'.clock X.t = some (a, n)) : u.view = u'.view ∧ u.sub = u'.sub := by
  rcases clock_iff.1 q with ⟨s, -, -, -, n0⟩ | ⟨g, s, n0⟩ <;> rcases clock_iff.1 q' with ⟨s', -, -, -, n1⟩ | ⟨g', s', n1⟩
  · exact mark_same h h' p p' s s'
  · omega
  · omega
  · exact ⟨levels_same h h' p p' s s', by omega⟩
/-- The clock of an attempt rises along a path. -/
theorem clock_rises (h : X.Grown u) (p : TransGen X.Follows u v) {n n' : ℕ} (q : u.clock X.t = some (a, n))
    (q' : v.clock X.t = some (a, n')) : n < n' := by
  have A := p.to_reflTransGen
  have G := grown_after h A
  have R := rises p
  rcases clock_iff.1 q with ⟨s, -, -, -, n0⟩ | ⟨g, s, n0⟩ <;> rcases clock_iff.1 q' with ⟨s', -, -, -, n1⟩ | ⟨g', s', n1⟩
  · obtain ⟨e, e'⟩ := mark_same h G A .refl s s'
    rw [e] at R; omega
  · omega
  · have := spot_length (show spot (u.step X.t) = some (a, g) by rw [s]; rfl)
    have := mark_length s'
    have := (after_view A).length_le
    simp at *; omega
  · rw [levels_same h G A .refl s s'] at R; omega
/-- Two views before one view that hold the same place have the same replies and round. -/
theorem holds_same (h : X.Grown u) (h' : X.Grown u') (p : X.After u v) (p' : X.After u' v) (q : u.Holds X.t a z)
    (q' : u'.Holds X.t a z) : u.view = u'.view ∧ u.sub = u'.sub := by
  have o : u.one = u'.one := (after_one p).symm.trans (after_one p')
  rcases z with ⟨c, x⟩ | _ | _ <;> [cases c <;> cases x; skip; skip]
  · exact ⟨(step_top.1 q.1).trans (step_top.1 q'.1).symm, (sub_zero h q.1 rfl).trans (sub_zero h' q'.1 rfl).symm⟩
  · obtain ⟨-, side, s, n⟩ := q
    obtain ⟨-, side', s', n'⟩ := q'
    obtain rfl := side_unique n n'
    exact mark_same h h' p p' s s'
  · rcases (holds_fetch.1 q).2 with ⟨s, f, n⟩ | ⟨side, s, f, b, n⟩ | ⟨s, f, b, n⟩ | ⟨i, g, s, f, b, n⟩ <;>
      rcases (holds_fetch.1 q').2 with ⟨s', f', n'⟩ | ⟨side', s', f', b', n'⟩ | ⟨s', f', b', n'⟩ | ⟨i', g', s', f', b', n'⟩ <;>
      try first | exact absurd (f.symm.trans f') (by decide) | exact absurd n n' | exact absurd n' n |
        exact absurd (b.symm.trans (o.trans b')) (by decide)
    · exact ⟨shift_same p p' s s', (sub_zero h s (by simp [lastOf, f])).trans (sub_zero h' s' (by simp [lastOf, f])).symm⟩
    · obtain rfl := side_unique n n'
      exact ⟨shift_same p p' s s', b.trans b'.symm⟩
    · exact mark_same h h' p p' s s'
    · have l := (shape_active (spot_shape (u := u) (a := i) (g := g) (by rw [s]; rfl))).1
      have l' := (shape_active (spot_shape (u := u') (a := i') (g := g') (by rw [s']; rfl))).1
      rw [one_iff.1 b] at l
      rw [one_iff.1 b'] at l'
      obtain rfl : i = i' := by omega
      exact low_same h h' p p' s s'
  · obtain ⟨-, b, side, s, n⟩ := q
    obtain ⟨-, b', side', s', n'⟩ := q'
    obtain rfl := side_unique n n'
    refine ⟨shift_same p p' s s', ?_⟩
    cases f : X.Γ.fast
    · simp only [f, Bool.false_eq_true, false_or] at b b'
      exact b.trans b'.symm
    · exact (sub_zero h s (by simp [lastOf, f])).trans (sub_zero h' s' (by simp [lastOf, f])).symm
  · obtain ⟨g, s⟩ := q
    obtain ⟨g', s'⟩ := q'
    exact low_same h h' p p' s s'
  · obtain ⟨g, D, s, -⟩ := q
    obtain ⟨g', D', s', -⟩ := q'
    exact ⟨(band_unique ((step_on h p).symm.trans s) ((step_on h' p').symm.trans s') (after_view p) (after_view p') (.inl rfl)).1,
      (sub_zero h s rfl).trans (sub_zero h' s' rfl).symm⟩
  · exact ⟨release_unique ((step_on h p).symm.trans q) ((step_on h' p').symm.trans q') (after_view p) (after_view p'),
      (sub_zero h q rfl).trans (sub_zero h' q' rfl).symm⟩
  · obtain ⟨-, i, k, -, n⟩ := level_iff.1 q.1
    obtain ⟨-, i', k', -, n'⟩ := level_iff.1 q'.1
    rw [← o] at n'
    obtain rfl : i = i' := by omega
    exact clock_same h h' p p' k k'
  · exact clock_same h h' p p' q.2.1 (o ▸ q'.2.1)
theorem once (h : X.Grown u) (p : TransGen X.Follows u v) (q : u.Holds X.t a z) : ¬ v.Holds X.t a z := fun q' => by
  have := holds_same h (grown_after h p.to_reflTransGen) p.to_reflTransGen .refl q q'
  have := rises p
  have := congrArg List.length ‹_ ∧ _›.1
  omega
theorem check_once (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (k, a)) (q' : v.check X.t = some (k', a))
    (e : position k = position k') : u = v := by
  have G := grown_after h p
  rcases check_iff.1 q with ⟨g, s⟩ | ⟨s, b, rfl, rfl⟩ <;> rcases check_iff.1 q' with ⟨g', s'⟩ | ⟨s', b', rfl, n⟩
  · obtain rfl : k = k' := by
      cases k <;> cases k' <;> first | rfl | exact absurd s (not_early h) | exact absurd s' (not_early G) | exact absurd e (by decide)
    have := (verdict_unique ((step_on h p).symm.trans s) s' (after_view p) List.prefix_rfl (.inl rfl)).1
    exact same p (by rw [this]) (by rw [sub_zero G s' rfl]; exact Nat.zero_le _)
  · exact same p (by rw [mark_length s']; exact (spot_length (show spot (u.step X.t) = some (a, g) by rw [s]; rfl)).trans' (by simp))
      (by rw [sub_zero G s' rfl]; exact Nat.zero_le _)
  · cases k' <;> first | exact absurd s' (not_early G) | exact absurd e (by decide) | skip
    have := step_first s'
    rw [after_req p, b] at this
    exact absurd this (by decide)
  · exact same p (by rw [mark_length s', mark_length s]) (by rw [sub_zero G s' rfl]; exact Nat.zero_le _)
theorem clock_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (k, a)) (i) : v.clock X.t ≠ some (a, i) := fun t => by
  have f := clock_slow (grown_after h p) t
  rcases check_iff.1 q with ⟨g, s⟩ | ⟨-, b, -⟩
  · have sp : spot (stepOn v u.view) = some (a, g) := by rw [← step_on h p, s]; rfl
    rcases clock_iff.1 t with ⟨s', -⟩ | ⟨g', s', -⟩
    · have := spot_length sp
      have := mark_length s'
      have := (after_view p).length_le
      simp at *; omega
    · have l := levels_first s' sp List.prefix_rfl (after_view p)
      have := l.2 (l.1.eq_of_length_le (after_view p).length_le)
      exact absurd (s.symm.trans ((step_on h p).trans this)) (by simp)
  · simp [short_eq, f] at b
theorem levels_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (k, a)) (n m) : ¬ v.Holds X.t a (.level c n m) := fun q' =>
  let ⟨_, i, t, _⟩ := level_iff.1 q'.1; clock_end h p q i t
theorem opened_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (k, a)) (n) : ¬ v.Holds X.t a (.opened c n) := fun q' =>
  clock_end h p q _ q'.2.1
end ExactSeeds.SlotRuns.Proof.Sched
