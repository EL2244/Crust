import ExactSeeds.Robust.Proof.Sched
import ExactSeeds.Robust.Proof.RulesChain
import ExactSeeds.Robust.Proof.SchedTruthForms
/-! What the public part of an attempt keeps along a path. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Lasting
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {u v w : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a b g i j n : ℕ} {z : X.G.Spot} {k : Check} {c : Rg}
  {r : Request X.Γ}

/-! ## Steps, clocks and levels of one view -/

theorem step_run (q : u.key = .inl r) : u.step X.t = r.step (u.hints X.t) u.view := by
  unfold Sight.key at q
  unfold Sight.step
  cases h : u.task <;> rw [h] at q <;> cases q
  rfl
theorem step_audit {l} (q : u.key = .inr l) : (u.view = [] ∧ u.step X.t = .levels 0 0) ∨ u.step X.t = .commit .first 0 0 ∨
    u.step X.t = .reveal .first 0 0 ∨ u.step X.t = .stop := by
  unfold Sight.key at q
  unfold Sight.step
  cases h : u.task <;> rw [h] at q <;> cases q
  rcases u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp
theorem run_of (n : u.au ≠ true) : ∃ r, u.key = .inl r := by
  rcases h : u.key with r | l
  exacts [⟨r, rfl⟩, (n (au_iff.2 ⟨l, h⟩)).elim]
theorem top_view (h : u.step X.t = .top) : u.view = [] := by
  rcases q : u.key with r | l
  · exact step_top.1 (step_run q ▸ h)
  · simpa [h] using step_audit q
theorem shift_len {side : Bool} (h : u.step X.t = .shift side) : u.view.length = if side then 3 else 1 := by
  rcases q : u.key with r | l
  · rw [step_run q] at h
    cases side
    · obtain ⟨_, e⟩ := step_shift_false.1 h; rw [e]; rfl
    · obtain ⟨_, _, _, e, -⟩ := step_shift_true.1 h; rw [e]; rfl
  · simpa [h] using step_audit q
theorem mark_len {side : Bool} (h : u.step X.t = .mark side) : u.view.length = if side then 4 else 2 := by
  rcases q : u.key with r | l
  · rw [step_run q] at h
    cases side
    · obtain ⟨_, _, e⟩ := step_mark_false.1 h; rw [e]; rfl
    · obtain ⟨_, _, _, _, e, -⟩ := step_mark_true.1 h; rw [e]; rfl
  · simpa [h] using step_audit q
theorem side_eq {b b' : Bool} {P : Part} (h : OnSide b P) (h' : OnSide b' P) : b = b' := by
  unfold OnSide at h h'
  cases b <;> cases b' <;> simp_all
/-- The places modulo p end with the third reply, and those on bits with the fourth. -/
theorem short_len {x} (q : u.Holds X.t a (.plain .short x)) : u.view.length ≤ 3 := by
  have : ∃ side, u.step X.t = .shift side := by cases x <;> exact let ⟨side, h, _⟩ := q.2.2; ⟨side, h⟩
  obtain ⟨side, h⟩ := this
  rw [shift_len h]; split <;> omega
theorem two_len {x} (q : u.Holds X.t a (.plain .two x)) : u.view.length ≤ 4 := by
  cases x with
  | top k i => rw [top_view q.1]; simp
  | mark x => obtain ⟨-, side, h, -⟩ := q; rw [mark_len h]; split <;> omega
theorem clock_cases (q : u.clock X.t = some (a, i)) : (u.step X.t = .mark true ∧ u.mode = .one ∧ i = 0) ∨
    ∃ g, u.step X.t = .levels a g ∧ i = u.sub + 1 := by
  unfold Sight.clock at q
  split at q
  · split_ifs at q with m
    cases q
    exact .inl ⟨‹_›, m, rfl⟩
  · cases q
    exact .inr ⟨_, ‹_›, rfl⟩
  · cases q
theorem test_blocks : (u.test k a).blocks c = X.G.blocks #u.O u.mode c := by
  unfold Test.blocks Sight.test Sight.mode
  cases u.task <;> rfl
theorem test_au : (u.test k a).au = u.au := by
  unfold Test.au Sight.test Sight.au Sight.mode
  cases u.task <;> rfl
theorem level_clock (h : u.level X.t c = some (a, n)) : c ≠ .long ∧ ∃ i, u.clock X.t = some (a, i) ∧ i ≤ u.levels ∧
    n + (u.levels + 1) = i + (X.G.blocks #u.O u.mode c).length := by
  unfold Sight.level at h
  obtain ⟨⟨a', i⟩, q, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Sight.folding, test_blocks] at h
  split_ifs at h with f
  cases h
  exact ⟨f.1.2.1, i, q, f.2.2, by omega⟩

/-! ## One round -/

theorem next_sub : (X.next u e y).sub = if u.Ends X.t then 0 else u.sub + 1 := rfl
theorem next_z : ((X.next u e y).seen a).z c n = if u.level X.t c = some (a, n) then (y.2 c).2 else (u.seen a).z c n := rfl
theorem next_c (h : u.au = true) : ((X.next u e y).seen a).c = (u.seen a).c := by
  show (if u.au then ((u.seen a).ct, (u.seen a).c) else X.ch u e a).2 = _
  rw [if_pos h]
theorem next_wt (h : ∀ i, (X.next u e y).clock X.t = some (a, i) → i ≤ u.levels →
    u.levels + 1 ≠ i + (X.G.blocks #u.O u.mode c).length) : ((X.next u e y).seen a).wt c = (u.seen a).wt c := by
  refine if_neg fun q => ?_
  obtain ⟨-, i, q, l, m⟩ := level_clock q
  exact h i q l ((Nat.zero_add _).symm.trans m)
theorem next_gate (h : ∀ g, (X.next u e y).step X.t ≠ .low a g) : ((X.next u e y).seen a).gate = (u.seen a).gate := by
  simp only [Setup.next, Sight.next, Sight.arm]
  split
  · rename_i s _
    exact if_neg fun n => by subst n; exact h _ s
  · rfl
theorem next_doubt (h : ∀ g D, (X.next u e y).step X.t ≠ .band a g D) : ((X.next u e y).seen a).doubt = (u.seen a).doubt := by
  have : ((X.next u e y).seen a).doubt = match (X.next u e y).step X.t with
    | .band a' _ D => if a = a' then D else (u.seen a).doubt
    | _ => (u.seen a).doubt := rfl
  rw [this]
  split
  · rename_i s
    exact if_neg fun n => h _ _ (n ▸ s)
  · rfl

/-! ## Paths -/

theorem grown_after (h : X.Grown u) (p : X.After u v) : X.Grown v := let ⟨u₀, f, q⟩ := h; ⟨u₀, f, q.trans p⟩
theorem after_len (p : X.After u v) : u.view.length ≤ v.view.length := (after_view p).length_le
theorem rises_one (p : X.Follows u v) : u.view.length < v.view.length ∨ (¬ u.Ends X.t ∧ u.sub < v.sub) := by
  obtain ⟨e, y, -, rfl⟩ := p
  by_cases n : u.Ends X.t
  · left
    simp [next_view, Sight.replies, n]
  · exact .inr ⟨n, by rw [next_sub, if_neg n]; omega⟩
/-- Each round adds a reply to the view or counts on inside its step. -/
theorem rises (p : TransGen X.Follows u v) : u.view.length < v.view.length ∨ (¬ u.Ends X.t ∧ u.sub < v.sub) := by
  induction p with
  | single s => exact rises_one s
  | tail p s ih =>
    have := after_len p.to_reflTransGen
    have := after_len (.single s)
    rcases ih with l | ⟨n, l⟩
    · left; omega
    · rcases rises_one s with l' | ⟨-, l'⟩
      · left; omega
      · exact .inr ⟨n, by omega⟩
theorem named (p : X.After u v) (a : ℕ) : Named (u.seen a) (v.seen a) :=
  let ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := after_names p a; ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩
/-- The challenge stays in an audit, and in a run after the reply to Top. -/
theorem chal_stays (h : X.Grown u) (p : X.After u v) (n : u.au = true ∨ u.view ≠ []) (a : ℕ) : (v.seen a).c = (u.seen a).c := by
  by_cases q : u.au = true
  · induction p with
    | refl => rfl
    | tail p s ih => obtain ⟨e, y, -, rfl⟩ := s; rw [next_c ((after_key p).2.2.2.2.1.trans q), ih]
  · obtain ⟨r, k⟩ := run_of q
    have e := (grown_after h p).chal ((after_key p).1.trans k) a
    obtain ⟨t, m⟩ := after_view p
    rw [← m, List.head?_append_of_ne_nil _ (n.resolve_left q), ← h.chal k a] at e
    exact congrArg Prod.snd e
theorem step_after (h : X.Grown u) (p : X.After u v) (q : u.key = .inl r) (n : u.view ≠ []) :
    v.step X.t = r.step (u.hints X.t) v.view := by
  rw [step_run ((after_key p).1.trans q)]
  congr 1
  funext a
  simp only [Sight.hints, chal_stays h p (.inr n)]
theorem got_stays (p : X.After u v) (n : ∀ w, X.After u w → ¬ w.Holds X.t a z) : (v.seen a).got z = (u.seen a).got z :=
  got_same p fun w r _ => n w r
theorem z_stays (p : X.After u v) (m : ∀ w, X.After u w → w.level X.t c ≠ some (a, n)) : (v.seen a).z c n = (u.seen a).z c n := by
  induction p with
  | refl => rfl
  | tail p s ih => obtain ⟨e, y, -, rfl⟩ := s; rw [next_z, if_neg (m _ p), ih]
theorem gate_stays (p : X.After u v) (m : ∀ w g, TransGen X.Follows u w → w.step X.t ≠ .low a g) : (v.seen a).gate = (u.seen a).gate := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    have := fun g => m _ g (.tail' p s)
    obtain ⟨e, y, -, rfl⟩ := s
    rw [next_gate this, ih]
theorem doubt_stays (p : X.After u v) (m : ∀ w g D, TransGen X.Follows u w → w.step X.t ≠ .band a g D) :
    (v.seen a).doubt = (u.seen a).doubt := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    have := fun g D => m _ g D (.tail' p s)
    obtain ⟨e, y, -, rfl⟩ := s
    rw [next_doubt this, ih]
theorem after_levels (p : X.After u v) : v.levels = u.levels ∧ X.G.blocks #v.O v.mode c = X.G.blocks #u.O u.mode c := by
  obtain ⟨-, o, -, m, -⟩ := after_key p
  simp only [Sight.levels, o, m, and_self]
theorem wt_stays (p : X.After u v) (m : ∀ w i, TransGen X.Follows u w → w.clock X.t = some (a, i) → i ≤ u.levels →
    u.levels + 1 ≠ i + (X.G.blocks #u.O u.mode c).length) : (v.seen a).wt c = (u.seen a).wt c := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    have := fun i => m _ i (.tail' p s)
    obtain ⟨e, y, -, rfl⟩ := s
    rw [next_wt (by rwa [(after_levels (c := c) p).1, (after_levels p).2]), ih]
/-- The rounds of the levels on one attempt count up. -/
theorem clock_rises (h : X.Grown u) (p : TransGen X.Follows u v) (q : u.clock X.t = some (a, i)) (q' : v.clock X.t = some (a, j)) :
    i < j := by
  have l := after_len p.to_reflTransGen
  rcases clock_cases q with ⟨s, -, rfl⟩ | ⟨g, s, rfl⟩ <;> rcases clock_cases q' with ⟨s', -, rfl⟩ | ⟨g', s', rfl⟩
  · rcases rises p with m | ⟨m, -⟩
    · rw [mark_len s, mark_len s'] at m; omega
    · exact (m (by simp [Sight.Ends, s])).elim
  · omega
  · rcases k : u.key with r | _
    · have := (step_tail (a := a) (g := g) (by rw [← step_run k, s]; rfl)).length
      rw [mark_len s'] at l
      simp at l; omega
    · simpa [s'] using step_audit ((after_key p.to_reflTransGen).1.trans k)
  · have e : u.view = v.view := by
      rcases k : u.key with r | _
      · rw [step_run k] at s
        have := (step_tail (a := a) (g := g) (by rw [s]; rfl)).length
        rw [step_after h p.to_reflTransGen k (by rintro e; simp [e] at this)] at s'
        exact (levels_unique s s' (after_view p.to_reflTransGen) List.prefix_rfl (.inl rfl)).1
      · have e := step_audit k
        have e' := step_audit ((after_key p.to_reflTransGen).1.trans k)
        simp only [s, s', reduceCtorEq, or_false] at e e'
        rw [e.1, e'.1]
    rcases rises p with m | ⟨-, m⟩
    · rw [e] at m; omega
    · omega
end ExactSeeds.Robust.Proof.Lasting
