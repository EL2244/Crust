import ExactSeeds.Robust.Proof.Facts
/-! Progress: the schedule of a run on one attempt and of an audit. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Steps
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)

section Request
variable {Γ : Profile} {r : Request Γ} {E : ℕ → Vec 6 ℤ} {v base : List Reply} {w1 : ℕ → Tops} {a g : ℕ}
theorem at_five (one : r.attempts.length = 1) (h : At r E base w1 a g) : base.length = 5 := by
  obtain ⟨s1, φ, s2, φ', bs, k, rest, rfl, B, hk, -⟩ := h
  have l : (r.unmarked [φ, φ']).length ≤ 1 := (List.length_filter_le _ _).trans (by simp [one])
  have := (List.getElem?_eq_some_iff.1 hk).1
  obtain rfl : k = 0 := by omega
  generalize r.unmarked [φ, φ'] = as at B
  generalize List.range r.gates.length = free at B
  cases B
  rfl
theorem levels_five (one : r.attempts.length = 1) (h : r.step E v = .levels a g) : v.length = 5 :=
  let ⟨_, _, A⟩ := step_levels h; at_five one A
theorem length_le (one : r.attempts.length = 1) (h : r.step E v ≠ .stop) : v.length ≤ 14 := by
  by_cases l : Late (r.step E v)
  · obtain ⟨base, hd, w1, a, g, rfl, A, H⟩ := step_at l
    have := at_five one A
    have p : (pre r.short).length ≤ 3 := by unfold pre; split_ifs <;> simp
    generalize r.step E (base ++ hd) = s at H
    cases H <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  · obtain e | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ := step_early rfl l
    · exact (h e).elim
    all_goals simp
theorem shift_length {side} (h : r.step E v = .shift side) : v.length = 1 ∨ v.length = 3 := by
  cases side
  · obtain ⟨_, rfl⟩ := step_shift_false.1 h; exact .inl rfl
  · obtain ⟨_, _, _, rfl, -⟩ := step_shift_true.1 h; exact .inr rfl
/-- A pass never stops a run. -/
theorem pass_goes {k} (h : r.step E v = .reveal k a g) : r.step E (v ++ [.pass]) ≠ .stop := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  rw [List.append_assoc]
  cases H with
  | first c =>
    have := A.step (s := .low a g) (hd := pre r.short) .low
    simp only [pre, c] at this
    exact fun e => by cases this.symm.trans e
  | early c =>
    have := A.step (s := .low a g) (hd := pre r.short) .low
    simp only [pre, c] at this
    exact fun e => by cases this.symm.trans e
  | second V n =>
    rw [List.append_assoc]
    by_cases d : Decided Γ.setting.B (w1 a) (E a) (lift V)
    · exact fun e => by cases (A.step (.decided V n d)).symm.trans e
    · exact fun e => by cases (A.step (.band V n d)).symm.trans e
  | third V m n d b =>
    rw [List.append_assoc]
    exact fun e => by cases (A.step (.banded V m n d b)).symm.trans e
/-- With no mark, the one attempt finds its gate. -/
theorem five_goes (one : r.attempts.length = 1) (gate : r.gates.length = 1) (slot : r.gateSlot 0 = r.slot 0) {w s φ s' φ'}
    (z : φ 0 = 0) (z' : φ' 0 = 0) : r.step E [.tops w, .shifts s, .marks φ, .shifts s', .marks φ'] ≠ .stop := by
  have e : r.unmarked [φ, φ'] = [0] := by simp [Request.unmarked, one, z, z']
  rw [step_five, e, gate, tail_some (g := 0) (by simp [pick, slot])]
  split_ifs <;> exact nofun
end Request

variable {X : Setup} {u : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {r : Request X.Γ} {l : List (Refusal X.Γ)}
theorem next_length (n : u.Ends X.t) : u.view.length + 1 ≤ (X.next u e y).view.length := by
  rw [Sched.moves n]; simp
theorem run_rounds (h : X.Grown u) (q : u.key = .inl r) (one : r.attempts.length = 1) : u.round ≤ u.view.length + u.sub +
    (if 1 < u.view.length then 1 else 0) + (if 3 < u.view.length then 1 else 0) + if 5 < u.view.length then u.levels else 0 := by
  revert q
  refine Sched.grown_ind (I := fun u => u.key = .inl r → u.round ≤ u.view.length + u.sub +
    (if 1 < u.view.length then 1 else 0) + (if 3 < u.view.length then 1 else 0) + if 5 < u.view.length then u.levels else 0) h
    (fun u f q => ?_) fun u e y g t ih q => ?_
  · obtain ⟨m, r, l, -, -, e⟩ := Sched.first_run f (Sched.run_au q)
    rw [e]; exact Nat.zero_le _
  have ih := ih q
  have lv : (X.next u e y).levels = u.levels := rfl
  have rd : (X.next u e y).round = u.round + 1 := rfl
  rw [lv, rd, Sched.next_sub]
  by_cases n : u.Ends X.t
  · have len := next_length (e := e) (y := y) n
    have sub := Sched.sub_le g
    have st := Sched.step_run (u := u) q
    have : u.sub = 0 ∨ (u.sub ≤ 1 ∧ (u.view.length = 1 ∨ u.view.length = 3)) ∨ (u.sub ≤ u.levels ∧ u.view.length = 5) := by
      generalize u.step X.t = s at sub st
      cases s
      case shift => exact .inr (.inl ⟨sub.trans (by unfold Sched.lastOf; dsimp only; split_ifs <;> omega), shift_length st.symm⟩)
      case levels => exact .inr (.inr ⟨sub, levels_five one st.symm⟩)
      all_goals exact .inl (Nat.le_zero.1 sub)
    rw [if_pos n]
    split_ifs at ih ⊢ <;> omega
  · rw [if_neg n, (Sched.stays g t n).1]
    omega
theorem run_round_le (h : X.Grown u) (q : u.key = .inl r) (one : r.attempts.length = 1) (g : u.step X.t ≠ .stop) :
    u.round + 1 ≤ u.levels + 17 := by
  have b := run_rounds h q one
  have sub := Sched.sub_le h
  have st := Sched.step_run q
  have len := length_le one (st ▸ g)
  have : u.sub = 0 ∨ (u.sub ≤ 1 ∧ (u.view.length = 1 ∨ u.view.length = 3)) ∨ (u.sub ≤ u.levels ∧ u.view.length = 5) := by
    generalize u.step X.t = s at sub st
    cases s
    case shift => exact .inr (.inl ⟨sub.trans (by unfold Sched.lastOf; dsimp only; split_ifs <;> omega), shift_length st.symm⟩)
    case levels => exact .inr (.inr ⟨sub, levels_five one st.symm⟩)
    all_goals exact .inl (Nat.le_zero.1 sub)
  split_ifs at b <;> omega
theorem audit_sub (h : X.Grown u) (q : u.key = .inr l) : u.sub = 0 ∨ (u.sub ≤ u.levels ∧ u.view.length = 0) := by
  have sub := Sched.sub_le h
  rw [Sched.step_audit q] at sub
  rcases hv : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [hv] at sub
  exacts [.inr ⟨sub, rfl⟩, .inl (Nat.le_zero.1 sub), .inl (Nat.le_zero.1 sub), .inl (Nat.le_zero.1 sub)]
theorem audit_rounds (h : X.Grown u) (q : u.key = .inr l) : u.round ≤ u.view.length + u.sub + if 0 < u.view.length then u.levels else 0 := by
  revert q
  refine Sched.grown_ind (I := fun u => u.key = .inr l → u.round ≤ u.view.length + u.sub + if 0 < u.view.length then u.levels else 0) h
    (fun u f q => ?_) fun u e y g t ih q => ?_
  · obtain ⟨z, zs, g, e, -⟩ := Sched.first_audit f q
    rw [e]; exact Nat.zero_le _
  have ih := ih q
  have lv : (X.next u e y).levels = u.levels := rfl
  have rd : (X.next u e y).round = u.round + 1 := rfl
  rw [lv, rd, Sched.next_sub]
  by_cases n : u.Ends X.t
  · have len := next_length (e := e) (y := y) n
    have := audit_sub (u := u) g q
    rw [if_pos n]
    split_ifs at ih ⊢ <;> omega
  · rw [if_neg n, (Sched.stays g t n).1]
    omega
theorem audit_length (q : u.key = .inr l) (g : u.step X.t ≠ .stop) : u.view.length ≤ 2 := by
  rw [Sched.step_audit q] at g
  rcases hv : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [hv] at g
  · simp
  · simp
  · simp
  · exact (g rfl).elim
theorem audit_round_le (h : X.Grown u) (q : u.key = .inr l) (g : u.step X.t ≠ .stop) : u.round + 1 ≤ u.levels + 3 := by
  have b := audit_rounds h q
  have := audit_sub h q
  have := audit_length q g
  split_ifs at b <;> omega
theorem audit_stop (h : X.Grown u) (q : u.key = .inr l) (g : u.step X.t ≠ .stop) : (X.next u e y).step X.t = .stop ↔ u.Reveals X.t := by
  have q' : (X.next u e y).key = .inr l := q
  have rv : u.Reveals X.t ↔ u.view.length = 2 := by
    unfold Sight.Reveals
    simp only [Sched.step_audit q, Sched.audit_reveal]
    exact ⟨fun ⟨_, _, _, h, _⟩ => h, fun h => ⟨_, _, _, h, rfl, rfl, rfl⟩⟩
  rw [rv, Sched.step_audit q']
  by_cases n : u.Ends X.t
  · rw [Sched.moves n, Sched.on_audit q']
    rw [Sched.step_audit q] at g
    rcases hv : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rw [hv] at g
    · simp [Sched.auditStep, Sched.skipOf]
    · simp [Sched.auditStep, Sched.skipOf]
    · simp [Sched.auditStep, Sched.skipOf]
    · exact (g rfl).elim
  · rw [Sched.moves_not n, Sched.on_audit q', ← Sched.step_audit q, Sched.skips h, List.append_nil, ← Sched.step_audit q]
    refine iff_of_false g fun k => n (Sched.ends_of rfl ?_)
    obtain ⟨_, _, _, k⟩ := rv.2 k
    rw [k]
    exact ⟨nofun, nofun⟩
/-- A run on one attempt and one gate of its slot stops only at a refusal. -/
theorem stop_refuses (h : X.Grown u) (q : u.key = .inl r) (one : r.attempts.length = 1) (gate : r.gates.length = 1)
    (slot : r.gateSlot 0 = r.slot 0) (t : X.Takes u e y) (s : (X.next u e y).step X.t = .stop) :
    u.Ends X.t ∧ (X.next u e y).view = u.view ++ [u.said X.t e] ∧ r.Refuses ((X.next u e y).hints X.t) u.view (u.said X.t e) 0 := by
  have n : u.Ends X.t := by_contra fun n => t.1.1 ((Sched.stays h t n).2.symm.trans s)
  have vw := Sched.view_back h t s ⟨nofun, nofun, nofun⟩
  refine ⟨n, vw, ?_⟩
  have q' : (X.next u e y).key = .inl r := q
  have st := ((Sched.step_on h (.single ⟨e, y, t, rfl⟩)).trans (Sched.on_run q')).symm
  rw [Sched.step_run q', vw] at s
  generalize (X.next u e y).hints X.t = E at st s ⊢
  have goes := t.1
  unfold Sight.Goes at goes
  unfold Sight.said at s ⊢
  generalize u.step X.t = k at st s goes ⊢
  have zero {a g} (p : spot (r.step E u.view) = some (a, g)) : a = 0 := by
    obtain ⟨_, _, _, _, _, _, -, -, lt, -⟩ := step_tail p
    omega
  rcases k with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨a, g⟩ | ⟨k, a, g⟩ | ⟨k, a, g⟩ | ⟨a, g⟩ | ⟨a, g, D⟩ | a | _ <;> dsimp only at s ⊢
  · rw [step_top.1 st] at s; cases s
  · obtain ⟨w, e⟩ := step_shift_false.1 st
    rw [e] at s; cases s
  · obtain ⟨w, x, φ, e, a, lt, z⟩ := step_shift_true.1 st
    rw [e] at s
    cases (step_mark_true.2 ⟨w, x, φ, _, rfl, a, lt, z⟩).symm.trans s
  · obtain ⟨w, x, e⟩ := step_mark_false.1 st
    rw [e] at s ⊢
    refine refuses_low_part.2 fun z => ?_
    cases (step_shift_true.2 ⟨w, x, _, rfl, 0, by omega, z⟩).symm.trans s
  · obtain ⟨w, x, φ, x', e, a, lt, z⟩ := step_mark_true.1 st
    obtain rfl : a = 0 := by omega
    rw [e] at s ⊢
    exact (refuses_nonce lt).2 ⟨z, fun z' => five_goes one gate slot z z' s⟩
  · cases (Sched.step_tick st).symm.trans s
  · obtain ⟨base, hd, w1, a', g', ev, A, H⟩ := step_at' st trivial
    rw [ev, List.append_assoc] at s
    cases H with
    | commit c => cases (A.step (.first c)).symm.trans s
    | count V c => rw [List.append_assoc] at s; cases (A.step (.second V c)).symm.trans s
    | passes V m c d b => rw [List.append_assoc] at s; cases (A.step (.third V m c d b)).symm.trans s
  · exact (pass_goes st s).elim
  · obtain rfl := zero (by rw [st]; rfl)
    exact (refuses_low st).2 ⟨rfl, by rw [s]; nofun⟩
  · obtain rfl := zero (by rw [st]; rfl)
    exact (refuses_band st).2 ⟨rfl, by rw [s]; nofun⟩
  · exact (goes.2 a rfl).elim
  · exact (goes.1 rfl).elim
/-- With one attempt, a test reads the first position only. -/
theorem test_zero (k) : (u.test k 0).seen 0 = u.seen 0 := by
  rcases q : u.key with r | l
  exacts [Sched.seen_run q 0, Sched.seen_audit q 0]
theorem check_zero {x} (h : X.Grown u) (one : u.count = 1) (q : u.check X.t = some x) : ∃ k, x = u.test k 0 := by
  obtain ⟨-, k, a, lt, rfl, -⟩ := h.check q
  obtain rfl : a = 0 := by omega
  exact ⟨k, rfl⟩
theorem holds_of_mem {c : Rg} {d : X.G.Elem c} {p} (h : p ∈ u.places X.t d) : u.Holds X.t p.1 (.plain c p.2) := by
  cases d
  case packed => exact (mem_filter.1 (mem_filter.1 h).1).2.1
  case summed => exact (mem_filter.1 (mem_filter.1 h).1).2.1
  case bare =>
    unfold Sight.places at h
    dsimp only at h
    split_ifs at h
    exacts [(mem_filter.1 h).2.1, (notMem_empty _ h).elim]
  all_goals exact (notMem_empty _ h).elim
end ExactSeeds.Robust.Proof.Progress.Steps
