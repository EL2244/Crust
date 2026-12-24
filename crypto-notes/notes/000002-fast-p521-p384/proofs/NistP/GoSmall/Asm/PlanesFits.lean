import NistP.GoSmall.Asm.Turns
import NistP.GoSmall.Check.VectorPlanes
import NistP.GoSmall.Check.PlanesTurns
/-! # The arguments that the tasks double and steps accept suit the loops -/
namespace NistP.GoSmall.Asm.Planes
open Trace Trace.Planes

variable {n nD e r : ℕ} {ps cs : List ℕ} {ms u sn} {k : ℕ → ℕ} {args : List ℕ} {T : Trace.Task}

theorem mem_el {i c x : ℕ} : x ∈ (el n i c).cells ↔ ∃ j < n, x = 1032 * j + i := by simp [el, inPlanes, eq_comm]
theorem mem_spills {x} : x ∈ spills ↔ 11352 ≤ x ∧ x < 11552 := by simp [spills, List.mem_range'_1]

theorem task_double (h : task n "double" k args = some T) : ∃ d m pace, args = [d, m, pace] ∧ 0 < m ∧ m ≤ 1032 ∧ d + 8 ≤ 1032 ∧
    T = ⟨[(el n (d + 4) 18, 0), (el n (d + 5) 18, 1), (el n (d + 6) 18, 2), (el n (d + 7) 18, 3)].map fun x => (x.1, .chain (.doubles m) [el n (d + 4) 17, el n (d + 5) 17, el n (d + 6) 17, el n (d + 7) 17] x.2),
      (List.range 4).flatMap (fun i => (el n (d + i) 17).cells) ++ spills, []⟩ := by
  unfold task at h
  split at h <;> (try simp only [String.reduceEq, false_and, and_false, if_false, reduceCtorEq] at h)
  split at h <;> cases h
  rename_i c
  simp only [room, decide_eq_true_eq] at c
  exact ⟨_, _, _, rfl, c.2.2.1, c.2.2.2.1, by omega, rfl⟩

theorem task_steps (h : task n "steps" k args = some T) : ∃ d a b m pace, args = [d, a, b, m, pace] ∧ (0 < m ∧ 0 < a ∧ d + 20 ≤ 1032 ∧ a + m + 4 ≤ 1032 ∧ b + m + 4 ≤ 1032 ∧
      (d + 20 ≤ a - 1 ∨ a + m ≤ d) ∧ (d + 20 ≤ b ∨ b + m + 2 ≤ d)) ∧
    T = ⟨[(el n (d + 15) 17, 0), (el n (d + 16) 17, 1), (el n (d + 17) 16, 2), (el n (d + 18) 17, 3), (el n (d + 19) 17, 4)].map fun x => (x.1, .chain (.turns m)
        ([el n (d + 15) 17, el n (d + 16) 17, el n (d + 17) 17, el n (d + 18) 17, el n (d + 19) 17] ++ (List.range (m + 1)).map (fun j => el n (a - 1 + j) 17) ++ (List.range (m + 1)).map fun j => el n (b + j) 16) x.2),
      (List.range 15).flatMap (fun i => (el n (d + i) 17).cells) ++ spills, Trace.Planes.run n b m⟩ := by
  unfold task at h
  split at h <;> (try simp only [String.reduceEq, false_and, and_false, if_false, reduceCtorEq] at h)
  split at h <;> cases h
  rename_i c
  simp only [room, Trace.Planes.apart, decide_eq_true_eq, Bool.or_eq_true] at c
  exact ⟨_, _, _, _, _, rfl, by omega, rfl⟩

theorem fits_double (hn : n ≤ 11) (h : task n "double" k args = some T) : (loop nD n false e r ps ms cs u sn).Fits nD (12 * 1032) args T ∧ args.getD 1 0 ≤ 1032 := by
  obtain ⟨d, m, pace, rfl, c1, c2, c3, h⟩ := task_double h
  have wr (x) (hx : (∃ j < n, ∃ i < 8, x = 1032 * j + (d + i)) ∨ 11352 ≤ x ∧ x < 11552) : x ∈ T.written := by
    subst h
    simp only [Task.written, List.mem_append, mem_spills, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, mem_el, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
    rcases hx with ⟨j, hj, i, hi, rfl⟩ | hx
    · by_cases q : i < 4
      · exact .inl (.inl ⟨i, q, j, hj, rfl⟩)
      · obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        exacts [.inr (.inl ⟨j, hj, rfl⟩), .inr (.inr (.inl ⟨j, hj, rfl⟩)), .inr (.inr (.inr (.inl ⟨j, hj, rfl⟩))), .inr (.inr (.inr (.inr ⟨j, hj, rfl⟩)))]
    · exact .inl (.inr hx)
  clear h
  refine ⟨⟨rfl, c1, by simp [loop, windows], fun r _ _ x hx q hq => ?_, fun r _ _ x hx y hy w ne q hq q' hq' => ?_, nofun⟩, c2⟩
  · simp only [loop, windows, Bool.false_eq_true, if_false, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [Planes.run, List.mem_map, List.mem_range, List.mem_singleton] at hq <;> (first | obtain ⟨j, hj, rfl⟩ := hq | subst hq) <;>
      simp only [Pane.at, Option.map, Option.getD, List.getD_cons_zero, List.getD_cons_succ] <;> refine ⟨by omega, fun i hi => ?_⟩
    · have := wr _ (.inl ⟨j, hj, i, hi, (by omega : d + 0 + r * 0 - 0 + 1032 * j + i = _)⟩); exact ⟨.inl this, fun _ => this⟩
    · have := wr (0 + 11 * 1032 + r * 0 - 0 + 0 + i) (.inr (by omega)); exact ⟨.inl this, fun _ => this⟩
  · simp only [loop, windows, Bool.false_eq_true, if_false, List.append_nil, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (try exact absurd rfl ne) <;>
      simp only [Planes.run, List.mem_map, List.mem_range, List.mem_singleton] at hq hq' <;> (first | obtain ⟨j, hj, rfl⟩ := hq | subst hq) <;> (first | obtain ⟨j', hj', rfl⟩ := hq' | subst hq') <;>
      simp only [Pane.at, Option.map, Option.getD, List.getD_cons_zero, List.getD_cons_succ] <;> omega

theorem fits_steps (hn : n ≤ 11) (h : task n "steps" k args = some T) : (loop nD n true e r ps ms cs u sn).Fits nD (12 * 1032) args T ∧ args.getD 3 0 ≤ 1032 := by
  obtain ⟨d, a, b, m, pace, rfl, c, h⟩ := task_steps h
  have wr (x) : x ∈ T.written ↔ (∃ j < n, ∃ i < 20, x = 1032 * j + (d + i)) ∨ 11352 ≤ x ∧ x < 11552 := by
    subst h
    simp only [Task.written, List.mem_append, mem_spills, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, mem_el, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
    constructor
    · rintro ((⟨i, hi, j, hj, rfl⟩ | h) | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> first | exact .inr h | exact .inl ⟨j, hj, _, by omega, rfl⟩
    · rintro (⟨j, hj, i, hi, rfl⟩ | h)
      · by_cases q : i < 15
        · exact .inl (.inl ⟨i, q, j, hj, rfl⟩)
        · obtain rfl | rfl | rfl | rfl | rfl : i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
          exacts [.inr (.inl ⟨j, hj, rfl⟩), .inr (.inr (.inl ⟨j, hj, rfl⟩)), .inr (.inr (.inr (.inl ⟨j, hj, rfl⟩))), .inr (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩)))), .inr (.inr (.inr (.inr (.inr ⟨j, hj, rfl⟩))))]
      · exact .inl (.inr h)
  have rd (j) (hj : j < n) (i) : (i < m + 1 → T.Near (1032 * j + (a - 1 + i))) ∧ (i < m + 4 → T.Near (1032 * j + (b + i))) := by
    subst h
    refine ⟨fun hi => .inr (.inl (List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨_, .head _, ?_⟩, (mem_el (c := 17)).2 ⟨j, hj, rfl⟩⟩)), fun hi => .inr (.inr ⟨_, List.mem_map_of_mem (List.mem_range.2 hj), by dsimp only; omega⟩)⟩
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi)))
  clear h
  refine ⟨⟨rfl, c.1, by simp [loop, windows]; omega, fun r r1 r2 x hx q hq => ?_, fun r r1 r2 x hx y hy w ne q hq q' hq' => ?_, fun r r1 r2 x hx => ?_⟩, by simp; omega⟩ <;> replace r2 : r ≤ m := r2
  · simp only [loop, windows, if_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [Planes.run, List.mem_map, List.mem_range, List.mem_singleton] at hq <;> (first | obtain ⟨j, hj, rfl⟩ := hq | subst hq) <;>
      simp only [Pane.at, Option.map, Option.getD, List.getD_cons_zero, List.getD_cons_succ] <;> refine ⟨by omega, fun i hi => ?_⟩
    · have := (wr _).2 (.inl ⟨j, hj, i, hi, (by omega : d + 0 + r * 0 - 0 + 1032 * j + i = _)⟩); exact ⟨.inl this, fun _ => this⟩
    · have := (wr (0 + 11 * 1032 + r * 0 - 0 + 0 + i)).2 (.inr (by omega)); exact ⟨.inl this, fun _ => this⟩
    · exact ⟨by have := (rd j hj (r - 1 + i)).1 (by omega); rwa [show 1032 * j + (a - 1 + (r - 1 + i)) = a + 0 + r * 1 - 2 + 1032 * j + i by omega] at this, nofun⟩
    · exact ⟨by have := (rd j hj (r - 1 + i)).2 (by omega); rwa [show 1032 * j + (b + (r - 1 + i)) = b + 0 + r * 1 - 1 + 1032 * j + i by omega] at this, nofun⟩
  · simp only [loop, windows, if_true, List.cons_append, List.nil_append, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> (try cases w; done) <;> rcases hy with rfl | rfl | rfl | rfl <;> (try exact absurd rfl ne) <;>
      simp only [Planes.run, List.mem_map, List.mem_range, List.mem_singleton] at hq hq' <;> (first | obtain ⟨j, hj, rfl⟩ := hq | subst hq) <;> (first | obtain ⟨j', hj', rfl⟩ := hq' | subst hq') <;>
      simp only [Pane.at, Option.map, Option.getD, List.getD_cons_zero, List.getD_cons_succ] <;> omega
  · simp only [loop, if_true, cells, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    rw [wr]
    rcases hx with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ <;>
      simp only [Loop.cell, Loop.pane, loop, windows, if_true, show nD + 1 + 2 - nD - 1 = 2 by omega, show nD + 1 + 3 - nD - 1 = 3 by omega, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Pane.at, Option.map, Option.getD] <;> rintro (⟨_, _, _, _, _⟩ | _) <;> omega

end NistP.GoSmall.Asm.Planes
