import NistP.GoSmall.Asm.Turns
import NistP.GoSmall.Check.VectorPairs
import NistP.GoSmall.Check.Pairs
/-! # The arguments that the tasks double and step accept suit the loops -/
namespace NistP.GoSmall.Asm.Pairs
open Trace Trace.Pairs

variable {n nD e r t : ℕ} {ps : List ℕ} {k : ℕ → ℕ} {args : List ℕ} {T : Trace.Task}

theorem mem_el {i c x : ℕ} : x ∈ (Trace.Pairs.el n i c).cells ↔ ∃ j < n, x = 1032 * j + i := by simp [Trace.Pairs.el, inPlanes, eq_comm]
theorem mem_cells {l x} : x ∈ cells n l ↔ ∃ i ∈ l, ∃ j < n, x = 1032 * j + i := by simp [cells, mem_el]
theorem mem_scratch {x} : x ∈ scratch ↔ 10320 ≤ x ∧ x < 10592 := by simp [scratch, List.mem_range'_1]

theorem fits_double (hn : n ≤ 10) (h : task n "double" k args = some T) : (loop nD n false e r ps t).Fits nD (12 * 1032) args T ∧ args.getD 1 0 ≤ 1032 := by
  unfold task at h
  split at h <;> (try simp only [String.reduceEq, false_and, if_false, reduceCtorEq] at h)
  rename_i d m
  split at h <;> cases h
  rename_i c
  simp only [room, decide_eq_true_eq] at c
  have wr (x) (hx : (∃ j < n, ∃ i < 12, x = 1032 * j + (d + i)) ∨ 10320 ≤ x ∧ x < 10592) : x ∈ Task.written ⟨((List.range 4).map fun j => Trace.Pairs.el n (d + 4 + j) 17).zipIdx.map fun x =>
      (x.1, .chain (.doubles m) ((List.range 4).map fun j => Trace.Pairs.el n (d + 4 + j) 17) x.2), cells n ([0, 1, 2, 3, 8, 9, 10, 11].map (d + ·)) ++ scratch, []⟩ := by
    simp only [Task.written, List.mem_append, mem_cells, mem_scratch]
    rcases hx with ⟨j, hj, i, hi, rfl⟩ | hx
    · by_cases q : 4 ≤ i ∧ i < 8
      · refine .inr (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (a := (Trace.Pairs.el n (d + 4 + (i - 4)) 17, i - 4)) (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl)), mem_el.2 ⟨j, hj, by omega⟩⟩)
      · exact .inl (.inl ⟨d + i, by simp; omega, j, hj, rfl⟩)
    · exact .inl (.inr hx)
  refine ⟨⟨rfl, c.2.1, by simp [loop], fun r _ _ x hx q hq => ?_, fun r _ _ x hx y hy _ ne q hq q' hq' => ?_, nofun⟩, c.2.2.1⟩
  · simp only [loop, Bool.false_eq_true, if_false, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [List.mem_map, List.mem_range, List.mem_singleton] at hq
    · obtain ⟨j, hj, rfl⟩ := hq
      have w (i) (hi : i < 12) := wr _ (.inl ⟨j, hj, i, hi, (by simp [Pane.at]; omega : Pane.at { arg := some 0, runs := (List.range n).map fun k => (1032 * k, 8 + 4), written := true } [d, m] r + 1032 * j + i = _)⟩)
      exact ⟨by simp [Pane.at]; omega, fun i hi => ⟨.inl (w i hi), fun _ => w i hi⟩⟩
    · subst hq
      have w (i) (hi : i < 272) := wr (Pane.at { arg := none, plus := 10320, runs := [(0, 272)], written := true } [d, m] r + 0 + i) (.inr (by simp [Pane.at]; omega))
      exact ⟨by simp [Pane.at], fun i hi => ⟨.inl (w i hi), fun _ => w i hi⟩⟩
  · simp only [loop, Bool.false_eq_true, if_false, List.append_nil, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp only [List.mem_map, List.mem_range, List.mem_singleton, ne_eq, not_true] at hq hq' ne
    · obtain ⟨j, hj, rfl⟩ := hq; subst hq'; simp [Pane.at]; omega
    · obtain ⟨j, hj, rfl⟩ := hq'; subst hq; simp [Pane.at]; omega

theorem fits_step (hn : n ≤ 10) (n0 : 0 < n) (h : task n "step" k args = some T) : (loop nD n true e r ps t).Fits nD (12 * 1032) args T ∧ args.getD 3 0 ≤ 1032 := by
  unfold task at h
  split at h <;> (try simp only [String.reduceEq, false_and, if_false, reduceCtorEq] at h)
  rename_i d a b m
  split at h; swap; · cases h
  rename_i c
  simp only [room, Trace.Pairs.apart, decide_eq_true_eq, Bool.or_eq_true] at c
  replace h := Option.some.inj h
  have wr (x) : x ∈ T.written ↔ (∃ j < n, ∃ i < 24, x = 1032 * j + (d + i)) ∨ 10320 ≤ x ∧ x < 10592 := by
    subst h
    simp only [Task.written, List.mem_append, mem_cells, mem_scratch, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, mem_el, List.mem_map,
      List.mem_range, List.mem_range'_1, List.not_mem_nil, or_false]
    constructor
    · rintro ((⟨_, ⟨i, hi, rfl⟩, j, hj, rfl⟩ | h) | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> first | exact .inr h | exact .inl ⟨j, hj, _, by omega, rfl⟩
    · rintro (⟨j, hj, i, hi, rfl⟩ | h)
      · by_cases q : i < 15 ∨ 20 ≤ i
        · exact .inl (.inl ⟨_, ⟨i, by omega, rfl⟩, j, hj, rfl⟩)
        · obtain rfl | rfl | rfl | rfl | rfl : i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
          exacts [.inr (.inl ⟨j, hj, rfl⟩), .inr (.inr (.inl ⟨j, hj, rfl⟩)), .inr (.inr (.inr (.inl ⟨j, hj, rfl⟩))), .inr (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩)))), .inr (.inr (.inr (.inr (.inr ⟨j, hj, rfl⟩))))]
      · exact .inl (.inr h)
  have rd (j) (hj : j < n) (i) (hi : i < m + 1) : 1032 * j + (a - 1 + i) ∈ T.sources ∧ 1032 * j + (b + i) ∈ T.sources := by
    subst h
    constructor <;> refine List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨_, .head _, ?_⟩, (mem_el (c := 16)).2 ⟨j, hj, rfl⟩⟩
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi)))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi))
  clear h
  refine ⟨⟨rfl, c.2.1, by simp [loop]; omega, fun r r1 r2 x hx q hq => ?_, fun r r1 r2 x hx y hy w ne q hq q' hq' => ?_, fun r r1 r2 x hx => ?_⟩, by simp; omega⟩ <;> replace r2 : r ≤ m := r2
  · simp only [loop, if_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [List.mem_map, List.mem_range, List.mem_singleton] at hq <;> (first | obtain ⟨j, hj, rfl⟩ := hq | subst hq) <;>
      simp only [Pane.at, Option.map, Option.getD, List.getD_cons_zero, List.getD_cons_succ] <;> refine ⟨by omega, fun i hi => ?_⟩
    · have := (wr _).2 (.inl ⟨j, hj, i, hi, (by omega : d + 0 + r * 0 - 0 + 1032 * j + i = _)⟩); exact ⟨.inl this, fun _ => this⟩
    · have := (wr (0 + 10320 + r * 0 - 0 + 0 + i)).2 (.inr (by omega)); exact ⟨.inl this, fun _ => this⟩
    · exact ⟨.inr (.inl (by have := (rd j hj (r - 1 + i) (by omega)).1; rwa [show 1032 * j + (a - 1 + (r - 1 + i)) = a + 0 + r * 1 - 2 + 1032 * j + i by omega] at this)), nofun⟩
    · exact ⟨.inr (.inl (by have := (rd j hj (r - 1 + i) (by omega)).2; rwa [show 1032 * j + (b + (r - 1 + i)) = b + 0 + r * 1 - 1 + 1032 * j + i by omega] at this)), nofun⟩
  · simp only [loop, if_true, List.cons_append, List.nil_append, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> (try cases w; done) <;> rcases hy with rfl | rfl | rfl | rfl <;> (try exact absurd rfl ne) <;>
      simp only [List.mem_map, List.mem_range, List.mem_singleton] at hq hq' <;> (first | obtain ⟨j, hj, rfl⟩ := hq | subst hq) <;> (first | obtain ⟨j', hj', rfl⟩ := hq' | subst hq') <;>
      simp only [Pane.at, Option.map, Option.getD, List.getD_cons_zero, List.getD_cons_succ] <;> omega
  · simp only [loop, if_true, elems, List.mem_append, List.mem_map, List.mem_range] at hx
    rw [wr]
    rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> have := Nat.mod_lt j n0 <;> have := Nat.div_lt_of_lt_mul hj <;>
      simp only [Loop.cell, Loop.pane, loop, if_true, show nD + 3 - nD - 1 = 2 by omega, show nD + 4 - nD - 1 = 3 by omega, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Pane.at, Option.map, Option.getD] <;> generalize j % n = u at * <;> generalize j / n = v at * <;> rintro (⟨_, _, _, _, _⟩ | _) <;> omega

end NistP.GoSmall.Asm.Pairs
