import NistP.Small.Extra.Verifying
/-! # The premises on the programs and calls on combs of several points can be met -/
namespace NistP.Small.Extra
variable [rt : Routines]
open Classical NistP.SmallBase Expect
variable {C : Curve} {R : C.S} {K : Consts} (k : K.Of C R) (few : ∀ i < 4, (K.shape i).count < 50) (far : K.Far C)
include k few far

/-- STATUS: witness: HALVES_SUM has inputs with a table of teeth at the scale 1. -/
theorem toothed : ∃ ι, Paired (C := C) ι 24 (1 ^ 2, 1 ^ 3) ∧ HasTeeth ι (fun v => 2 ^ (K.across * v) • C.G) (2 • C.G) ∧ Meets C K ι 25 := by
  obtain ⟨t0, T0, -⟩ := has_comb k few (i := 0) (by decide)
  obtain ⟨t, T⟩ := begun far.2.1.toRoom
  have h := T.1 0 (by simp [wide])
  let l : List (ℕ × List ℕ) := [(11, [0]), (24, [((1 : C.F) ^ 2).val]), (25, [((1 : C.F) ^ 3).val]), (26, [(startOf (wide K.across) t).1.val]), (27, [(startOf (wide K.across) t).2.val])]
  have teeth (n q) : HasTeeth (inputs t l n q) (fun v => 2 ^ (K.across * v) • C.G) (2 • C.G) :=
    ⟨1, t.getD 0 [], _, by simpa [wide, Shape.first] using h.1, fun m hm => by cases Nat.lt_one_iff.1 hm; exact inputs_describe (s := 1) (by decide) t l n q (a := 100) (by simp) 0 one_pos, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      fun _ => ⟨by simpa [wide, Shape.first, Shape.tooth] using h, T.start⟩⟩
  exact ⟨_, ⟨rfl, rfl⟩, teeth _ _, fun h => by
    have := h [] _ t0 _ _ 1 0 far.1 T0.1 (teeth _ _) C.n_prime.one_lt rfl (Nat.two_pow_pos _) (inputs_picked t l _); simp at this⟩

omit few far in
/-- STATUS: witness: the other programs have inputs that meet the premise of `Says`. -/
theorem meets_more (root : Rooted C) (i : ℕ) (hi : i ∈ [23, 24, 26, 97, 38, 39, 44, 45] ++ List.range' 27 11) : ∃ ι, Meets C K ι i := by
  let x : C.F := C.gx
  let y : C.F := C.gy
  obtain ⟨σ, η, t, H, -, E⟩ := entry6_spec C.G_isAff
  obtain ⟨σ', η', t', H', -, O⟩ := left_real (R := R) (K := K) (ι := fun h => if h = 10 then [x.val] else [y.val]) rfl rfl
  replace O := O C.G (by simpa only [ZMod.natCast_zmod_val] using C.G_isAff)
  have lift (n) : ∃ ι, ¬ ∀ r, Lift.Says C ι n r := ⟨fun h => if h = 13 then [(4 * C.b : C.F).val] else values (.replicate (C.bytes + 1) 0), fun h => by
    have := h [] (.replicate n (.replicate (C.bytes + 1) 0)) (by simp) root (fun i _ => ⟨by simp [show 60 + i ≠ 13 by omega], by simp, by
      rw [List.getElem_replicate, List.replicate_succ, List.tail_cons, show beNat (.replicate C.bytes 0) = 0 by induction C.bytes <;> simp_all [beNat, List.replicate_succ]]; exact C.p_prime.pos⟩) rfl
    unfold Lift.Lifts at this; split at this <;> cases this⟩
  rcases List.mem_append.1 hi with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Meets, Says]
    · have s (i) : Stashed (fun h => if h = 12 then [1] else [([σ, η, t, H].getD (h % 4) 0).val]) (40 + 4 * i) C.G :=
        ⟨σ, η, t, H, E, by simp only [Paired, show (40 + 4 * i) % 4 = 0 by omega, show (40 + 4 * i + 1) % 4 = 1 by omega, show (40 + 4 * i + 2) % 4 = 2 by omega, show (40 + 4 * i + 2 + 1) % 4 = 3 by omega,
          show 40 + 4 * i ≠ 12 by omega, show 40 + 4 * i + 1 ≠ 12 by omega, show 40 + 4 * i + 2 ≠ 12 by omega, show 40 + 4 * i + 2 + 1 ≠ 12 by omega, if_false]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
      exact ⟨_, fun h => by have := h [] (fun _ => C.G) C.G (fun i _ => s i) (s 6) fun _ => ⟨1, rfl, one_pos, C.p_prime.one_lt⟩; simp at this⟩
    · exact ⟨fun _ => [0], fun h => nomatch h [] 0 rfl C.n_prime.pos⟩
    · exact ⟨fun _ => [(0 : C.F).val], fun h => nomatch h [] _ _ (0, 0) (0, 0) rfl rfl (ZMod.val_lt _) (ZMod.val_lt _) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩
    · exact ⟨fun _ => [(4 * C.b : C.F).val], fun h => by have := h [] _ _ (ZMod.val_lt _) (ZMod.val_lt _) rfl rfl rfl; simp at this⟩
    all_goals exact lift _
  · refine ⟨fun h => [([σ', η', t', H'].getD (h - 40) 0).val], fun h => ?_⟩
    obtain ⟨a, b⟩ := List.mem_range'_1.1 hi
    have := h []
    interval_cases i <;> simpa using this C.G σ' η' t' H' C.G_ne_zero O ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

omit far in
/-- STATUS: witness: the three calls have inputs, for all strings of the right lengths, if the points of verify_multiples are multiples. -/
theorem given_met (a n : ℕ) (m : List (Bytes × Bytes)) (h r s : Bytes) (c : m.length ∈ if a = 11 then [2, 3, 6] else if a = 12 then [1] else [2]) (lm : ∀ x ∈ m, x.1.length = C.bytes ∧ x.2.length = C.bytes)
    (lh : h.length = n) (lr : r.length = C.bytes) (ls : s.length = C.bytes) (right : a = 11 → (∀ x ∈ m, ∃ P, Names C x.1 x.2 P) → ∃ P, Multiples C K.across m P) : ∃ ι, Given C K ι a n m h r s := by
  obtain ⟨t, T, -⟩ := has_comb k few (i := 0) (by decide)
  have l : m.length ≤ 6 := by split_ifs at c <;> simp at c <;> omega
  let v (j : ℕ) := m.getD j ([], [])
  let L : List (ℕ × List ℕ) := [(2, values h), (3, values (v 0).1), (4, values (v 0).2), (5, values r), (6, values s)] ++
    (List.range' 1 5).flatMap fun j => [(60 + 2 * j, values (v j).1), (61 + 2 * j, values (v j).2)]
  refine ⟨inputs t L 0 0, c, fun j hj => ?_, fun _ => ⟨rfl, lh⟩, ⟨⟨rfl, lr⟩, rfl, ls⟩,
    ⟨t, T, inputs_describe (by have := few 0 (by decide); omega) t L 0 0 (a := 300) (by simp)⟩, right⟩
  rw [← show v j = m[j] from List.getD_eq_getElem _ _ hj]
  refine ⟨?_, ?_, lm _ ((show v j = m[j] from List.getD_eq_getElem _ _ hj) ▸ List.getElem_mem hj)⟩ <;> (have : j < 6 := by omega) <;> interval_cases j <;> rfl

end NistP.Small.Extra
