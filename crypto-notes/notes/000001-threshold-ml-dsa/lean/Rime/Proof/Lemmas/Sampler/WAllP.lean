import Rime.Proof.Lemmas.Sampler.WAllStmt

namespace Rime.Lemmas.Sampler.WAll
open Rime.Lemmas.Sampler

theorem two256_pos : (0 : ℤ) < 2 ^ 256 := by positivity

theorem mulF_nonneg' {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mulF a b := by
  unfold mulF
  rw [Int.fdiv_eq_ediv_of_nonneg _ two256_pos.le]
  exact Int.ediv_nonneg (mul_nonneg ha hb) two256_pos.le

theorem mulF_self_nonneg (q : ℤ) : 0 ≤ mulF q q := by
  unfold mulF
  rw [Int.fdiv_eq_ediv_of_nonneg _ two256_pos.le]
  exact Int.ediv_nonneg (mul_self_nonneg q) two256_pos.le

theorem mulF_one_left (x : ℤ) : mulF one x = x := by
  unfold mulF one
  rw [Int.fdiv_eq_ediv_of_nonneg _ two256_pos.le]
  exact Int.mul_ediv_cancel_left x two256_pos.ne'

def stepP (num den : ℕ) (m : List ℕ) (st : ℤ × ℤ × Bool × List ℤ) (g : ℕ) : ℤ × ℤ × Bool × List ℤ :=
  if st.2.2.1 || !inCut num den m.length g then (st.1, st.2.1, true, 0 :: st.2.2.2)
  else (mulF st.1 st.2.1, mulF st.2.1 (mulF (qExp (wInv num den m)) (qExp (wInv num den m))), false,
    (mulF st.1 (sHerm (wInv num den m) (dList m) g) * (if g = 0 then 1 else 2)) :: st.2.2.2)

theorem pList_eq (num den : ℕ) (m : List ℕ) : pList num den m =
    ((List.range 256).foldl (stepP num den m) (one, qExp (wInv num den m), false, [])).2.2.2.reverse := by
  unfold pList stepP; rfl

theorem stepP_prop (num den : ℕ) (m : List ℕ) (_hq : 0 ≤ qExp (wInv num den m))
    (hs : ∀ g < 256, inCut num den m.length g = true → 0 < sHerm (wInv num den m) (dList m) g)
    (st : ℤ × ℤ × Bool × List ℤ) (g : ℕ) (hg : g < 256) (he : 0 ≤ st.1) (ha : 0 ≤ st.2.1) :
    0 ≤ (stepP num den m st g).1 ∧ 0 ≤ (stepP num den m st g).2.1 ∧
      ∃ x, 0 ≤ x ∧ (stepP num den m st g).2.2.2 = x :: st.2.2.2 := by
  unfold stepP
  by_cases hc : (st.2.2.1 || !inCut num den m.length g) = true
  · rw [if_pos hc]; exact ⟨he, ha, 0, le_rfl, rfl⟩
  · rw [if_neg hc]
    have hcut : inCut num den m.length g = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hc
      simpa using hc.2
    have hsg := hs g hg hcut
    have hc2 : (0 : ℤ) ≤ (if g = 0 then 1 else 2) := by split_ifs <;> norm_num
    exact ⟨mulF_nonneg' he ha, mulF_nonneg' ha (mulF_self_nonneg _), _,
      mul_nonneg (mulF_nonneg' he hsg.le) hc2, rfl⟩

theorem fold_inv (num den : ℕ) (m : List ℕ) (hq : 0 ≤ qExp (wInv num den m))
    (hs : ∀ g < 256, inCut num den m.length g = true → 0 < sHerm (wInv num den m) (dList m) g) :
    ∀ (l : List ℕ) (e a : ℤ) (stop : Bool) (acc : List ℤ), (∀ g ∈ l, g < 256) → 0 ≤ e → 0 ≤ a →
      (∀ x ∈ acc, 0 ≤ x) →
      (∀ x ∈ (l.foldl (stepP num den m) (e, a, stop, acc)).2.2.2, 0 ≤ x) ∧
        ∃ pre : List ℤ, (l.foldl (stepP num den m) (e, a, stop, acc)).2.2.2 = pre ++ acc ∧
          pre.length = l.length
  | [], e, a, stop, acc, _, he, ha, hx => ⟨hx, [], by simp, rfl⟩
  | g :: l, e, a, stop, acc, hl, he, ha, hx => by
      rw [List.foldl_cons]
      have hg : g < 256 := hl g (List.mem_cons_self ..)
      have hl' : ∀ g ∈ l, g < 256 := fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
      obtain ⟨he', ha', x, hx0, hpush⟩ := stepP_prop num den m hq hs (e, a, stop, acc) g hg he ha
      obtain ⟨h3, pre, hpre, hlen⟩ := fold_inv num den m hq hs l (stepP num den m (e, a, stop, acc) g).1
        (stepP num den m (e, a, stop, acc) g).2.1 (stepP num den m (e, a, stop, acc) g).2.2.1
        (stepP num den m (e, a, stop, acc) g).2.2.2 hl' he' ha'
        (by rw [hpush]; intro y hy; rcases List.mem_cons.1 hy with rfl | hy; exacts [hx0, hx y hy])
      refine ⟨h3, pre ++ [x], ?_, by simp [hlen]⟩
      rw [hpre, hpush]; simp

theorem pList_shape (num den : ℕ) (m : List ℕ) (hq : 0 ≤ qExp (wInv num den m))
    (hs : ∀ g < 256, inCut num den m.length g = true → 0 < sHerm (wInv num den m) (dList m) g) :
    ∃ rest : List ℤ, pList num den m = sHerm (wInv num den m) (dList m) 0 :: rest ∧ rest.length = 255 ∧
      ∀ x ∈ rest, 0 ≤ x := by
  rw [pList_eq, List.range_succ_eq_map, List.foldl_cons]
  have hcut0 : inCut num den m.length 0 = true := by simp [inCut]
  have hs0 := hs 0 (by norm_num) hcut0
  have hfirst : stepP num den m (one, qExp (wInv num den m), false, []) 0 =
      (mulF one (qExp (wInv num den m)), mulF (qExp (wInv num den m))
        (mulF (qExp (wInv num den m)) (qExp (wInv num den m))), false,
        [sHerm (wInv num den m) (dList m) 0]) := by
    unfold stepP
    rw [if_neg (by simp [hcut0])]
    simp [mulF_one_left]
  rw [hfirst]
  have he0 : 0 ≤ mulF one (qExp (wInv num den m)) := by rw [mulF_one_left]; exact hq
  obtain ⟨h3, pre, hpre, hlen⟩ := fold_inv num den m hq hs (List.map Nat.succ (List.range 255))
    (mulF one (qExp (wInv num den m))) (mulF (qExp (wInv num den m))
        (mulF (qExp (wInv num den m)) (qExp (wInv num den m)))) false
        [sHerm (wInv num den m) (dList m) 0]
    (by intro g hg; simp only [List.mem_map, List.mem_range] at hg; obtain ⟨a, ha, rfl⟩ := hg; omega)
    he0 (mulF_nonneg' hq (mulF_self_nonneg _)) (by simp [hs0.le])
  refine ⟨pre.reverse, ?_, by simp [hlen], ?_⟩
  · rw [hpre]; simp
  · intro x hx
    exact h3 x (by rw [hpre]; simp only [List.mem_append]; exact Or.inl (List.mem_reverse.1 hx))

theorem weightsOK_of_p (p0 : ℤ) (rest : List ℤ) (h0 : 0 < p0) (hlen : rest.length = 255)
    (hnn : ∀ x ∈ rest, 0 ≤ x) :
    WeightsOK ((2 ^ 104 - (((p0 :: rest).drop 1).map fun x => Int.fdiv (x * 2 ^ 104) (p0 :: rest).sum).sum) ::
      (((p0 :: rest).drop 1).map fun x => Int.fdiv (x * 2 ^ 104) (p0 :: rest).sum)) := by
  set S := (p0 :: rest).sum with hS
  have hrest0 : 0 ≤ rest.sum := List.sum_nonneg hnn
  have hSpos : 0 < S := by rw [hS, List.sum_cons]; linarith
  simp only [List.drop_one, List.tail_cons]
  set tl := rest.map fun x => Int.fdiv (x * 2 ^ 104) S with htl
  have htl0 : ∀ x ∈ tl, 0 ≤ x := by
    intro x hx
    rw [htl, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Int.fdiv_eq_ediv_of_nonneg _ hSpos.le]
    exact Int.ediv_nonneg (mul_nonneg (hnn y hy) (by positivity)) hSpos.le
  have hsum_le : tl.sum ≤ 2 ^ 104 := by
    have h1 : S * tl.sum ≤ 2 ^ 104 * rest.sum := by
      have e1 : S * tl.sum = (rest.map fun x => S * Int.fdiv (x * 2 ^ 104) S).sum := by
        rw [htl, List.sum_map_mul_left]
      have e2 : 2 ^ 104 * rest.sum = (rest.map fun x => x * 2 ^ 104).sum := by
        simp [List.sum_map_mul_right, mul_comm]
      rw [e1, e2]
      refine List.sum_le_sum fun x _ => ?_
      rw [Int.fdiv_eq_ediv_of_nonneg _ hSpos.le]
      have := Int.mul_ediv_self_le (x := x * 2 ^ 104) hSpos.ne'
      linarith
    have h2 : rest.sum ≤ S := by rw [hS, List.sum_cons]; linarith
    by_contra hc
    push Not at hc
    have : 2 ^ 104 * S < S * tl.sum := by nlinarith
    nlinarith
  refine ⟨by simp [htl, hlen], fun i hi => ?_, by rw [List.sum_cons]; ring⟩
  rcases i with _ | i
  · simp only [List.getD_cons_zero]; linarith
  · rw [List.getD_cons_succ]
    rcases lt_or_ge i tl.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact htl0 _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]

theorem pgood : PGood := by
  intro num den m hq hs
  obtain ⟨rest, hp, hlen, hnn⟩ := pList_shape num den m hq hs
  have hs0 := hs 0 (by norm_num) (by simp [inCut])
  unfold weightsOf
  simp only [hp]
  exact weightsOK_of_p _ rest hs0 hlen hnn

end Rime.Lemmas.Sampler.WAll
