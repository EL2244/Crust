import Rime.Model.Sampler

open scoped BigOperators

namespace Rime.Lemmas.Sampler.Analysis

theorem ladder_nil {num den : ℕ} (h : num ≤ 496 * den) : ladder num den = [] := by
  have hj : ladderJ num den = 0 := by
    unfold ladderJ
    rw [List.range_succ_eq_map, List.find?_cons]
    simp [h]
  unfold ladder; rw [hj]; rfl

theorem dList_nil : dList [] = [one, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem mulF_zero_left (x : ℤ) : mulF 0 x = 0 := by simp [mulF]

theorem mulF_one_right (x : ℤ) : mulF x one = x := by
  unfold mulF one; rw [Int.fdiv_eq_ediv_of_dvd (dvd_mul_left _ _)]; simp

theorem sHerm_nil (w : ℤ) (g : ℕ) : sHerm w (dList []) g = one := by
  unfold sHerm
  have key : ∀ (l : List ℕ) (st : ℤ × ℤ × ℤ), (∀ n ∈ l, 1 ≤ n ∧ n ≤ 19) →
      (l.foldl (fun (st : ℤ × ℤ × ℤ) (n : ℕ) =>
        let h2 := mulF ((g : ℤ) * st.2.1 - (n : ℤ) * st.1) w
        (st.2.1, h2, if n % 2 = 1 then st.2.2 + (-1) ^ ((n + 1) / 2) *
          mulF ((dList []).getD ((n + 1) / 2) 0) h2 else st.2.2)) st).2.2 = st.2.2 := by
    intro l
    induction l with
    | nil => intro st _; rfl
    | cons n l ih =>
      intro st hl
      rw [List.foldl_cons, ih _ (fun k hk => hl k (List.mem_cons_of_mem _ hk))]
      have hn := hl n List.mem_cons_self
      simp only
      split_ifs with hodd
      · have hk : (dList []).getD ((n + 1) / 2) 0 = 0 := by
          rw [dList_nil]
          have h1 : 1 ≤ (n + 1) / 2 := by omega
          have h2 : (n + 1) / 2 ≤ 10 := by omega
          interval_cases h : (n + 1) / 2 <;> rfl
        rw [hk, mulF_zero_left]; ring
      · rfl
  exact key _ _ (fun n hn => by rw [List.mem_range'] at hn; omega)

theorem inCut_iff {num den : ℕ} (hden : 0 < den) (g : ℕ) :
    inCut num den 0 g = decide (g ≤ Nat.sqrt (144 * num / den)) := by
  unfold inCut
  congr 1
  apply propext
  rw [pow_zero, mul_one, Nat.le_sqrt', ← Nat.le_div_iff_mul_le hden]

def ea (q b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (one, q)
  | k + 1 => (mulF (ea q b k).1 (ea q b k).2, mulF (ea q b k).2 b)

def pg (q b : ℤ) (G g : ℕ) : ℤ := if g ≤ G then (ea q b g).1 * (if g = 0 then 1 else 2) else 0

theorem fold_nil (num den : ℕ) (q b w : ℤ) (G : ℕ) (hcut : ∀ g, inCut num den 0 g = decide (g ≤ G)) :
    ∀ k : ℕ, (List.range k).foldl (fun (st : ℤ × ℤ × Bool × List ℤ) g =>
      if st.2.2.1 || !inCut num den 0 g then (st.1, st.2.1, true, 0 :: st.2.2.2)
      else (mulF st.1 st.2.1, mulF st.2.1 b, false,
        (mulF st.1 (sHerm w (dList []) g) * (if g = 0 then 1 else 2)) :: st.2.2.2)) (one, q, false, []) =
      if k ≤ G + 1 then ((ea q b k).1, (ea q b k).2, false, ((List.range k).map (pg q b G)).reverse)
      else ((ea q b (G + 1)).1, (ea q b (G + 1)).2, true, ((List.range k).map (pg q b G)).reverse)
  | 0 => by simp [ea]
  | k + 1 => by
    have hl : ((List.range k ++ [k]).map (pg q b G)).reverse = pg q b G k :: ((List.range k).map (pg q b G)).reverse := by
      rw [List.map_append, List.reverse_append]; rfl
    rw [List.range_succ, List.foldl_append, fold_nil num den q b w G hcut k, hl]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hcut k, sHerm_nil, mulF_one_right]
    by_cases hkG : k ≤ G
    · rw [if_pos (by omega : k ≤ G + 1), if_pos (by omega : k + 1 ≤ G + 1)]
      have hd : decide (k ≤ G) = true := decide_eq_true hkG
      simp only [hd, Bool.not_true, Bool.or_false, Bool.false_eq_true, if_false]
      simp [ea, pg, hkG]
    · rw [if_neg (by omega : ¬ k + 1 ≤ G + 1)]
      have hd : decide (k ≤ G) = false := decide_eq_false hkG
      have hp : pg q b G k = 0 := by simp [pg, hkG]
      rw [hp]
      by_cases hk1 : k ≤ G + 1
      · rw [if_pos hk1]
        have hkeq : k = G + 1 := by omega
        subst hkeq
        simp [hd]
      · rw [if_neg hk1]
        simp

theorem pList_nil (num den : ℕ) (hden : 0 < den) :
    pList num den [] = (List.range 256).map
      (pg (qExp (wInv num den [])) (mulF (qExp (wInv num den [])) (qExp (wInv num den []))) (Nat.sqrt (144 * num / den))) := by
  unfold pList
  simp only [List.length_nil]
  rw [fold_nil num den _ _ _ (Nat.sqrt (144 * num / den)) (inCut_iff hden)]
  split_ifs <;> simp

end Rime.Lemmas.Sampler.Analysis
