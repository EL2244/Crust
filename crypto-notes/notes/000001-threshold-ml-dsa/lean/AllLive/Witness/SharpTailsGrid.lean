import AllLive.Witness.SharpTailsForm
import AllLive.Witness.SharpTailsNum
/-! # The smoothed deviation at the points of the grid -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory MomentMatching

theorem dotT_eq (l k : List ℕ) : dotT l k = ∑ j ∈ range k.length, l.getD j 0 * k.getD j 0 := by
  induction l generalizing k with
  | nil => simp [dotT]
  | cons a l ih =>
    cases k with
    | nil => simp [dotT]
    | cons b k => simp only [dotT, force_eq, ih, List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, add_comm]
theorem convs_getD (ker : List ℕ) (n : ℕ) (l : List ℕ) {i : ℕ} (hi : i < n) : (convs ker n l)[i]? = some (dotT (l.drop i) ker) := by
  induction n generalizing l i with
  | zero => omega
  | succ n ih =>
    simp only [convs, force_eq]
    cases i with
    | zero => rfl
    | succ i => rw [List.getElem?_cons_succ, ih _ (by omega), List.drop_tail]
theorem sum_getD (l : List ℕ) : ∑ j ∈ range l.length, l.getD j 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons, add_comm]
theorem padded_getD {t : List ℕ} (len : t.length = 402) (top : t.getD 401 0 = 0) (K j : ℕ) :
    (List.replicate K (t.getD 0 0) ++ t ++ List.replicate K 0).getD j 0 = t.getD (min ((j : ℤ) - K).toNat 401) 0 := by
  rcases lt_or_ge j K with a | a
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa), List.getD_replicate _ a, show min ((j : ℤ) - K).toNat 401 = 0 by omega]
  rcases lt_or_ge j (K + 402) with b | b
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simpa), List.length_replicate]
    congr 1; omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), show min ((j : ℤ) - K).toNat 401 = 401 by omega, top]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem table_facts : stock3of5Table.length = 402 ∧ stock3of5Table.getD 401 0 = 0 ∧ ∀ n < 402, stock3of5Table.getD n 0 ≤ 2 ^ 63 := by
  decide +kernel
theorem ext_eq (n : ℤ) : ext stock3of5 n = entZ n := by
  have : (stock3of5Table.getD (min n.toNat 401) 0 : ℝ) ≤ 2 ^ 63 := by exact_mod_cast table_facts.2.2 _ (by omega)
  unfold entZ; push_cast
  exact min_eq_right ((div_le_one (by positivity)).2 this)
theorem extL_getD (K j : ℕ) : ((extL K).getD j 0 : ℝ) / 2 ^ 63 = ext stock3of5 (j - K) := by
  rw [ext_eq, extL, padded_getD table_facts.1 table_facts.2.1, entZ]; push_cast; rfl
theorem B0_cast : (B0 : ℝ) = stock3of5.B := by simp [B0, Row.B, stock3of5]
theorem S60_pos : 0 < S60 := by unfold S60; positivity

variable {s : ℝ} {lam clo : ℚ} {K : ℕ} (hs : 0 < s) (hlam : (1 / (20 * s)) ^ 2 / 2 = lam) (hK : 2 * lam * K ≤ 3 / 5)
  (c0 : 0 ≤ clo) (hc : (clo : ℝ) ≤ 1 / (20 * s) / √(2 * Real.pi))
include hs hlam hK hc in
theorem ker_le {j : ℕ} (hj : j < 2 * K) :
    (clo : ℝ) * ((kerOf (massTab S60 lam 30 K)).getD j 0 / S60) ≤ cellMass (1 / (20 * s)) (j - K) := by
  have c : 0 < 1 / (20 * s) := by positivity
  have len := massTab_length S60 lam 30 K
  have le {k : ℕ} (hk : k < K) : (clo : ℝ) * ((massTab S60 lam 30 K).getD k 0 / S60) ≤ cellMass (1 / (20 * s)) k :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans (massTab_le_cell S60_pos c hlam (by norm_num) hK hk)
  rcases lt_or_ge j K with a | a
  · rw [kerOf, List.getD_append _ _ _ _ (by simpa [len]), List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega),
      ← List.getD_eq_getElem?_getD, len, show (j : ℤ) - K = -((K - 1 - j : ℕ) : ℤ) - 1 by omega, cellMass_neg c]
    exact le (by omega)
  · rw [kerOf, List.getD_append_right _ _ _ _ (by simpa [len]), List.length_reverse, len, show (j : ℤ) - K = ((j - K : ℕ) : ℤ) by omega]
    exact le (by omega)
include hs hlam hK hc in
/-- The convolution encloses the smoothed rule. -/
theorem conv_encl (n : ℕ) : let m := massTab S60 lam 30 K
    let lo : ℝ := clo * (dotT (((extL K).drop 1).drop n) (kerOf m) : ℕ) / (S60 * 2 ^ 63)
    lo ≤ smoothM stock3of5 s (n / 20 - 10) ∧
      smoothM stock3of5 s (n / 20 - 10) ≤ lo + (1 - clo * 2 * ((m.foldr (· + ·) 0 : ℕ) / S60)) := by
  intro m lo
  have len : (kerOf m).length = 2 * K := by simp [kerOf, m, massTab_length]; omega
  have inj : Set.InjOn (fun j : ℕ => (j : ℤ) - K) (range (2 * K)) := fun a _ b _ e => by simpa using e
  have h := smooth_encl (r := stock3of5) (by decide) hs n ((range (2 * K)).image fun j : ℕ => (j : ℤ) - K)
    (fun k => clo * ((kerOf m).getD (k + K).toNat 0 / S60)) fun k hk => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
      rw [sub_add_cancel, Int.toNat_natCast]
      exact ker_le hs hlam hK hc (mem_range.1 hj)
  simp only [sum_image inj, sub_add_cancel, Int.toNat_natCast] at h
  have S0 : (S60 : ℝ) ≠ 0 := by exact_mod_cast S60_pos.ne'
  have e1 : ∑ j ∈ range (2 * K), ext stock3of5 (n + (j - K) + 1) * (clo * ((kerOf m).getD j 0 / S60)) = lo := by
    simp only [lo, dotT_eq, len]; push_cast
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [List.drop_drop, List.getD_eq_getElem?_getD (l := List.drop _ _), List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      show (n : ℤ) + (j - K) + 1 = ((1 + n + j : ℕ) : ℤ) - K by omega, ← extL_getD]
    field_simp
  have e2 : ∑ j ∈ range (2 * K), (clo : ℝ) * ((kerOf m).getD j 0 / S60) = clo * 2 * ((m.foldr (· + ·) 0 : ℕ) / S60) := by
    rw [← mul_sum, ← sum_div, ← Nat.cast_sum, ← len, sum_getD, kerOf, List.sum_append, List.sum_reverse, ← List.sum_eq_foldr]
    push_cast; ring
  rw [e1, e2] at h
  exact h
theorem zipWith_getD {α β γ : Type} (f : α → β → γ) {l : List α} {l' : List β} {n a} (d) (h : l[n]? = some a) (h' : n < l'.length) :
    (List.zipWith f l l').getD n d = f a l'[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, h, List.getElem?_eq_getElem h']; rfl
include hs hlam hK c0 hc in
/-- The list of bounds holds at each point of the grid. -/
theorem grid_bound (hp : RateNear) {c : ℚ} (hc' : |-10 * B0 + c| ≤ 1) {n : ℕ} (hn : n < 401) :
    |smoothF stock3of5 s c (n / 20 - 10)| ≤
      (fBounds K (massTab S60 lam 30 K) clo (geoTab S60 (-10 * B0 + c) (B0 / 20) 30 401) plo phi).getD n 0 := by
  obtain ⟨lo, hi⟩ := conv_encl hs hlam hK hc n
  have g := geoTab_encl S60_pos hc' (d := B0 / 20) (by norm_num [B0, abs_of_pos]) (t := 30) (by norm_num) hn
  have glen : (geoTab S60 (-10 * B0 + c) (B0 / 20) 30 401).length = 401 := chain_length ..
  have e : ((-10 * B0 + c : ℚ) : ℝ) + n * ((B0 / 20 : ℚ) : ℝ) = stock3of5.B * (n / 20 - 10) + c := by
    push_cast; rw [B0_cast]; ring
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at g
  rw [fBounds, zipWith_getD _ _ (convs_getD _ _ _ hn) (by omega)]
  dsimp only
  generalize (geoTab S60 (-10 * B0 + c) (B0 / 20) 30 401)[n] = G at g
  generalize dotT _ _ = C at lo hi
  generalize List.foldr _ _ _ = Z at hi
  have S0 : (0 : ℝ) < S60 := by exact_mod_cast S60_pos
  have ⟨p1, p2⟩ : ((plo : ℚ) : ℝ) ≤ stock3of5.p ∧ stock3of5.p ≤ (phi : ℚ) := by
    unfold plo phi; push_cast; constructor <;> linarith [hp.1, hp.2]
  have pl : (0 : ℝ) < (plo : ℚ) := by unfold plo; push_cast; norm_num
  have c0' : (0 : ℝ) ≤ clo := by exact_mod_cast c0
  have M0 := (smoothM_mem (r := stock3of5) s (n / 20 - 10)).1
  have E0 := Real.exp_pos (stock3of5.B * (n / 20 - 10) + c)
  have g1 : (G.1 : ℝ) / S60 ≤ _ := (div_le_iff₀' S0).2 g.1
  have g2 : _ ≤ (G.2 : ℝ) / S60 := (le_div_iff₀' S0).2 g.2
  push_cast
  rw [smoothF, div_mul_eq_mul_div, abs_le]
  constructor
  · have : (G.1 : ℝ) / S60 * (clo * C / (S60 * 2 ^ 63)) / (phi : ℚ) ≤ _ :=
      div_le_div₀ (mul_nonneg E0.le M0) (mul_le_mul g1 lo (by positivity) E0.le) (pl.trans_le p1) p2
    linarith [le_max_right ((G.2 : ℝ) / S60 * (clo * C / (S60 * 2 ^ 63) + (1 - clo * 2 * (Z / S60))) / (plo : ℚ) - 1)
      (1 - (G.1 : ℝ) / S60 * (clo * C / (S60 * 2 ^ 63)) / (phi : ℚ))]
  · refine le_max_of_le_left (sub_le_sub_right ?_ 1)
    exact div_le_div₀ (mul_nonneg (by positivity) (M0.trans hi)) (mul_le_mul g2 hi M0 (by positivity)) pl p1
end AllLive.Witness
