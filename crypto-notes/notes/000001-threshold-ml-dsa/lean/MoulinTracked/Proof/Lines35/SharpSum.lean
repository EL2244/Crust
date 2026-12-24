import MoulinTracked.Proof.Lines35.LibNamesHpB
import MoulinTracked.Proof.Lines35.LibNamesL2C
import MoulinTracked.Proof.Lines35.SharpCnt
import MoulinTracked.Proof.Lines35.SharpMix
open MoulinTracked.Proof.Signs35.Names

open MeasureTheory Matrix Finset
open scoped BigOperators Classical Nat NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab

section generic
variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

noncomputable def G0 (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (S : Names.Sub ι XS) (K : ℕ) : (ι → ℝ) → ℝ :=
  Pi (rot U (chaos (lns S ∪ ∅) K (cR G ρ S ∅)))

lemma GS_exc (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ρ : ℝ) {S : Names.Sub ι XS} {K L : ℕ}
    {dm B μ : ℕ → ℝ} (hd : LineLe G ρ K dm) (hB : OneLe U 2 K B) (hB0 : ∀ r, 0 ≤ B r) (hBm : Monotone B)
    (hμ : ∀ r, 0 < μ r) (h1 : ∑ r ∈ range (K + 1), μ r ≤ 1) (hL : (inc S).card = 2 * L) :
    nrm (γ ι) (2 : ℕ) (GS G U ρ S K) ^ 2 ≤ nrm (γ ι) (2 : ℕ) (G0 G U ρ S K) ^ 2 / μ 0 +
      ∑ r ∈ range (K + 1), ∑ K1 ∈ range (K + 1), if r = 0 then 0 else
        ((Fintype.card ι).choose r : ℝ) ^ 2 / μ r * B (min L K1 + r) * wS G ρ S K1 * aRK dm r (K - K1) := by
  set F := (univ \ lns S).powerset.filter fun R => 1 ≤ R.card with hF
  have e : GS G U ρ S K = fun y => ∑ b : Bool, (if b then G0 G U ρ S K else GP G U ρ S K F) y := by
    funext y
    have : (univ \ lns S).powerset = insert ∅ F := by
      ext R
      simp only [hF, mem_insert, mem_filter, Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero]
      by_cases h : R = ∅ <;> simp [h]
    rw [GS_eq, this, GP, sum_insert (by simp [hF])]
    simp [G0, GP]
  have h := L4P.nrm_sum_le (γ ι) 2 (by norm_num) univ (fun b : Bool => if b then G0 G U ρ S K else GP G U ρ S K F)
    fun b _ => by
      split_ifs
      · exact mem_chaos hU _ K _ _
      · exact memLp_finsetSum _ fun R _ => mem_chaos hU _ K _ _
  rw [← e, Fintype.sum_bool, if_pos rfl, if_neg (by simp)] at h
  set x : ℕ → ℝ := fun r => if r = 0 then nrm (γ ι) (2 : ℕ) (G0 G U ρ S K) else
    ((Fintype.card ι).choose r : ℝ) * √(cv G ρ S dm r K * B ((lns S).card + r)) with hx
  have h2 : nrm (γ ι) (2 : ℕ) (GS G U ρ S K) ≤ ∑ r ∈ range (K + 1), x r := by
    refine (h.trans (add_le_add_right (GP_le G hU ρ S (r0 := 1) (by norm_num) hd hB hB0 (Or.inr le_rfl)) _)).trans
      (le_of_eq ?_)
    rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le K), sum_insert (by simp)]
    congr 1
    exact sum_congr rfl fun r hr => (if_neg (by have := (mem_Icc.1 hr).1; omega)).symm
  refine (pow_le_pow_left₀ (L4P.nrm_nonneg _ _ _) h2 2).trans ((cs_mu _ _ μ hμ h1).trans ?_)
  rw [sum_range_succ', sum_range_succ' _ K, add_comm]
  simp only [hx, if_true, sum_const_zero, add_zero, Nat.succ_ne_zero, if_false]
  refine add_le_add_right (sum_le_sum fun r _ => ?_) _
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (cv_nonneg _ _ _ _ _ _) (hB0 _)), cv, sum_mul, mul_sum, sum_div]
  refine sum_le_sum fun K1 _ => ?_
  by_cases h0 : wS G ρ S K1 = 0
  · simp [h0]
  · obtain ⟨k1, k2⟩ := wS_ne G ρ h0
    have hb : B ((lns S).card + (r + 1)) ≤ B (min L K1 + (r + 1)) := hBm (by omega)
    have := mul_nonneg (div_nonneg (sq_nonneg ((Fintype.card ι).choose (r + 1) : ℝ)) (hμ (r + 1)).le)
      (mul_nonneg (wS_nonneg G ρ S K1) (aRK_nonneg dm (r + 1) (K - K1)))
    calc _ = ((Fintype.card ι).choose (r + 1) : ℝ) ^ 2 / μ (r + 1) * (wS G ρ S K1 * aRK dm (r + 1) (K - K1)) *
          B ((lns S).card + (r + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb this
      _ = _ := by ring

theorem gamma_exc (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ρ : ℝ) {K : ℕ}
    {dm B μ : ℕ → ℝ} (hd : LineLe G ρ K dm) (hB : OneLe U 2 K B) (hB0 : ∀ r, 0 ≤ B r) (hBm : Monotone B)
    (hμ : ∀ r, 0 < μ r) (h1 : ∑ r ∈ range (K + 1), μ r ≤ 1) (h4 : 4 ≤ Fintype.card ι * XS) :
    ∑ S ∈ EvN G, nrm (γ ι) (2 : ℕ) (GS G U ρ S K) ^ 2 ≤
      (∑ S ∈ univ.filter (fun S : Names.Sub ι XS => EvenS G S ∧ (inc S).card = 8), nrm (γ ι) (2 : ℕ) (G0 G U ρ S K) ^ 2) / μ 0 +
      ∑ L ∈ Icc 1 (Fintype.card ι * XS), ∑ r ∈ range (K + 1), ∑ K1 ∈ range (K + 1), if L = 4 ∧ r = 0 then 0 else
        ((Fintype.card ι).choose r : ℝ) ^ 2 / μ r * B (min L K1 + r) * Zd G ρ (2 * L) K1 * aRK dm r (K - K1) := by
  have g := gamma_sum G hU ρ (p := 2) (by norm_num) hd hB hB0 hBm hμ h1 (fun L => if L = 4 then 0 else 1)
    fun L => by split_ifs <;> norm_num
  set F := univ.filter (fun S : Names.Sub ι XS => EvenS G S ∧ (inc S).card = 8) with hF
  have a : ∑ S ∈ EvN G, nrm (γ ι) (2 : ℕ) (GS G U ρ S K) ^ 2 ≤ ∑ S ∈ F, nrm (γ ι) (2 : ℕ) (GS G U ρ S K) ^ 2 +
      ∑ S ∈ EvN G, (if (inc S).card / 2 = 4 then 0 else 1) * nrm (γ ι) (2 : ℕ) (GS G U ρ S K) ^ 2 := by
    rw [← sum_filter_add_sum_filter_not (EvN G) fun S => (inc S).card / 2 = 4]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => sq_nonneg _) (le_of_eq ?_)
    · obtain ⟨a1, a2⟩ := mem_filter.1 hS
      have he := (mem_filter.1 (mem_erase.1 a1).2).2
      obtain ⟨j, hj⟩ := even_inc G he
      exact mem_filter.2 ⟨mem_univ _, he, by omega⟩
    · rw [sum_filter]
      exact sum_congr rfl fun S _ => by split_ifs <;> simp
  have b := sum_le_sum fun S (hS : S ∈ F) => GS_exc G hU ρ (L := 4) hd hB hB0 hBm hμ h1 (mem_filter.1 hS).2.2
  rw [sum_add_distrib, ← sum_div, sum_comm] at b
  refine a.trans ((add_le_add b g).trans (le_of_eq ?_))
  rw [add_assoc, ← add_sum_erase _ _ (mem_Icc.2 ⟨(by norm_num : 1 ≤ 4), h4⟩),
    ← add_sum_erase _ _ (mem_Icc.2 ⟨(by norm_num : 1 ≤ 4), h4⟩), if_pos rfl, zero_mul, zero_add]
  congr 2
  · refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun K1 _ => ?_
    by_cases hr : r = 0
    · simp [hr]
    · simp only [hr, if_false, and_false, Zd, ← sum_mul, ← mul_sum, hF]
  · exact sum_congr rfl fun L hL => by simp [(mem_erase.1 hL).1]

end generic

def bo (K r : ℕ) : ℚ := ((K - 1)‼ : ℕ) * ((r : ℚ) / 675840) ^ (K / 2)

lemma bo0 (K r : ℕ) : (0 : ℝ) ≤ bo K r := by simp only [bo]; push_cast; positivity
lemma bo_mono (K : ℕ) : Monotone fun r => (bo K r : ℝ) := fun r r' h => by
  have : (r : ℝ) ≤ r' := by exact_mod_cast h
  simp only [bo]; push_cast; gcongr

lemma card_H : (Fintype.card (Fin PRO.H) : ℝ) = 675840 := by
  rw [Fintype.card_fin]; exact_mod_cast (rfl : PRO.H = 675840)

lemma oneLe_bo {U : Matrix (Fin PRO.H) (Fin PRO.H) ℝ} (hU : Flat U) (p : ℕ) :
    OneLe U 2 (2 * p) fun r => (bo (2 * p) r : ℝ) := by
  have h := oneLe_op hU p
  rw [card_H] at h
  simp only [bo, Nat.mul_div_cancel_left p (show 0 < 2 by norm_num)]
  push_cast at h ⊢
  exact h

def gr (zt : ℕ → ℕ → ℚ) (K : ℕ) : ℚ := ∑ r ∈ range 14, ∑ h ∈ range (K / 2 + 1), if Aq r (K - 2 * h) = 0 then 0 else
  chq r ^ 2 / muS r * Aq r (K - 2 * h) * ∑ L ∈ Icc 1 (2 * h), if L = 4 ∧ r = 0 then 0 else bo K (L + r) * zt h L

theorem gamma_gen {U : Matrix (Fin PRO.H) (Fin PRO.H) ℝ} {ρ : ℝ} (hU : Flat U) (hρ : ρ ^ 2 = 24 / 25) (p : ℕ)
    (hp' : p ≤ 26) (zt : ℕ → ℕ → ℚ) (hz : ∀ h ≤ p, ∀ L, 1 ≤ L → L ≤ 2 * h → Zd PRO.lines ρ (2 * L) (2 * h) ≤ zt h L)
    {X : ℚ} (hX : ∑ S ∈ univ.filter (fun S : Names.Sub (Fin PRO.H) 93 => EvenS PRO.lines S ∧ (inc S).card = 8),
      nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * p)) ^ 2 ≤ X) :
    ∑ A, (PRO.lines.psrc U ρ).u A * ∫ y, wick (projK ((PRO.lines.psrc U ρ).S A) ρ (2 * p) -
      projK (PRO.lines.srcInd U ρ) ρ (2 * p)) y ^ 2 ∂(γ (Fin PRO.H)) ≤ ((X / muS 0 + gr zt (2 * p) : ℚ) : ℝ) := by
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
  rw [gamma_sq _ hU.orth hρ0]
  simp only [← nrm2_sq]
  refine (gamma_exc PRO.lines hU.orth ρ (μ := fun r => (muS r : ℝ)) (lineLe hρ (by omega)) (oneLe_bo hU p) (bo0 _)
    (bo_mono _) muS_pos (by rw [muS_sum]; exact sub_le_self _ (by positivity))
    (by rw [Fintype.card_fin]; decide)).trans ?_
  rw [Rat.cast_add, Rat.cast_div]
  refine add_le_add (div_le_div_of_nonneg_right hX (muS_pos 0).le) ?_
  rw [sum_comm, gr, Rat.cast_sum, Nat.mul_div_cancel_left p (show 0 < 2 by norm_num)]
  have A0 : ∀ r n, (0 : ℝ) ≤ Aq r n := fun r n => by
    unfold Aq; split_ifs
    · exact_mod_cast dy0 _
    · simp
  set u : ℕ → ℕ → ℕ → ℝ := fun r h L => if L = 4 ∧ r = 0 then 0 else (bo (2 * p) (L + r) : ℝ) * zt h L with hu
  have u0 : ∀ r h, h ≤ p → ∀ L ∈ Icc 1 (2 * h), 0 ≤ u r h L := fun r h hh L hL => by
    simp only [hu]; split_ifs
    exacts [le_rfl, mul_nonneg (bo0 _ _) ((Zd_nonneg _ _ _).trans (hz h hh L (mem_Icc.1 hL).1 (mem_Icc.1 hL).2))]
  set g : ℕ → ℕ → ℝ := fun r h => (chq r : ℝ) ^ 2 / muS r * Aq r (2 * p - 2 * h) * ∑ L ∈ Icc 1 (2 * h), u r h L with hg
  have g0 : ∀ r h, h ≤ p → 0 ≤ g r h := fun r h hh => by
    have := muS_pos r; have := A0 r (2 * p - 2 * h)
    exact mul_nonneg (by positivity) (sum_nonneg (u0 r h hh))
  have eg : ∀ r, ((∑ h ∈ range (p + 1), if Aq r (2 * p - 2 * h) = 0 then 0 else chq r ^ 2 / muS r * Aq r (2 * p - 2 * h) *
      ∑ L ∈ Icc 1 (2 * h), if L = 4 ∧ r = 0 then 0 else bo (2 * p) (L + r) * zt h L : ℚ) : ℝ) =
      ∑ h ∈ range (p + 1), g r h := by
    intro r
    rw [Rat.cast_sum]
    refine sum_congr rfl fun h _ => ?_
    split_ifs with e
    · simp [hg, e]
    · simp only [hg, hu]; push_cast [apply_ite (Rat.cast : ℚ → ℝ)]; rfl
  simp only [eg]
  refine sum_le_supp (fun r _ hr => ?_) (fun r _ => sum_nonneg fun h hh => g0 r h (by have := mem_range.1 hh; omega))
    fun r _ hr => ?_
  · refine le_of_eq (sum_eq_zero fun L _ => sum_eq_zero fun K1 _ => ?_)
    rw [aRK_big (by simpa using hr) (by omega), mul_zero, ite_self]
  · have hr' : r ≤ 13 := by have := mem_range.1 hr; omega
    have e2 : ∑ h ∈ range (p + 1), g r h = ∑ K1 ∈ (range (p + 1)).image (fun h => 2 * h), g r (K1 / 2) := by
      rw [sum_image fun a _ b _ h => by simpa using h]
      exact sum_congr rfl fun h _ => by rw [Nat.mul_div_cancel_left h (by norm_num)]
    rw [sum_comm, e2]
    refine sum_le_supp (fun K1 hK hK' => ?_) (fun K1 hK => ?_) fun K1 _ hK => ?_
    · have hodd : (2 * p - K1) % 2 ≠ 0 := fun e => hK' (mem_image.2 ⟨K1 / 2, mem_range.2 (by have := mem_range.1 hK; omega),
        by have := mem_range.1 hK; omega⟩)
      have e : aRK dm r (2 * p - K1) = 0 := le_antisymm ((aRK_tab hr' (by omega)).trans (by simp [Aq, hodd])) (aRK_nonneg _ _ _)
      exact le_of_eq (sum_eq_zero fun L _ => by rw [e, mul_zero, ite_self])
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hK
      exact g0 r _ (by have := mem_range.1 hh; omega)
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hK
      have hh' : h ≤ p := by have := mem_range.1 hh; omega
      simp only [hg, Nat.mul_div_cancel_left h (show 0 < 2 by norm_num), mul_sum]
      have c0 : (0 : ℝ) ≤ (chq r : ℝ) ^ 2 / muS r := div_nonneg (sq_nonneg _) (muS_pos r).le
      refine sum_le_supp (fun L hL hL' => ?_) (fun L hL => mul_nonneg (mul_nonneg c0 (A0 _ _)) (u0 r h hh' L hL))
        fun L _ hL => ?_
      · rw [Zd_big norm4 ρ (by simp only [mem_Icc] at hL hL'; omega)]; simp
      · obtain ⟨hL1, hL'⟩ := mem_Icc.1 hL
        simp only [hu]
        split_ifs
        · simp
        · rw [chq_eq r hr', min_eq_left hL']
          have zz := hz h hh' L hL1 hL'
          refine (mul_le_mul (mul_le_mul_of_nonneg_left zz (mul_nonneg c0 (bo0 _ _))) (aRK_tab hr' (by omega))
            (aRK_nonneg _ _ _) (mul_nonneg (mul_nonneg c0 (bo0 _ _)) ((Zd_nonneg _ _ _).trans zz))).trans (le_of_eq ?_)
          ring

lemma G0_op {U : Matrix (Fin PRO.H) (Fin PRO.H) ℝ} {ρ : ℝ} (hU : Flat U) (hρ : ρ ^ 2 = 24 / 25) (p : ℕ)
    (hp' : p ≤ 26) {S : Names.Sub (Fin PRO.H) 93} (h4 : (lns S).card = 4) :
    nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * p)) ^ 2 ≤ bo (2 * p) 4 * wS PRO.lines ρ S (2 * p) := by
  have h := oneLe_bo hU p (lns S ∪ ∅) (cR PRO.lines ρ S ∅) (by rw [union_empty]; exact card_pos.1 (by omega))
  have h2 := nsq_cR PRO.lines ρ S (lineLe hρ (show 2 * p ≤ 52 by omega)) (R := ∅) (empty_mem_powerset _)
  rw [card_empty, cv, sum_eq_single_of_mem (2 * p) (self_mem_range_succ _) fun K1 hK hne => by
    have := mem_range.1 hK
    simp [aRK, piAntidiag_empty_of_ne_zero (show 2 * p - K1 ≠ 0 by omega)]] at h2
  simp only [Nat.sub_self, aRK, univ_eq_empty, piAntidiag_empty_zero, sum_singleton, prod_empty, mul_one] at h2
  rw [show (lns S ∪ ∅).card = 4 by rw [union_empty, h4]] at h
  exact h.trans ((mul_le_mul_of_nonneg_right h2 (bo0 _ _)).trans (le_of_eq (mul_comm _ _)))

end MoulinTracked.Proof.Lines35.Sharp
