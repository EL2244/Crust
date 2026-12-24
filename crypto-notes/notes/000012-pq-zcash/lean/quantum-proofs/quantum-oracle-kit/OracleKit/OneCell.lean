import OracleKit.Notions
/-! K4a, and tools for leaks. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit

section tools
variable {B ι : Type} [Fintype B] {P P' Q Q' : B → Prop} {T U : Matrix B B ℂ} {c d : ℝ}
/-- The entries of T at the pairs in r. -/
def sch (r : B → B → Prop) (T : Matrix B B ℂ) : Matrix B B ℂ := fun b b' => if r b b' then T b b' else 0
theorem sch_ne {r : B → B → Prop} {b b' : B} (h : sch r T b b' ≠ 0) : r b b' ∧ T b b' ≠ 0 := by
  unfold sch at h; split_ifs at h with k
  exacts [⟨k, h⟩, absurd rfl h]
theorem cut_congr {v : B → ℂ} (hv : On Q v) (h : ∀ b b', P b → Q b' → T b b' = U b b') :
    cut P (T *ᵥ v) = cut P (U *ᵥ v) := funext fun b => by
  unfold cut; split_ifs with k
  · refine sum_congr rfl fun b' _ => ?_
    by_cases z : v b' = 0
    · simp [z]
    · exact congrArg (· * v b') (h b b' k (hv b' z))
  · rfl
theorem lk_congr (h : ∀ b b', P b → Q b' → T b b' = U b b') (k : Lk P U Q c) : Lk P T Q c := fun v hv => by
  rw [cut_congr hv h]; exact k v hv
theorem lk_add (k : Lk P T Q c) (l : Lk P U Q d) : Lk P (T + U) Q (c + d) := fun v hv => by
  rw [add_mulVec, cut_add, add_mul]; exact (nm_add _ _).trans (add_le_add (k v hv) (l v hv))
theorem lk_sch {r : B → B → Prop} (h : ∀ b b', P b → Q b' → T b b' ≠ 0 → (r b b' ↔ P' b))
    (k : Lk (fun b => P b ∧ P' b) T Q c) : Lk P (sch r T) Q c := fun v hv => by
  refine le_trans (le_of_eq ?_) (k v hv)
  congr 1; funext b
  by_cases p : P b
  · by_cases p' : P' b
    · simp only [cut, p, p', if_true, and_self]
      refine sum_congr rfl fun b' _ => ?_
      by_cases z : v b' = 0
      · simp [z]
      by_cases t : T b b' = 0
      · simp [sch, t]
      · simp [sch, (h b b' p (hv b' z) t).2 p']
    · simp only [cut, p, p', if_true, and_false, if_false]
      refine sum_eq_zero fun b' _ => ?_
      by_cases z : v b' = 0
      · simp [z]
      by_cases t : T b b' = 0
      · simp [sch, t]
      · simp [sch, mt (h b b' p (hv b' z) t).1 p']
  · simp [cut, p]
/-- Pinching does not raise a norm. -/
theorem lk_pinch {K : Type} (key : B → K) (c0 : 0 ≤ c) (k : Lk P T Q c) : Lk P (sch (fun b b' => key b = key b') T) Q c :=
  Lk.blocks key (fun _ _ z => (sch_ne z).1) c0 fun a =>
    lk_sch (P' := fun b => key b = a) (fun _ _ _ q _ => by rw [q.2]) (k.mono (fun _ _ _ _ p => p.1) fun _ q => q.1)
theorem lk_restrict (c0 : 0 ≤ c) (h : ∀ b b', T b b' ≠ 0 → Q b' → P b → Q' b') (k : Lk P T (fun b => Q b ∧ Q' b) c) :
    Lk P T Q c := by
  simpa using Lk.add_right c0 le_rfl k (lk_zero fun b b' t q p => q.2 (h b b' t q.1 p))
theorem on_split (s : Finset ι) {Qi : ι → B → Prop} {v : B → ℂ} (hv : On Q v) (hQ : ∀ b, Q b → ∃ i ∈ s, Qi i b)
    (u : ∀ b, Q b → ∀ i ∈ s, ∀ j ∈ s, Qi i b → Qi j b → i = j) : v = ∑ i ∈ s, cut (Qi i) v := funext fun b => by
  rw [Finset.sum_apply]
  by_cases z : v b = 0
  · simp [cut, z]
  obtain ⟨i, hi, a⟩ := hQ b (hv b z)
  exact ((sum_eq_single_of_mem i hi fun j hj ne => if_neg fun a' => ne (u b (hv b z) j hj i hi a' a)).trans (if_pos a)).symm
theorem cut_sum (s : Finset ι) (w : ι → B → ℂ) : cut P (∑ i ∈ s, w i) = ∑ i ∈ s, cut P (w i) := by
  funext b; simp only [cut, Finset.sum_apply]; split_ifs
  exacts [rfl, sum_const_zero.symm]
/-- Splitting the input into orthogonal parts: the squared bounds add. -/
theorem lk_cols (s : Finset ι) {Qi : ι → B → Prop} {a : ι → ℝ} (a0 : ∀ i, 0 ≤ a i) (hQ : ∀ b, Q b → ∃ i ∈ s, Qi i b)
    (u : ∀ b, Q b → ∀ i ∈ s, ∀ j ∈ s, Qi i b → Qi j b → i = j) (k : ∀ i ∈ s, Lk P T (fun b => Q b ∧ Qi i b) √(a i)) :
    Lk P T Q √(∑ i ∈ s, a i) := fun v hv => by
  conv_lhs => rw [on_split s hv hQ u, mulVec_sum, cut_sum]
  refine ((nm_sum s _).trans (sum_le_sum fun i hi => k i hi _ hv.cut)).trans ?_
  have e : ∀ i, nm (cut (Qi i) v) = √(nm (cut (Qi i) v) ^ 2) := fun i => (Real.sqrt_sq (nm_nonneg _)).symm
  rw [sum_congr rfl fun i _ => by rw [e i]]
  refine (Real.sum_sqrt_mul_sqrt_le s a0 fun _ => sq_nonneg _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact Real.sqrt_le_iff.2 ⟨nm_nonneg _, sum_cut_le s fun b z => u b (hv b z)⟩
theorem nm_sum_disj (s : Finset ι) {E : ι → B → Prop} {w : ι → B → ℂ} (on : ∀ i, On (E i) (w i))
    (u : ∀ b i j, E i b → E j b → i = j) : nm (∑ i ∈ s, w i) ^ 2 ≤ ∑ i ∈ s, nm (w i) ^ 2 := by
  simp only [nm_sq]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [Finset.sum_apply]
  by_cases z : ∃ i ∈ s, w i b ≠ 0
  · obtain ⟨i, hi, n⟩ := z
    rw [sum_eq_single_of_mem i hi fun j _ ne => by_contra fun n' => ne (u b j i (on j b n') (on i b n))]
    exact single_le_sum (f := fun i => ‖w i b‖ ^ 2) (fun _ _ => sq_nonneg _) hi
  · push Not at z
    rw [sum_eq_zero z]; simpa using sum_nonneg fun _ _ => sq_nonneg _
end tools

variable {Y : Type} [Fintype Y] [Nonempty Y]
/-- S O S for a diagonal O that fixes ⊥. -/
def cU (d : Y → ℂ) : Matrix (Option Y) (Option Y) ℂ := swap * diagonal (fun v => v.elim 1 d) * swap
theorem cU_adj (d : Y → ℂ) : (cU d)ᴴ = cU (star d) := by
  rw [cU, cU, conjTranspose_mul, conjTranspose_mul, swap_adj, diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3; funext v; cases v <;> simp
theorem cU_ne {d : Y → ℂ} (z : ∑ y, d y = 0) {v w : Option Y} (ne : v ≠ w) :
    cU d v w = -((alpha v * alpha w : ℝ) * (v.elim 1 d - 1 + w.elim 1 d)) := by
  have s : ∑ x : Option Y, (alpha x : ℂ) * alpha x * x.elim 1 d = 1 := by
    rw [Fintype.sum_option]
    simp only [← Complex.ofReal_mul, alpha_some, Option.elim, ← mul_sum, z]
    simp [alpha]
  have e : ∑ x : Option Y, (alpha v : ℂ) * alpha x * x.elim 1 d * (alpha x * alpha w) = alpha v * alpha w * 1 :=
    .trans (by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring) (congrArg ((alpha v : ℂ) * alpha w * ·) s)
  rw [cU, mul_apply]
  simp only [mul_diagonal, swap, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, if_true, Complex.ofReal_mul, e, if_neg ne]
  ring
theorem cU_row {d : Y → ℂ} (h : ∀ y, ‖d y‖ ≤ 1) (z : ∑ y, d y = 0) (y : Y) :
    ∑ w : Option Y, alpha w * alpha w * ‖d y - 1 + w.elim 1 d‖ ^ 2 ≤ 6 := by
  have c := card_pos' (Y := Y)
  have s : ∑ y', (starRingEnd ℂ) (d y') = 0 := by rw [← map_sum, z, map_zero]
  have a := h y
  have b : ∑ y', ‖d y - 1 + d y'‖ ^ 2 ≤ Fintype.card Y * (‖d y - 1‖ ^ 2 + 1) := by
    simp only [Complex.sq_norm, Complex.normSq_add, sum_add_distrib, ← mul_sum, ← Complex.re_sum, s, sum_const, card_univ,
      nsmul_eq_mul]
    have : ∑ y', Complex.normSq (d y') ≤ Fintype.card Y := (sum_le_card_nsmul _ _ 1 fun y _ => by
      rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) (h y)).trans_eq (by simp)
    simp only [mul_zero, Complex.zero_re]
    linarith
  rw [Fintype.sum_option]
  simp only [alpha_some, ← mul_sum, Option.elim, sub_add_cancel]
  have b' := (div_le_iff₀' c).2 b
  have a2 := pow_le_one₀ (n := 2) (norm_nonneg _) a
  have a3 : ‖d y - 1‖ ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by rw [norm_one]; linarith)) 2
  rw [one_div_mul_eq_div]
  simp only [alpha, Option.elim]
  linarith
theorem cU_enter {d : Y → ℂ} (h : ∀ y, ‖d y‖ ≤ 1) (z : ∑ y, d y = 0) (J : Y → Prop) (q : ℝ) (t : Thin J q) :
    Lk (In J) (cU d) (fun v => ¬ In J v) √(6 * q) := lk_frob <| by
  rw [sum_in]
  have e : (univ.filter J).card • (1 / (Fintype.card Y : ℝ) * 6) ≤ 6 * q := by
    rw [nsmul_eq_mul, ← mul_assoc]
    linarith [t.div, t.nonneg]
  refine (sum_le_card_nsmul _ _ _ fun y hy => ?_).trans e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cU_row h z y) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases k : In J w
  · rw [if_neg (not_not.2 k)]
    exact mul_nonneg (by positivity) (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))
  · rw [if_pos k, cU_ne z fun e => k ⟨y, e.symm, (mem_filter.1 hy).2⟩, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, ← alpha_some y y]
    exact le_of_eq (by simp only [Option.elim]; ring)
theorem lk_small {T : Matrix (Option Y) (Option Y) ℂ} {J J' : Y → Prop} {q : ℝ} (t : Thin J q) (t' : Thin J' q)
    (h : ∀ y y', J y → J' y' → ‖T (some y) (some y')‖ ≤ 1 / (Fintype.card Y : ℝ) * 3) : Lk (In J) T (In J') (3 * q) := by
  have q0 := t.nonneg
  rw [← Real.sqrt_sq (show 0 ≤ 3 * q by positivity)]
  refine lk_frob ?_
  rw [sum_in]
  simp only [sum_in]
  refine (sum_le_card_nsmul _ _ _ fun y hy => sum_le_card_nsmul _ _ ((1 / (Fintype.card Y : ℝ) * 3) ^ 2)
    fun y' hy' => pow_le_pow_left₀ (norm_nonneg _) (h y y' (mem_filter.1 hy).2 (mem_filter.1 hy').2) 2).trans ?_
  simp only [nsmul_eq_mul]
  have := mul_le_mul t.div t'.div (by positivity) q0
  nlinarith
theorem cU_entry {d : Y → ℂ} (h : ∀ y, ‖d y‖ ≤ 1) (z : ∑ y, d y = 0) {y y' : Y} (ne : some y ≠ some y') :
    ‖cU d (some y) (some y')‖ ≤ 1 / (Fintype.card Y : ℝ) * 3 := by
  rw [cU_ne z ne, norm_neg, norm_mul, alpha_some, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (h y) norm_one.le)) (h y'))).trans_eq
    (by norm_num)
theorem good_cU {d : Y → ℂ} (h : ∀ y, ‖d y‖ ≤ 1) (z : ∑ y, d y = 0) : Good (cU d) := by
  refine ⟨(swap_con.mul fun v => nm_mono fun b => ?_).mul swap_con, cU_enter h z, fun J q t => ?_, fun J J' q t t' k =>
    lk_small t t' fun y y' a b => cU_entry h z fun e => k y a (Option.some.inj e ▸ b)⟩
  · rw [mulVec_diagonal, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by cases b; exacts [by simp, h _])
  · have := (cU_enter (d := star d) (fun y => by simpa using h y) (by
      simp only [Pi.star_apply]; rw [← star_sum, z, star_zero]) J q t).adj (Real.sqrt_nonneg _)
    rwa [cU_adj, star_star] at this
theorem swap_enter {L : Y → Prop} {q : ℝ} (t : Thin L q) : Lk (In L) swap (¬ In L ·) √(2 * q) := lk_frob <| by
  rw [sum_in]
  have e : (univ.filter L).card • (1 / (Fintype.card Y : ℝ) * 2) ≤ 2 * q := by
    rw [nsmul_eq_mul, ← mul_assoc]
    linarith [t.div, t.nonneg]
  refine (sum_le_card_nsmul _ _ _ fun y hy => ?_).trans e
  rw [← alpha_sum (Y := Y), mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases k : In L w
  · rw [if_neg (not_not.2 k)]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  · rw [if_pos k, swap, if_neg fun e => k ⟨y, e.symm, (mem_filter.1 hy).2⟩, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← alpha_some y y]
    exact le_of_eq (by ring)

end OracleKit
