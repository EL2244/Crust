import Rime.Model.Functions
import Rime.Proof.Lemmas.Sampler.Accept
namespace Rime.Constants
open Finset Real Rime.Lemmas.Sampler.Rime

theorem powers_getD (z n s : ℕ) {j : ℕ} (hj : j < n) : (powers z n s).getD j 0 = pSeq z j / 2 ^ s := by
  have h0 : ((List.range' 1 8).foldl (fun (pu : ℤ × ℤ) (i : ℕ) => (pu.1 + -pu.2 / (z * i), -pu.2 / (z * i)))
      (2 ^ 256, 2 ^ 256)).1 - 32 = trialsP0 z := by
    unfold trialsP0
    congr 3
    funext pu i
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  have hf : ∀ m : ℕ, (List.range m).foldl (fun (st : ℤ × List ℤ) _ => (st.1 * st.1 / 2 ^ 256, st.1 / 2 ^ s :: st.2))
      (trialsP0 z, []) = (pSeq z m, ((List.range m).map fun j => pSeq z j / 2 ^ s).reverse) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, pSeq, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  unfold powers
  simp only []
  rw [h0, hf, List.reverse_reverse, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem ediv_pow (a : ℤ) (k : ℕ) : (a : ℝ) / 2 ^ k - 1 < ((a / 2 ^ k : ℤ) : ℝ) ∧ ((a / 2 ^ k : ℤ) : ℝ) ≤ (a : ℝ) / 2 ^ k := by
  have := fdiv_pow2 a k
  rwa [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)] at this

theorem table_bounds (z : ℕ) (hz : 2 ^ 30 ≤ z) {j : ℕ} (hj : j < 80) :
    0 ≤ (powers z 80 160).getD j 0 ∧ (((powers z 80 160).getD j 0 : ℤ) : ℝ) ≤ 2 ^ 96 * aE z j ∧
      2 ^ 96 * aE z j - 2 ≤ (((powers z 80 160).getD j 0 : ℤ) : ℝ) := by
  rw [powers_getD z 80 160 hj]
  obtain ⟨h0, hup, hlow⟩ := pSeq_bounds z hz j
  obtain ⟨flo, fhi⟩ := ediv_pow (pSeq z j) 160
  have hcj : (52 : ℝ) * 2 ^ j - 1 ≤ 2 ^ 160 := by
    have : (2 : ℝ) ^ j ≤ 2 ^ 79 := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  refine ⟨Int.ediv_nonneg (by exact_mod_cast h0) (by positivity), ?_, ?_⟩
  · calc _ ≤ (pSeq z j : ℝ) / 2 ^ 160 := fhi
      _ ≤ 2 ^ 256 * aE z j / 2 ^ 160 := div_le_div_of_nonneg_right hup (by positivity)
      _ = 2 ^ 96 * aE z j := by ring
  · have : 2 ^ 96 * aE z j - 1 ≤ (pSeq z j : ℝ) / 2 ^ 160 := by
      rw [le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ 96 * aE z j * 2 ^ 160 = 2 ^ 256 * aE z j := by ring
      nlinarith
    linarith

def expTo (T : List ℤ) (n k : ℕ) : ℤ :=
  (List.range k).foldl (fun a j => if n.testBit j then a * T.getD j 0 / 2 ^ 96 else a) (2 ^ 96)

theorem expTo_bounds (z : ℕ) (hz : 2 ^ 30 ≤ z) (n : ℕ) : ∀ k ≤ 80,
    let e := exp (-((∑ j ∈ range k, if n.testBit j = true then (2 : ℕ) ^ j else 0 : ℕ) : ℝ) / z)
    0 ≤ expTo (powers z 80 160) n k ∧ (expTo (powers z 80 160) n k : ℝ) ≤ 2 ^ 96 * e ∧
      2 ^ 96 * e - 3 * k ≤ (expTo (powers z 80 160) n k : ℝ) := by
  intro k
  induction k with
  | zero => intro _; simp [expTo]; norm_num
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1, h2⟩ := ih (by omega)
    have step : expTo (powers z 80 160) n (k + 1) = if n.testBit k then
        expTo (powers z 80 160) n k * (powers z 80 160).getD k 0 / 2 ^ 96 else expTo (powers z 80 160) n k := by
      unfold expTo; rw [List.range_succ, List.foldl_append]; rfl
    intro e
    simp only [e]
    rw [step, sum_range_succ]
    by_cases hb : n.testBit k = true
    · simp only [hb, if_true]
      obtain ⟨t0, t1, t2⟩ := table_bounds z hz (j := k) (by omega)
      obtain ⟨flo, fhi⟩ := ediv_pow (expTo (powers z 80 160) n k * (powers z 80 160).getD k 0) 96
      set a := expTo (powers z 80 160) n k
      set T := (powers z 80 160).getD k 0
      set S : ℕ := ∑ j ∈ range k, if n.testBit j = true then (2 : ℕ) ^ j else 0
      have he : exp (-((S + 2 ^ k : ℕ) : ℝ) / z) = exp (-(S : ℝ) / z) * aE z k := by
        unfold aE; rw [← exp_add]; congr 1; push_cast; ring
      rw [he]
      have hE0 := exp_pos (-(S : ℝ) / z)
      have hE1 : exp (-(S : ℝ) / z) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
      have ha0 := aE_pos z k
      have ha1 := aE_le_one z k
      have h0' : (0 : ℝ) ≤ a := by exact_mod_cast h0
      have t0' : (0 : ℝ) ≤ T := by exact_mod_cast t0
      rw [Int.cast_mul] at flo fhi
      set E := exp (-(S : ℝ) / z)
      set b := aE z k
      refine ⟨Int.ediv_nonneg (mul_nonneg h0 t0) (by positivity), fhi.trans ?_, le_trans ?_ flo.le⟩
      · rw [div_le_iff₀ (by positivity)]
        calc (a : ℝ) * T ≤ (2 ^ 96 * E) * (2 ^ 96 * b) := mul_le_mul h1 t1 t0' (by positivity)
          _ = _ := by ring
      · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        have ha : (a : ℝ) ≤ 2 ^ 96 := h1.trans (by nlinarith)
        have k0 : (0 : ℝ) ≤ k := by positivity
        have p1 : (a : ℝ) * (2 ^ 96 * b - 2) ≤ a * T := mul_le_mul_of_nonneg_left t2 h0'
        have p2 : (2 ^ 96 * E - 3 * k) * b ≤ a * b := mul_le_mul_of_nonneg_right h2 ha0.le
        have p3 : (k : ℝ) * b ≤ k := by nlinarith
        push_cast
        nlinarith
    · simp only [hb, Bool.false_eq_true, if_false, add_zero]
      refine ⟨h0, h1, le_trans ?_ h2⟩
      push_cast; linarith

theorem expOf_bounds (z : ℕ) (hz : 2 ^ 30 ≤ z) (hz' : z ≤ 2 ^ 72) (x : ℤ) :
    0 ≤ expOf (powers z 80 160) x ∧ (expOf (powers z 80 160) x : ℝ) ≤ 2 ^ 96 * min 1 (exp (-(x : ℝ) / z)) ∧
      2 ^ 96 * min 1 (exp (-(x : ℝ) / z)) - 2 ^ 8 ≤ (expOf (powers z 80 160) x : ℝ) := by
  set n := (min x (2 ^ 80 - 1)).toNat with hn
  have hlt : n < 2 ^ 80 := by omega
  obtain ⟨h0, h1, h2⟩ := expTo_bounds z hz n 80 le_rfl
  rw [sum_testBit 80 n hlt] at h1 h2
  change 0 ≤ expTo _ n 80 ∧ (expTo _ n 80 : ℝ) ≤ _ ∧ _ ≤ (expTo _ n 80 : ℝ)
  have zp : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  rcases le_or_gt x (2 ^ 80 - 1) with hx | hx
  · have he : exp (-(n : ℝ) / z) = min 1 (exp (-(x : ℝ) / z)) := by
      rcases le_total 0 x with h | h
      · have : (n : ℝ) = x := by
          have : (n : ℤ) = x := by omega
          exact_mod_cast this
        rw [this, min_eq_right (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
          (by simpa using (show (0 : ℝ) ≤ x by exact_mod_cast h)) zp.le))]
      · have : n = 0 := by omega
        rw [this, min_eq_left (one_le_exp (div_nonneg (by simpa using (show (x : ℝ) ≤ 0 by exact_mod_cast h)) zp.le))]
        simp
    rw [← he]
    refine ⟨h0, h1, le_trans ?_ h2⟩
    push_cast; linarith
  · have hnv : (n : ℝ) = 2 ^ 80 - 1 := by
      have : (n : ℤ) = 2 ^ 80 - 1 := by omega
      exact_mod_cast this
    have hsmall : exp (-(n : ℝ) / z) < 1 / 2 ^ 96 := by
      have z72 : (z : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hz'
      have : (97 : ℝ) ≤ n / z := by rw [le_div_iff₀ zp, hnv]; nlinarith
      have h2 : (2 : ℝ) ^ 97 ≤ exp 97 := by
        have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ 97 ≤ exp 1 ^ 97 := pow_le_pow_left₀ (by norm_num) this 97
          _ = exp 97 := by rw [← exp_nat_mul]; norm_num
      rw [neg_div, exp_neg, inv_lt_comm₀ (exp_pos _) (by positivity)]
      calc (1 / 2 ^ 96 : ℝ)⁻¹ < 2 ^ 97 := by norm_num
        _ ≤ exp 97 := h2
        _ ≤ _ := exp_le_exp.2 this
    have hz0 : expTo (powers z 80 160) n 80 = 0 := by
      have : (expTo (powers z 80 160) n 80 : ℝ) < 1 := by
        refine h1.trans_lt ?_
        calc (2 : ℝ) ^ 96 * exp (-(n : ℝ) / z) < 2 ^ 96 * (1 / 2 ^ 96) := mul_lt_mul_of_pos_left hsmall (by positivity)
          _ = 1 := by norm_num
      have : expTo (powers z 80 160) n 80 < 1 := by exact_mod_cast this
      omega
    have hle : exp (-(x : ℝ) / z) ≤ exp (-(n : ℝ) / z) := by
      refine exp_le_exp.2 (div_le_div_of_nonneg_right ?_ zp.le)
      have : ((2 ^ 80 - 1 : ℤ) : ℝ) < x := by exact_mod_cast hx
      rw [hnv]; push_cast at this; linarith
    rw [hz0]
    refine ⟨le_rfl, by simpa using (le_min zero_le_one (exp_pos _).le), ?_⟩
    have := min_le_right 1 (exp (-(x : ℝ) / z))
    have : (2 : ℝ) ^ 96 * min 1 (exp (-(x : ℝ) / z)) ≤ 2 ^ 96 * (1 / 2 ^ 96) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    norm_num at this ⊢
    linarith
end Rime.Constants
