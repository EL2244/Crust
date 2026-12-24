import Glaze.Game.Quantum.At228.Proof.Argument.Degree
import Common.Tools.Given
import JointTest.Proof.Steering
import Glaze.Game.Proof.Argument.Places
/-! # The opened positions -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (on_family poly_eval through_degree through_eval)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Polynomial Function Classical Matrix
open Finset hiding image
open scoped ENNReal

theorem tall_unit {F : Type} [Field F] {e : Fin 7 → F} (inj : Injective e) (ne : ∀ i, e i ≠ 0) :
    IsUnit (Matrix.of fun i (j : Fin 7) => e i ^ (16 + j.val)).det := by
  have : (Matrix.of fun i (j : Fin 7) => e i ^ (16 + j.val)) = diagonal (fun i => e i ^ 16) * vandermonde e := by
    ext i j; simp [pow_add]
  rw [this, det_mul, det_diagonal]
  exact (mul_ne_zero (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ne i)) (det_vandermonde_ne_zero_iff.2 inj)).isUnit

theorem sum_rows {F : Type} [Field F] (f : Fin 23 → F) :
    ∑ r, f r = ∑ r : Fin 16, f (r.castLE (by norm_num)) + ∑ j : Fin 7, f ⟨16 + j, by omega⟩ :=
  Fin.sum_univ_add (a := 16) (b := 7) f

/-- The verifier's rows meet the sent combinations. -/
theorem leafValues_meet (γ t) {e : Fin 7 → Score} (v p top) (inj : Injective e) (ne : ∀ i, e i ≠ 0) (i k) :
    ∑ r, e i ^ r.val * (leafValues γ t e v p top).1 k r = (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) := by
  have solve := congrFun (mulVec_mulVec (fun i => (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r)
    (Matrix.of fun i (j : Fin 7) => e i ^ (16 + j.val)) (Matrix.of fun i (j : Fin 7) => e i ^ (16 + j.val))⁻¹) i
  rw [mul_nonsing_inv _ (tall_unit inj ne), one_mulVec] at solve
  rw [sum_rows, ← eq_sub_iff_add_eq']
  have low (r : Fin 16) : (leafValues γ t e v p top).1 k (r.castLE (by norm_num)) = top k r := dif_pos r.2
  have high (j : Fin 7) : (leafValues γ t e v p top).1 k ⟨16 + j, by omega⟩ = ((Matrix.of fun i (j : Fin 7) => e i ^ (16 + j.val))⁻¹ *ᵥ
      fun i => (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r) j := by
    refine (dif_neg (by simp)).trans (congrArg _ (Fin.ext ?_))
    simp
  simp only [low, high, Fin.val_castLE]
  exact solve

theorem true_values (R : Fin 4 → Fin 23 → Score[X]) (e : Fin 7 → Score) (v : Values) (d : ∀ k r, (R k r).degree ≤ 90)
    (h : 91 ≤ #(agreeing R e v)) (i) (g : Fin 236) :
    v.1 i g = (poly fun r => (R (Fin.ofNat _ (g / 59)) r).eval ((g.val % 59 + 1 : ℕ) : Score)).eval (e i) := by
  let k : Fin 4 := Fin.ofNat _ (g / 59)
  have hk : k.val = g / 59 := Nat.mod_eq_of_lt (by omega)
  have same : rowOf k (v.col i) (v.2 i k) = ∑ r, e i ^ r.val • R k r :=
    eq_of_agree (through_degree (n := 90) (by norm_num) _)
      ((degree_sum_le ..).trans (Finset.sup_le fun r _ => (degree_smul_le ..).trans (d k r))) h fun p hp => by
        rw [(mem_filter.1 hp).2 i k]; simp only [eval_finset_sum, eval_smul, smul_eq_mul]
  have at_node := through_eval (n := 91) (by norm_num)
    (fun t => if t.val < 59 then v.col i (Fin.ofNat _ (59 * k + t)) else v.2 i k (Fin.ofNat _ (t - 59))) ⟨g % 59, by omega⟩
  rw [poly_eval]
  have : (rowOf k (v.col i) (v.2 i k)).eval ((g.val % 59 + 1 : ℕ) : Score) = v.1 i g := by
    refine at_node.trans ((if_pos (Nat.mod_lt _ (by norm_num))).trans ?_)
    have e' : (Fin.ofNat 236 (59 * k + g % 59)).val = g := by
      simp only [Fin.val_ofNat, hk]; omega
    unfold Values.col
    rw [dif_pos (by rw [e']; exact g.2)]
    exact congrArg _ (Fin.ext e')
  rw [← this, same]
  simp only [eval_finset_sum, eval_smul, smul_eq_mul]
  rfl

/-- The chance that the work is done and the positions lie in a family. -/
theorem finish_family (S : Finset (Finset (Fin 8192))) :
    mean (given (Common.unif (Fin 4096 × Finset (Fin 8192))) fun x => #x.2 = 32) (fun w => ind (w.1 = 0 ∧ w.2 ∈ S)) ≤
      #S / (4096 * Nat.choose 8192 32 : ℕ) := by
  let G : Finset (Fin 4096 × Finset (Fin 8192)) := univ ×ˢ powersetCard 32 univ
  have cG : #G = 4096 * Nat.choose 8192 32 := by simp [G, card_powersetCard]
  have some : G.Nonempty := card_pos.1 (by rw [cG]; exact Nat.mul_pos (by norm_num) (Nat.choose_pos (by norm_num)))
  rw [JointTest.Proof.given_unif _ G (fun w => by simp [G, mem_powersetCard]) some, div_eq_mul_inv, ← cG]
  exact on_family _ some 0 S

theorem finish_card {w : Fin 4096 × Finset (Fin 8192)}
    (hw : w ∈ (given (Common.unif (Fin 4096 × Finset (Fin 8192))) fun x => #x.2 = 32).support) : #w.2 = 32 := by
  refine given_passes (test := fun x : Fin 4096 × Finset (Fin 8192) => #x.2 = 32) (fun z => ?_) hw
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 8192))) (n := 32) (by simp)
  exact (PMF.toOuterMeasure_apply_eq_zero_iff ..).1 z |>.notMem_of_mem_left (PMF.mem_support_uniformOfFintype (0, S)) hS

theorem count_inside : (Nat.choose 90 32 * 2 ^ 229) ^ 4 * 2 ≤ (4096 * Nat.choose 8192 32) ^ 4 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem count_equal : 2 ^ 310 ≤ 4096 * Nat.choose 8192 32 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem ratio_le {a b : ℕ} (pos₀ : 0 < b) (key : (a * 2 ^ 229) ^ 4 * 2 ≤ b ^ 4) : (a : ℝ≥0∞) / b ≤ .ofReal (2 ^ (-229.25 : ℝ)) := by
  have pos : (0 : ℝ) < b := by exact_mod_cast pos₀
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos pos]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 4) (by norm_num)).1 ?_)
  have e : ((2 : ℝ) ^ (-229.25 : ℝ)) ^ 4 = ((2 ^ 229) ^ 4 * 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← pow_mul, ← pow_succ, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    norm_num
  have k : ((a : ℝ) * 2 ^ 229) ^ 4 * 2 ≤ (b : ℝ) ^ 4 := by
    have := (Nat.cast_le (α := ℝ)).2 key
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  rwa [e, div_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← mul_assoc, ← mul_pow]
theorem inside_le : (Nat.choose 90 32 : ℝ≥0∞) / (4096 * Nat.choose 8192 32 : ℕ) ≤ .ofReal (2 ^ (-229.25 : ℝ)) :=
  ratio_le (Nat.mul_pos (by norm_num) (Nat.choose_pos (by norm_num))) count_inside

theorem places : Places := by
  refine ⟨fun γ t e v p top R inj ne h => mem_filter.2 ⟨mem_univ _, fun i k => ?_⟩, true_values, fun Γ t q v n => ⟨fun G c => ?_, fun G => ?_⟩⟩
  · rw [← leafValues_meet γ t v p top inj ne]; simp only [h]
  · refine (mean_ind_mono _ fun w hw h => ⟨h.1, mem_powersetCard.2 ⟨h.2, finish_card hw⟩⟩).trans
      ((finish_family (powersetCard 32 G)).trans (le_trans (ENNReal.div_le_div_right ?_ _) inside_le))
    rw [card_powersetCard]; exact_mod_cast Nat.choose_le_choose 32 c
  · refine (mean_ind_mono _ fun w _ h => ⟨h.1, mem_singleton.2 h.2⟩).trans ((finish_family {G}).trans ?_)
    rw [card_singleton, Nat.cast_one, one_div, ← ENNReal.inv_pow, ENNReal.inv_le_inv]
    exact_mod_cast count_equal

end Glaze.Game.At228.Argument
