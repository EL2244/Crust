import Ml87.Glaze.Centred.Game.Proof.Argument.Degree
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Centred.JointTest.Proof.Steering
-- A copy of `Glaze.Centred.Game.Proof.Argument.Places` at the constants of ML-DSA-87.
/-! # The opened positions -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Polynomial Function Classical Matrix
open Finset hiding image
open scoped ENNReal

theorem tall_unit {F : Type} [Field F] {e : Fin 6 → F} (inj : Injective e) (ne : ∀ i, e i ≠ 0) :
    IsUnit (Matrix.of fun i (j : Fin 6) => e i ^ (16 + j.val)).det := by
  have : (Matrix.of fun i (j : Fin 6) => e i ^ (16 + j.val)) = diagonal (fun i => e i ^ 16) * vandermonde e := by
    ext i j; simp [pow_add]
  rw [this, det_mul, det_diagonal]
  exact (mul_ne_zero (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ne i)) (det_vandermonde_ne_zero_iff.2 inj)).isUnit

theorem sum_rows {F : Type} [Field F] (f : Fin 22 → F) :
    ∑ r, f r = ∑ r : Fin 16, f (r.castLE (by norm_num)) + ∑ j : Fin 6, f ⟨16 + j, by omega⟩ :=
  Fin.sum_univ_add (a := 16) (b := 6) f

/-- The verifier's rows meet the sent combinations. -/
theorem leafValues_meet (γ t) {e : Fin 6 → Score} (v p top) (inj : Injective e) (ne : ∀ i, e i ≠ 0) (i k) :
    ∑ r, e i ^ r.val * (leafValues γ t e v p top).1 k r = (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) := by
  have solve := congrFun (mulVec_mulVec (fun i => (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r)
    (Matrix.of fun i (j : Fin 6) => e i ^ (16 + j.val)) (Matrix.of fun i (j : Fin 6) => e i ^ (16 + j.val))⁻¹) i
  rw [mul_nonsing_inv _ (tall_unit inj ne), one_mulVec] at solve
  rw [sum_rows, ← eq_sub_iff_add_eq']
  have low (r : Fin 16) : (leafValues γ t e v p top).1 k (r.castLE (by norm_num)) = top k r := dif_pos r.2
  have high (j : Fin 6) : (leafValues γ t e v p top).1 k ⟨16 + j, by omega⟩ = ((Matrix.of fun i (j : Fin 6) => e i ^ (16 + j.val))⁻¹ *ᵥ
      fun i => (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r) j := by
    refine (dif_neg (by simp)).trans (congrArg _ (Fin.ext ?_))
    simp
  simp only [low, high, Fin.val_castLE]
  exact solve

theorem node_inj (n : ℕ) (h : n < 2 ^ 20) : Injective fun t : Fin n => ((t.val + 1 : ℕ) : Score) := fun a b e => by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  have ha := a.2; have hb := b.2
  rw [Nat.mod_eq_of_lt (by simp only [prime]; omega), Nat.mod_eq_of_lt (by simp only [prime]; omega)] at this
  exact Fin.ext (by omega)
theorem through_eval {n : ℕ} (h : n < 2 ^ 20) (a : Fin n → Score) (t : Fin n) : (through a).eval ((t.val + 1 : ℕ) : Score) = a t :=
  Lagrange.eval_interpolate_at_node a (node_inj n h).injOn (mem_univ t)
theorem through_degree {n : ℕ} (h : n + 1 < 2 ^ 20) (a : Fin (n + 1) → Score) : (through a).degree ≤ n := by
  have := Lagrange.degree_interpolate_lt a ((node_inj _ h).injOn (s := (univ : Finset (Fin (n + 1)))))
  rw [card_univ, Fintype.card_fin] at this
  exact degree_lt_iff_le_pred.1 this
theorem poly_eval {n : ℕ} (a : Fin n → Score) (x : Score) : (poly a).eval x = ∑ r, x ^ r.val * a r := by
  simp only [poly, eval_finset_sum, eval_monomial, mul_comm]

theorem true_values (R : Fin 4 → Fin 22 → Score[X]) (e : Fin 6 → Score) (v : Values) (d : ∀ k r, (R k r).degree ≤ 82)
    (h : 83 ≤ #(agreeing R e v)) (i) (g : Fin 221) :
    v.1 i g = (poly fun r => (R (Fin.ofNat _ (g / 56)) r).eval ((g.val % 56 + 1 : ℕ) : Score)).eval (e i) := by
  let k : Fin 4 := Fin.ofNat _ (g / 56)
  have hk : k.val = g / 56 := Nat.mod_eq_of_lt (by omega)
  have same : rowOf k (v.col i) (v.2 i k) = ∑ r, e i ^ r.val • R k r :=
    eq_of_agree (through_degree (n := 82) (by norm_num) _)
      ((degree_sum_le ..).trans (Finset.sup_le fun r _ => (degree_smul_le ..).trans (d k r))) h fun p hp => by
        rw [(mem_filter.1 hp).2 i k]; simp only [eval_finset_sum, eval_smul, smul_eq_mul]
  have at_node := through_eval (n := 83) (by norm_num)
    (fun t => if t.val < 56 then v.col i (Fin.ofNat _ (56 * k + t)) else v.2 i k (Fin.ofNat _ (t - 56))) ⟨g % 56, by omega⟩
  rw [poly_eval]
  have : (rowOf k (v.col i) (v.2 i k)).eval ((g.val % 56 + 1 : ℕ) : Score) = v.1 i g := by
    refine at_node.trans ((if_pos (Nat.mod_lt _ (by norm_num))).trans ?_)
    have e' : (Fin.ofNat 224 (56 * k + g % 56)).val = g := by
      simp only [Fin.val_ofNat, hk]; omega
    unfold Values.col
    rw [dif_pos (by rw [e']; exact g.2)]
    exact congrArg _ (Fin.ext e')
  rw [← this, same]
  simp only [eval_finset_sum, eval_smul, smul_eq_mul]
  rfl

theorem on_family {α β : Type} (G : Finset (α × β)) (some : G.Nonempty) (a : α) (S : Finset β) :
    mean (PMF.uniformOfFinset G some) (fun w => ind (w.1 = a ∧ w.2 ∈ S)) ≤ #S * (#G : ℝ≥0∞)⁻¹ := by
  refine (mean_ind_mono _ (E' := fun w => w ∈ ((S.map ⟨fun s => (a, s), fun _ _ h => (Prod.ext_iff.1 h).2⟩ : Finset _) : Set _))
    fun w _ h => ?_).trans (mean_ind_mem_le _ (fun a => ?_) _ _ ?_)
  · obtain ⟨b, s⟩ := w
    obtain ⟨rfl, hs⟩ := h
    exact mem_coe.2 (mem_map_of_mem _ hs)
  · rw [PMF.uniformOfFinset_apply]; split_ifs <;> simp
  · rw [Set.encard_coe_eq_coe_finsetCard, card_map]

/-- The chance that the work is done and the positions lie in a family. -/
theorem finish_family (S : Finset (Finset (Fin 8192))) :
    mean (given (Common.unif (Fin 4096 × Finset (Fin 8192))) fun x => #x.2 = 27) (fun w => ind (w.1 = 0 ∧ w.2 ∈ S)) ≤
      #S / (4096 * Nat.choose 8192 27 : ℕ) := by
  let G : Finset (Fin 4096 × Finset (Fin 8192)) := univ ×ˢ powersetCard 27 univ
  have cG : #G = 4096 * Nat.choose 8192 27 := by simp [G, card_powersetCard]
  have some : G.Nonempty := card_pos.1 (by rw [cG]; exact Nat.mul_pos (by norm_num) (Nat.choose_pos (by norm_num)))
  rw [JointTest.Proof.given_unif _ G (fun w => by simp [G, mem_powersetCard]) some, div_eq_mul_inv, ← cG]
  exact on_family _ some 0 S

theorem finish_card {w : Fin 4096 × Finset (Fin 8192)}
    (hw : w ∈ (given (Common.unif (Fin 4096 × Finset (Fin 8192))) fun x => #x.2 = 27).support) : #w.2 = 27 := by
  refine given_passes (test := fun x : Fin 4096 × Finset (Fin 8192) => #x.2 = 27) (fun z => ?_) hw
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 8192))) (n := 27) (by simp)
  exact (PMF.toOuterMeasure_apply_eq_zero_iff ..).1 z |>.notMem_of_mem_left (PMF.mem_support_uniformOfFintype (0, S)) hS

theorem count_inside : (Nat.choose 82 27 * 2 ^ 198) ^ 10 * 2 ≤ (4096 * Nat.choose 8192 27) ^ 10 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem count_equal : 2 ^ 269 ≤ 4096 * Nat.choose 8192 27 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem ratio_le {a b : ℕ} (pos₀ : 0 < b) (key : (a * 2 ^ 198) ^ 10 * 2 ≤ b ^ 10) : (a : ℝ≥0∞) / b ≤ .ofReal (2 ^ (-198.1 : ℝ)) := by
  have pos : (0 : ℝ) < b := by exact_mod_cast pos₀
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos pos]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 10) (by norm_num)).1 ?_)
  have e : ((2 : ℝ) ^ (-198.1 : ℝ)) ^ 10 = ((2 ^ 198) ^ 10 * 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← pow_mul, ← pow_succ, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    norm_num
  have k : ((a : ℝ) * 2 ^ 198) ^ 10 * 2 ≤ (b : ℝ) ^ 10 := by
    have := (Nat.cast_le (α := ℝ)).2 key
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  rwa [e, div_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← mul_assoc, ← mul_pow]
theorem inside_le : (Nat.choose 82 27 : ℝ≥0∞) / (4096 * Nat.choose 8192 27 : ℕ) ≤ .ofReal (2 ^ (-198.1 : ℝ)) :=
  ratio_le (Nat.mul_pos (by norm_num) (Nat.choose_pos (by norm_num))) count_inside

theorem places : Places := by
  refine ⟨fun γ t e v p top R inj ne h => mem_filter.2 ⟨mem_univ _, fun i k => ?_⟩, true_values, fun Γ t q v n => ⟨fun G c => ?_, fun G => ?_⟩⟩
  · rw [← leafValues_meet γ t v p top inj ne]; simp only [h]
  · refine (mean_ind_mono _ fun w hw h => ⟨h.1, mem_powersetCard.2 ⟨h.2, finish_card hw⟩⟩).trans
      ((finish_family (powersetCard 27 G)).trans (le_trans (ENNReal.div_le_div_right ?_ _) inside_le))
    rw [card_powersetCard]; exact_mod_cast Nat.choose_le_choose 27 c
  · refine (mean_ind_mono _ fun w _ h => ⟨h.1, mem_singleton.2 h.2⟩).trans ((finish_family {G}).trans ?_)
    rw [card_singleton, Nat.cast_one, one_div, ← ENNReal.inv_pow, ENNReal.inv_le_inv]
    exact_mod_cast count_equal

end Glaze.Game.Argument
