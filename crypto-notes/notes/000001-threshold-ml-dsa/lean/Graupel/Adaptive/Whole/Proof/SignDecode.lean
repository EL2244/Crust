import Common.Tools.GaussTail
import Graupel.Adaptive.Proof.Prices
import Graupel.Adaptive.Whole.Proof.SignPlan
import Graupel.Proof.SignLabelTie
/-! # Graupel under adaptive corruption: the symbols of an open lock decode, and those of a shut lock do not -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Real Finset Function Common Common.Gauss Graupel.Lock Graupel.Adaptive Graupel.Proof
open scoped ENNReal

/-- Both tails of a Gaussian around a real centre. -/
theorem tails {s l T : ℝ} (hs : 1 ≤ s) (hl : 0 ≤ l) (u : ℝ) (h : 1 + l ^ 2 * s ^ 2 / 2 - l * T ≤ -(2000 : ℕ)) :
    mean (gauss s u) (fun x => ind (T ≤ |x - u|)) ≤ 2 * (2 ^ 2000)⁻¹ := by
  have d : delta 1 ≤ 1 / 2 ^ 11 := delta_le_pow 11 0 1 one_pos le_rfl (by norm_num) le_rfl (by norm_num)
  have f := factor_le d (by norm_num)
  have one (e : ℝ) (he : e ^ 2 = 1) : mean (gauss s u) (fun x => ind (T ≤ e * (x - u))) ≤ (2 ^ 2000)⁻¹ := by
    refine (chernoff _ (fun x : ℤ => e * (x - u)) (K := 1 + l ^ 2 * s ^ 2 / 2) hl ?_).trans ?_
    · simp only [← mul_assoc]
      refine (mgf_le_centre le_rfl hs u (l * e)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_pow, he, mul_one, exp_add]
      exact mul_le_mul_of_nonneg_right (f.trans (by linarith [add_one_le_exp (1 : ℝ)])) (exp_pos _).le
    · refine (ENNReal.ofReal_le_ofReal ((exp_le_exp.2 h).trans (show _ ≤ ((2 : ℝ) ^ 2000)⁻¹ from ?_))).trans_eq ?_
      · rw [exp_neg, ← mul_one ((2000 : ℕ) : ℝ), exp_nat_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) _)
      · rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [two_mul]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le ..).trans
    (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))))
  rcases le_abs.1 hx with a | a
  exacts [.inl (by linarith), .inr (by linarith)]
/-- A place with the offset 0 or 1/2 shows its bit. -/
theorem place_le (N : ℕ) [NeZero N] (b : Bool) : mean ((wrappedDraw N 1 (0 + if b then 1 / 2 else 0)).map Int.cast)
    (fun y : Symbol => ind (¬ (Near0 y ↔ ¬ b))) ≤ 4 * (2 ^ 2000)⁻¹ := by
  rw [mean_map, wrappedDraw, mean_bind, realError, mean_bind]
  refine mean_le _ fun r _ => ?_
  rw [mean_map, show (4 : ℝ≥0∞) * (2 ^ 2000)⁻¹ = 2 * (2 ^ 2000)⁻¹ + 2 * (2 ^ 2000)⁻¹ by ring]
  refine le_trans (mean_mono _ fun k _ => ?_) ((mean_add_const ..).trans_le (add_le_add
    (tails (s := 1.5) (l := 40) (T := 100) (by norm_num) (by norm_num) (-gridPoint r) (by norm_num)) le_rfl))
  by_cases far : (100 : ℝ) ≤ |k - -gridPoint r|
  · rw [ind_pos far]; exact (mean_ind_le_one ..).trans le_self_add
  rw [ind_neg far, zero_add (2 * _)]
  refine le_trans (mean_ind_mono _ fun Y _ hY => ?_) (tails (s := 1) (l := 20) (T := 200) le_rfl (by norm_num) _ (by norm_num))
  by_contra near
  obtain ⟨a1, a2⟩ := abs_lt.1 (not_le.1 far)
  obtain ⟨c1, c2⟩ := abs_lt.1 (not_le.1 near)
  have v : (((Y : Symbol).val : ℕ) : ℤ) = Y % (2 ^ 11 : ℕ) := ZMod.val_intCast Y
  dsimp only at c1 c2
  cases b
  · have l : (-500 : ℤ) < Y := by exact_mod_cast (by norm_num at c1 ⊢; linarith : (-500 : ℝ) < Y)
    have u : Y < (500 : ℤ) := by exact_mod_cast (by norm_num at c2 ⊢; linarith : (Y : ℝ) < 500)
    exact hY ⟨fun _ => nofun, fun _ => by unfold Near0; omega⟩
  · have l : (524 : ℤ) < Y := by exact_mod_cast (by norm_num at c1 ⊢; linarith : (524 : ℝ) < Y)
    have u : Y < (1524 : ℤ) := by exact_mod_cast (by norm_num at c2 ⊢; linarith : (Y : ℝ) < 1524)
    exact hY ⟨fun n => by unfold Near0 at n; omega, fun n => (n rfl).elim⟩
/-- The bit that a place carries. -/
def carried (sd : Key) (ι : Fin 1280) : Bool := if h : ι.val < 256 then (sd ⟨ι / 8, by omega⟩).val.testBit (ι % 8) else false
theorem byte_bits : ∀ v : Fin 256, Fin.ofNat 256 (∑ b : Fin 8, if v.val.testBit b then 2 ^ b.val else 0) = v := by decide +kernel
theorem decoded_eq {sd : Key} {y : Fin 1280 → Symbol} (h : ∀ ι, Near0 (y ι) ↔ ¬ carried sd ι) : decoded y = some sd := by
  rw [decoded, if_pos fun ι l => (h ι).2 (by simp [carried, not_lt.2 l])]
  refine congrArg some (funext fun i => Eq.trans (congrArg _ (sum_congr rfl fun b _ => ?_)) (byte_bits (sd i)))
  have e : carried sd ⟨8 * i + b, by omega⟩ = (sd i).val.testBit b := by
    rw [carried, dif_pos (by dsimp only; omega)]
    congr 3
    · exact Fin.ext (by dsimp only; omega)
    · dsimp only; omega
  rw [if_congr (h _) rfl rfl, e, ite_not]
set_option exponentiation.threshold 2000 in
theorem decodes : Decodes := by
  refine ⟨fun C τ l' sd => ?_, ?_⟩
  · refine (mean_ind_mono _ (E' := fun y => ∃ ι ∈ univ, ¬ (Near0 (y ι) ↔ ¬ carried sd ι)) fun y _ n => ?_).trans
      ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (4 * (2 ^ 2000)⁻¹) fun ι _ => ?_).trans ?_))
    · by_contra c
      exact n (decoded_eq fun ι => not_not.1 fun q => c ⟨ι, mem_univ _, q⟩)
    · refine (mean_each_update (n := 1280) _ ι _).trans_le ?_
      simp only [update_self, mean_const]
      refine le_of_eq_of_le (congrArg (mean · _) (congrArg (fun o => (wrappedDraw _ 1 (0 + o)).map Int.cast) ?_))
        (place_le (2 ^ C.bits) (carried sd ι))
      simp only [asking, carried]
      split <;> simp
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp),
        show (2 : ℝ≥0∞) ^ 2000 = 2 ^ 960 * 2 ^ 1040 by rw [← pow_add], ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      exact_mod_cast (by norm_num : 1280 * 4 ≤ 2 ^ 1040)
  · have half : mean (unif Symbol) (fun y => ind (Near0 y)) ≤ 2⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le, mul_two]
      refine le_of_eq_of_le (congrArg _ (mean_unif_equiv (Equiv.addRight 1024) _).symm) ?_
      rw [← mean_add]
      refine mean_le_one _ fun y => le_of_le_of_eq (add_le_add le_rfl (ind_mono fun a b => ?_)) (ind_add_ind_not _)
      have v : (y + 1024).val = (y.val + 1024) % 2 ^ 11 := ZMod.val_add y 1024
      have := y.val_lt
      simp only [Near0, Equiv.coe_addRight, v] at a b
      omega
    refine (mean_mono _ (g' := fun y => ∏ ι, ind (256 ≤ ι.val → Near0 (y ι))) fun y _ => ?_).trans ?_
    · by_cases c : ∀ ι : Fin 1280, 256 ≤ ι.val → Near0 (y ι)
      · exact (ind_le_one _).trans_eq (prod_eq_one fun ι _ => ind_pos (c ι)).symm
      · rw [decoded, if_neg c, ind_neg (not_not.2 rfl)]; exact zero_le
    rw [Sign.Labels.unif_each, mean_each_prod (fun _ => unif Symbol) fun (ι : Fin 1280) y => ind (256 ≤ ι.val → Near0 y)]
    refine (prod_le_prod' (g := fun ι : Fin 1280 => if 256 ≤ ι.val then 2⁻¹ else 1) fun ι _ => ?_).trans ?_
    · split_ifs with l
      exacts [(mean_ind_mono _ fun y _ a => a l).trans half, mean_ind_le_one ..]
    rw [prod_ite, prod_const_one, mul_one, prod_const, ENNReal.inv_pow,
      show #(filter (fun ι : Fin 1280 => 256 ≤ ι.val) univ) = 1024 by decide +kernel]
    exact pow_le_pow_right_of_le_one' (by simp) (by norm_num)
end Graupel.Falls.Signer
