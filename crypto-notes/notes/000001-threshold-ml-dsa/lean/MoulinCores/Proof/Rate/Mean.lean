import MoulinCores.Proof.Rate.Finner
import Common.Tools.StatDistBind
import Common.Tools.GaussVec
import Common.Tools.Product

/-! # The mean chance that the format fails, over the key and the terms -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.Gauss Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile}

/-! ## Residues other than `q - 1` -/
theorem excess_plain : excess (unif Fq) plainResidue ≤ (q : ℝ≥0∞)⁻¹ := by
  have at_ (x : Fq) (hx : x ≠ -1) : unif Fq x ≤ plainResidue x := by
    have lt : x.val < 8380416 := by
      have h1 : x.val < 8380417 := x.val_lt
      have h2 : x.val ≠ 8380416 := fun e => hx (by
        rw [← ZMod.natCast_zmod_val x, e]; decide +kernel)
      omega
    rw [plainResidue, PMF.map_apply]
    refine le_trans ?_ (ENNReal.le_tsum (⟨x.val, lt⟩ : Fin 8380416))
    rw [if_pos (ZMod.natCast_zmod_val x).symm, unif_apply, unif_apply, ZMod.card, Fintype.card_fin]
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast (by norm_num [q] : 8380416 ≤ q))
  rw [excess, tsum_eq_single (-1) fun x hx => tsub_eq_zero_of_le (at_ x hx)]
  exact tsub_le_self.trans (by rw [unif_apply, ZMod.card])

/-- A vector with no coefficient `q - 1`. -/
abbrev plainVec : PMF (Vec 6 Fq) := each _ fun _ => plainResidue
theorem excess_plainVec : excess (unif (Vec 6 Fq)) plainVec ≤ 1536 * (q : ℝ≥0∞)⁻¹ := by
  rw [unif_pi]
  refine (excess_each ..).trans ((sum_le_card_nsmul _ _ _ fun _ _ => excess_plain).trans_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
theorem excess_terms (T : ℕ) : excess (each T fun _ => unif (Vec 6 Fq)) (each T fun _ => plainVec) ≤ T * (1536 * (q : ℝ≥0∞)⁻¹) := by
  refine (excess_each ..).trans ((sum_le_card_nsmul _ _ _ fun _ _ => excess_plainVec).trans_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The terms, place by place -/
/-- Rows and columns of a table. -/
def flip (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin n → Fin m → X) := ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
theorem each_flip {X : Type} (ν : PMF X) (m n : ℕ) :
    (each m fun _ => each n fun _ => ν).map (flip X m n) = each n fun _ => each m fun _ => ν := by
  ext y
  rw [Subgaussian.map_equiv_apply]
  simp only [each_apply]
  exact prod_comm
/-- Functions that each read one column have independent values. -/
theorem mean_columns {X : Type} (ν : PMF X) (m n : ℕ) (φ : Fin m → (Fin n → X) → ℝ≥0∞) :
    mean (each n fun _ => each m fun _ => ν) (fun d => ∏ i, φ i fun j => d j i) =
      ∏ i, mean (each n fun _ => each m fun _ => ν) fun d => φ i fun j => d j i := by
  rw [← each_flip, mean_map]
  simp only [mean_map]
  refine (mean_each_prod (fun _ => each n fun _ => ν) φ).trans (prod_congr rfl fun i _ => ?_)
  have := mean_each_prod (fun _ : Fin m => each n fun _ => ν) fun l x => if l = i then φ i x else 1
  simp only [prod_ite_eq', mem_univ, if_true] at this
  refine Eq.trans ?_ this.symm
  rw [prod_eq_single i (fun l _ e => by simp only [if_neg e, mean_const]) (by simp)]
  simp only [if_true]
theorem errorOf_column (d : Fin p.T → Vec 6 Fq) (i : Place) : errorOf p d i = errorOf p (fun j _ => d j i) i := by
  simp only [errorOf, centred, Pi.add_apply, Pi.sub_apply, Profile.moved, Profile.total, List.sum_ofFn, List.map_ofFn, Finset.sum_apply,
    comp_def]

/-! ## What a place reads of `t` -/
/-- The places of `t` that the coefficient `i` of `c t₀` reads. -/
def readsOf (c : Chal) (i : Place) : Finset Place := {j | j.divNat = i.divNat ∧ c (i.modNat - j.modNat) ≠ 0}
theorem scale_reads (c : Chal) (i : Place) {t t' : Vec 6 Fq} (h : ∀ j ∈ readsOf c i, t j = t' j) :
    scale c (low t) i = scale c (low t') i := by
  simp only [scale, ringMul]
  refine sum_congr rfl fun e _ => ?_
  by_cases z : c (i.modNat - e) = 0
  · simp only [z, Int.cast_zero, neg_zero, ite_self, zero_mul]
  · rw [low_form, low_form, h _ (mem_filter.2 ⟨mem_univ _, Negacyclic.divNat_pair _ _, by rwa [Negacyclic.modNat_pair]⟩)]
theorem few_readers {c : Chal} (hc : Fit c) (j : Place) : #{i | j ∈ readsOf c i} ≤ 49 := by
  have few : #{k | c k ≠ 0} ≤ 49 := by
    have : (#{k | c k ≠ 0} : ℤ) ≤ ∑ k, |c k| := by
      rw [card_filter, Nat.cast_sum]
      exact sum_le_sum fun k _ => by split_ifs with h; exacts [Int.one_le_abs h, abs_nonneg _]
    have := hc.2.2; omega
  refine le_trans (card_le_card_of_injOn (fun i => i.modNat - j.modNat) (fun i hi => ?_) fun i hi i' hi' e => ?_) few
  · simp only [readsOf, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢; exact hi.2
  · simp only [readsOf, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hi'
    exact finProdFinEquiv.symm.injective (Prod.ext (hi.1.symm.trans hi'.1) (sub_left_injective e))

/-! ## The mean of the product -/
theorem rpow_mean_le {X : Type} (P : PMF X) (y : X → ℝ≥0∞) : mean P y ^ (49 : ℝ) ≤ mean P fun x => y x ^ (49 : ℝ) := by
  have := mean_rpow_le P (fun x => y x ^ (49 : ℝ)) (θ := 49⁻¹) (by norm_num) (by norm_num)
  simp only [ENNReal.rpow_rpow_inv (show (49 : ℝ) ≠ 0 by norm_num)] at this
  exact (ENNReal.rpow_le_rpow this (by norm_num)).trans_eq (ENNReal.rpow_inv_rpow (by norm_num) _)

theorem mean_product (fin : Finner) {c : Chal} (hc : Fit c) {M y : ℝ} (M0 : 0 ≤ M) (y0 : 0 ≤ y) (hy : M ^ 1536 ≤ y ^ 49)
    (one : ∀ i, mean plainVec (fun t => mean (each p.T fun _ => plainVec) fun d =>
      .ofReal (Real.exp (49 * load p (errorOf p d i + scale c (low t) i)))) ≤ .ofReal M) :
    mean plainVec (fun t => mean (each p.T fun _ => plainVec) fun d =>
      .ofReal (Real.exp (∑ i, load p ((errorOf p d + scale c (low t)) i)))) ≤ .ofReal y := by
  let f (i : Place) (t : Vec 6 Fq) : ℝ≥0∞ := mean (each p.T fun _ => plainVec) fun d =>
    .ofReal (Real.exp (load p (errorOf p d i + scale c (low t) i)))
  have split (t : Vec 6 Fq) : mean (each p.T fun _ => plainVec) (fun d =>
      .ofReal (Real.exp (∑ i, load p ((errorOf p d + scale c (low t)) i)))) = ∏ i, f i t := by
    have := mean_columns plainResidue (6 * 256) p.T fun i x =>
      .ofReal (Real.exp (load p (errorOf p (fun j _ => x j) i + scale c (low t) i)))
    simp only [← errorOf_column] at this
    refine Eq.trans (mean_congr _ fun d _ => ?_) this
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp only [Pi.add_apply, Int.cast_add]
  simp only [split]
  refine (fin Place Fq _ 49 _ (readsOf c) f (by norm_num) (few_readers hc) fun i t t' h => by
    simp only [f, scale_reads c i h]).trans ?_
  have each_le (i : Place) : mean plainVec (fun t => f i t ^ ((49 : ℕ) : ℝ)) ≤ .ofReal M := by
    refine le_trans (mean_mono _ fun t _ => ?_) (one i)
    rw [Nat.cast_ofNat]
    refine (rpow_mean_le ..).trans_eq (mean_congr _ fun d _ => ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, mul_comm]
  refine (prod_le_pow_card _ _ _ fun i _ => ENNReal.rpow_le_rpow (each_le i) (by norm_num)).trans ?_
  rw [card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow M0]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hy) (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_pow y0, ← ENNReal.rpow_natCast, ENNReal.rpow_rpow_inv (by norm_num)]

theorem pow_le_of_nat {a b y m n : ℕ} (b0 : 0 < b) (h : a ^ m ≤ y ^ n * b ^ m) : ((a : ℝ) / b) ^ m ≤ (y : ℝ) ^ n := by
  rw [div_pow, div_le_iff₀ (by positivity)]; exact_mod_cast h

theorem meanFailing (fin : Finner) (one : OnePlace) : MeanFailing := by
  intro p c ok rows hc
  have F1 (δ) : failing p δ ≤ 1 := min_le_left ..
  have step : mean (unif (Vec 6 Fq)) (fun t => mean (each p.T fun _ => unif (Vec 6 Fq)) fun d => failing p (errorOf p d + scale c (low t))) ≤
      mean plainVec (fun t => mean (each p.T fun _ => plainVec) fun d => failing p (errorOf p d + scale c (low t))) +
        (p.T + 1) * (1536 * (q : ℝ≥0∞)⁻¹) := by
    refine (mean_le_add_excess _ plainVec fun t => mean_le_one _ fun _ => F1 _).trans ?_
    rw [add_mul, one_mul, ← add_assoc]
    refine add_le_add ?_ excess_plainVec
    rw [← mean_add_const]
    exact mean_mono _ fun t _ => (mean_le_add_excess _ _ fun _ => F1 _).trans (add_le_add_right (excess_terms _) _)
  have main {M y : ℝ} (M0 : 0 ≤ M) (y0 : 0 ≤ y) (hy : M ^ 1536 ≤ y ^ 49) (e : (if p.T = 17 then 1.262 else 1.2347) = M) :
      mean plainVec (fun t => mean (each p.T fun _ => plainVec) fun d => failing p (errorOf p d + scale c (low t))) ≤
        .ofReal (longTerm p + (1 + bits 80) / (1 + hintTilt p) ^ 56 * y) := by
    have l0 : 0 ≤ longTerm p := by unfold longTerm; split_ifs <;> norm_num
    have k0 : 0 ≤ (1 + bits 80) / (1 + hintTilt p) ^ 56 := by
      have : 0 ≤ hintTilt p := by unfold hintTilt; split_ifs <;> norm_num
      have : 0 ≤ bits 80 := (Real.rpow_pos_of_pos two_pos _).le
      positivity
    have pt (δ : Vec 6 ℤ) : failing p δ ≤ .ofReal ((1 + bits 80) / (1 + hintTilt p) ^ 56) *
        .ofReal (Real.exp (∑ i, load p (δ i))) + .ofReal (longTerm p) := by
      rw [← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_add (mul_nonneg k0 (Real.exp_pos _).le) l0, add_comm, div_mul_eq_mul_div]
      exact min_le_right ..
    refine (mean_mono _ fun t _ => mean_mono _ fun d _ => pt _).trans ?_
    simp only [mean_add_const, mean_mul]
    rw [ENNReal.ofReal_add l0 (mul_nonneg k0 y0), add_comm, ENNReal.ofReal_mul k0]
    exact add_le_add_right (mul_le_mul_right (mean_product fin hc M0 y0 hy fun i => e ▸ one p c i ok rows hc) _) _
  have small : bits 80 ≤ 1 / 1000 := by
    rw [bits, show (80 : ℝ) = (80 : ℕ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num
  have tail (T : ℕ) : ((T : ℝ≥0∞) + 1) * (1536 * (q : ℝ≥0∞)⁻¹) = .ofReal ((T + 1) * (1536 / 8380417)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv]
    norm_num [q]
  have b0 : 0 ≤ bits 80 := (Real.rpow_pos_of_pos two_pos _).le
  refine step.trans ?_
  rw [tail]
  rcases rows.2 with ⟨hT, -⟩ | ⟨hT, -⟩
  · have hy : (1.262 : ℝ) ^ 1536 ≤ 1480 ^ 49 := by
      have := pow_le_of_nat (a := 12620) (b := 10000) (y := 1480) (m := 1536) (n := 49) (by norm_num) (by decide +kernel)
      rwa [show ((12620 : ℕ) : ℝ) / (10000 : ℕ) = 1.262 by norm_num, Nat.cast_ofNat] at this
    refine (add_le_add_left (main (by norm_num) (by norm_num) hy (if_pos hT)) _).trans ?_
    simp only [longTerm, hintTilt, if_pos hT]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hT]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 + bits 80) / (1 + 0.16) ^ 56 ≤ (1 + 1 / 1000) / (1 + 0.16 : ℝ) ^ 56 := by gcongr
    norm_num at this ⊢
    linarith
  · have ne : p.T ≠ 17 := by omega
    have hy : (1.2347 : ℝ) ^ 1536 ≤ 745 ^ 49 := by
      have := pow_le_of_nat (a := 12347) (b := 10000) (y := 745) (m := 1536) (n := 49) (by norm_num) (by decide +kernel)
      rwa [show ((12347 : ℕ) : ℝ) / (10000 : ℕ) = 1.2347 by norm_num, Nat.cast_ofNat] at this
    refine (add_le_add_left (main (by norm_num) (by norm_num) hy (if_neg ne)) _).trans ?_
    simp only [longTerm, hintTilt, if_neg ne]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hT]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 + bits 80) / (1 + 0.14) ^ 56 ≤ (1 + 1 / 1000) / (1 + 0.14 : ℝ) ^ 56 := by gcongr
    norm_num at this ⊢
    linarith

end MoulinCores.Rate
