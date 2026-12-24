import ExactSeeds.Filter.Statement.Online
import ExactSeeds.Filter.Proof.ShortFew
import ExactSeeds.Proof.Kept
/-! # The mean distance for kept polynomials on `Y'`

The steps are those of `ExactSeeds/Proof/Kept`, for coefficients in `[lo, lo + w]`. -/
noncomputable section
set_option exponentiation.threshold 2000
namespace ExactSeeds.Filter.Proof.Short
open Classical Finset Common Common.Regularity Common.Regularity.Ring Common.Regularity.Windows Common.Regularity.Chars Common.Regularity.Slots
open ExactSeeds.Proof.Kept hiding Digit coeff mass gap few many mass_nonneg gap_le_one gamma sum_digit norm_gamma gamma_zero digit digit_injective Dies dies_le dies_of_zeros four_le vanish gap_cut shifted_le coeff_glue given lift fewMean manyMean shape_envY
open ExactSeeds.Proof.Kept.Core
open scoped BigOperators
attribute [local irreducible] piece slots freqs zeros
variable (lo : ℤ) (w : ℕ)

abbrev Digit := Fin (w + 1)
variable {w}
def digit (a : Digit w) : Fq := ((lo + a.val : ℤ) : Fq)
def coeff {n : ℕ} (v : Vec n (Digit w)) : Vec n Fq := fun i => digit lo (v i)
variable (w)
def mass (A : Mat) (b : Vec 6 Fq) (v : Vec 6 Look) : ℝ := 𝔼 u : Vec 2 (Digit w), if lowView (b + A.app (glue 0 (coeff lo u))) = v then 1 else 0
def gap (A : Mat) (b : Vec 6 Fq) : ℝ := ∑ v, max (flat v - mass lo w A b v) 0
theorem coeff_glue (y : Vec 3 (Digit w)) (u : Vec 2 (Digit w)) : coeff lo (glue y u) = glue (coeff lo y) 0 + glue 0 (coeff lo u) := by
  funext i
  simp only [coeff, glue, Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp only [add_zero, zero_add]
theorem given (A : Mat) : statDist ((fun y => (keptOf y, lowView (A.app (modq y)))) <$> boxInt 5 lo w)
    (do pure (← boxInt 3 lo w, lowView (← unif (Vec 6 Fq)))) ≤ 𝔼 y : Vec 3 (Digit w), gap lo w A (A.app (glue (coeff lo y) 0)) := by
  have a : ((fun y => (keptOf y, lowView (A.app (modq y)))) <$> boxInt 5 lo w) = (unif (Vec 5 (Digit w))).map fun z =>
      ((fun i => lo + (keptOf z i).val : Vec 3 ℤ), lowView (A.app (coeff lo z))) := ext_mean fun φ => by
    simp only [boxInt, mean_map', mean_map]; rfl
  have b : (do pure (← boxInt 3 lo w, lowView (← unif (Vec 6 Fq))) : PMF _) = (unif (Vec 5 (Digit w))).bind fun z => (unif (Vec 6 Fq)).map fun v =>
      ((fun i => lo + (keptOf z i).val : Vec 3 ℤ), lowView v) := ext_mean fun φ => by
    simp only [boxInt, mean_map', mean_map, mean_bind', mean_bind, mean_pure']
    rw [← mean_unif_congr glueE, mean_unif_prod]
    refine congrArg _ (funext fun y => ((mean_congr _ fun u _ => ?_).trans (mean_const _ _)).symm)
    rw [show keptOf (glueE (y, u)) = y from congrArg Prod.fst (glueE.left_inv (y, u))]
  rw [a, b]
  refine (statDist_parts glueE _ (fun y i => lo + (y i).val) (fun y u => ?_) _ lowView).trans_eq (expect_congr rfl fun y _ => ?_)
  · rw [show keptOf (glueE (y, u)) = y from congrArg Prod.fst (glueE.left_inv (y, u))]
  · rw [statDist_maps, gap]
    refine sum_congr rfl fun v _ => ?_
    rw [flat_eq, mass]
    simp only [glueE, Equiv.coe_fn_mk, coeff_glue, app_add]
theorem mass_nonneg (A : Mat) (b : Vec 6 Fq) (v : Vec 6 Look) : 0 ≤ mass lo w A b v := expect_nonneg fun _ _ => by split_ifs <;> norm_num
theorem gap_le_one (A : Mat) (b : Vec 6 Fq) : gap lo w A b ≤ 1 := by
  refine (sum_le_sum fun v _ => max_le (sub_le_self _ (mass_nonneg lo w A b v)) ?_).trans_eq sum_flat
  exact prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
def gamma (A : Mat) (ν : Vec 6 Fq) : ℂ := 𝔼 u : Vec 2 (Digit w), wave ZMod.stdAddChar ν (A.app (glue 0 (coeff lo u)))
theorem gamma_zero (A : Mat) : gamma lo w A 0 = 1 := by
  simp only [gamma, wave, Pi.zero_apply, zero_mul, sum_const_zero, neg_zero, AddChar.map_zero_eq_one, Fintype.expect_const]
theorem gap_cut (A B : Mat) (b : Vec 6 Fq) : gap lo w (A + cut B) b = gap lo w A b := by
  simp only [gap, mass, Regularity.add_app, cut_fresh, add_zero]
variable {w} (hw : 1048480 ≤ w + 1 ∧ w + 1 ≤ 1048576)
include hw
theorem sum_digit (x : Fq) : ‖∑ t : Digit w, (ZMod.stdAddChar (-(x * digit lo t)) : ℂ)‖ = (w + 1 : ℕ) * dir (w + 1) x := by
  have := norm_span lo (W := w + 1) (by omega) (by unfold q; omega) x
  rw [hat_eq, ← norm_sumAt_neg, sumAt, span, sum_image (span_injOn _ (by unfold q; omega)), sum_range] at this
  simp only [neg_mul] at this
  exact this
theorem norm_gamma (A : Mat) (ν : Vec 6 Fq) : ‖gamma lo w A ν‖ = ∏ i, dir (w + 1) (freshOf (adj A ν) i) := by
  have e (u : Vec 2 (Digit w)) : wave ZMod.stdAddChar ν (A.app (glue 0 (coeff lo u))) =
      wave ZMod.stdAddChar (freshOf (adj A ν)) fun i => digit lo (u i) := by
    rw [wave, adj_dot, sum_glue]
    rfl
  rw [gamma, (expect_congr rfl fun u _ => e u).trans (expect_wave (digit lo) (freshOf (adj A ν))), norm_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_div, sum_digit lo hw, Fintype.card_fin, Complex.norm_natCast, mul_div_cancel_left₀ _ (by positivity)]
theorem fourier (A : Mat) : ∃ F : Vec 6 Fq → ℝ, (∀ b, gap lo w A b ≤ 1 / 2 ^ 205 + few (w + 1) A + F b) ∧ 𝔼 b, F b ^ 2 ≤ 8201 ^ 65 * many (w + 1) A := by
  have h := cells
  have hψ := ZMod.isPrimitive_stdAddChar q
  have n0 (c : Look) : (0 : ℝ) ≤ #(piece c) / q := by positivity
  refine ⟨fun b => ∑ v : Vec 6 Look with #{k | (v k).2 ≠ none} ≤ 65,
    ‖Core.share piece (gamma lo w A) ZMod.stdAddChar (freqs 129 256) b v‖, fun b => ?_, ?_⟩
  · have e := excess_le piece (gamma lo w A) split (gamma_zero lo w A) b (mass_nonneg lo w A b)
      (fun v => mass_eq piece hψ _ b v _ fun u => by
        simp only [mem_piece]; exact funext_iff) fun v => #{k | (v k).2 ≠ none} ≤ 65
    have m := moduli piece (gamma lo w A) (ψ := ZMod.stdAddChar) (f := mix chi (dir 522752))
      (fun x => by rw [ZMod.card]; exact env_moduli h x) (freqs 1 128) b
    have t := tail_le (K := Fin (6 * 256)) (fun c : Look => c.2 ≠ none) n0 (u := 23) (by norm_num) 65
    rw [sum_weight h, Fintype.card_fin] at t
    rw [ZMod.card] at e
    simp only [norm_gamma lo hw] at m
    exact e.trans (add_le_add (add_le_add (t.trans tail_number) m) le_rfl)
  · have s := squares piece (gamma lo w A) hψ (ω := fun c => #(piece c) / q * if c.2 ≠ none then 8201 else 1)
      (fun c => mul_nonneg (n0 c) (by split_ifs <;> norm_num)) (fun c hc => ?_)
      (g := mix (1 / 2 ^ 22) fun x => dir 522752 x ^ 2) (fun x => by rw [ZMod.card]; exact env_squares h x)
      (freqs 129 256) {v : Vec 6 Look | #{k | (v k).2 ≠ none} ≤ 65}
    · have wt := weight_le (K := Fin (6 * 256)) (fun c : Look => c.2 ≠ none) n0 sum_pieces_div (u := 8201) (by norm_num) 65
      have sq (ν : Vec 6 Fq) : ‖gamma lo w A ν‖ ^ 2 = ∏ i, dir (w + 1) (freshOf (adj A ν) i) ^ 2 := by
        rw [norm_gamma lo hw, prod_pow]
      simp only [sq] at s
      refine s.trans (mul_le_mul_of_nonneg_right wt (sum_nonneg fun ν _ => mul_nonneg (prod_nonneg fun k _ => ?_)
        (prod_nonneg fun _ _ => sq_nonneg _)))
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
    · rcases mul_eq_zero.1 hc with e | e
      · rw [q_eq, div_eq_zero_iff, Nat.cast_eq_zero, card_eq_zero] at e
        exact e.resolve_right (by norm_num)
      · split_ifs at e <;> norm_num at e

theorem digit_injective : Function.Injective (digit lo (w := w)) := fun a b h => by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 h
  have ha := a.isLt
  have hb := b.isLt
  simp only [q, Nat.cast_ofNat] at hk
  exact Fin.ext (by omega)
/-- The polynomial vanishes at the slots in J. -/
def Dies (lo : ℤ) {w : ℕ} (J : Finset (Fin 256)) (p : Fin 256 → Digit w) : Prop := ∀ i ∈ J, ev (rt i) (fun e => digit lo (p e)) = 0
theorem dies_le {J : Finset (Fin 256)} (hJ : #J = 4) : (𝔼 p : Fin 256 → Digit w, if Dies lo J p then 1 else 0 : ℝ) ≤ 1 / 2 ^ 79 := by
  have h := share_le (D := Digit w) (a := 4) (b := 252) (Dies lo J) (fun p k => p (Fin.natAdd 4 k)) fun p p' hp hp' e => by
    have z := low_zero J ((fun e => digit lo (p e)) - fun e => digit lo (p' e)) (fun k hk => by
      have := congrFun e ⟨k - 4, by have := k.isLt; omega⟩
      rw [show Fin.natAdd 4 (⟨k - 4, by have := k.isLt; omega⟩ : Fin 252) = k from Fin.ext (by simp only [Fin.natAdd]; omega)] at this
      rw [Pi.sub_apply, this, sub_self]) fun i hi => by rw [ev_sub, hp i hi, hp' i hi, sub_self]
    exact funext fun k => digit_injective lo hw (congrFun (sub_eq_zero.1 z) k)
  rw [Fintype.card_fin] at h
  refine le_trans (le_of_eq (by congr)) (h.trans (one_div_le_one_div_of_le (by positivity) ?_))
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show (1048480 : ℝ) ≤ (w + 1 : ℕ) by exact_mod_cast hw.1) 4)
theorem vanish : (𝔼 y : Vec 3 (Digit w), if 4 ≤ #(zeros (glue (coeff lo y) 0)) then 1 else 0 : ℝ) ≤ 1 / 2 ^ 209 := by
  refine (expect_le_expect fun y _ => ite_le_sum (powersetCard 4 univ) (fun J j => Dies lo J (parts y j)) _ fun h =>
    (exists_subset_card_eq h).elim fun J hJ => ⟨J, mem_powersetCard.2 ⟨subset_univ J, hJ.2⟩, fun j i hi => ?_⟩).trans ?_
  · have := mem_zeros.1 (hJ.1 hi) (Fin.castLE (by norm_num) j)
    rw [elt_glue_left] at this
    exact this
  rw [expect_sum_comm]
  refine (sum_le_card_nsmul _ _ ((1 / 2 ^ 79) ^ 3) fun J hJ => ?_).trans ?_
  · rw [expect_parts parts fun p => if Dies lo J p then (1 : ℝ) else 0]
    exact pow_le_pow_left₀ (expect_nonneg fun _ _ => by split_ifs <;> norm_num) (dies_le lo hw (mem_powersetCard.1 hJ).2) 3
  · have c : (Nat.choose 256 4 : ℝ) ≤ (256 : ℕ) ^ 4 / (4 : ℕ).factorial := Nat.choose_le_pow_div 4 256
    rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by norm_num [Nat.factorial])
/-- The mean of the gap over the kept columns, for given fresh columns and kept polynomials. -/
theorem shifted_le (A : Mat) (y : Vec 5 Fq) (c : Vec 6 Fq) :
    𝔼 B : Mat, gap lo w A (c + B.app y) ≤ (if 4 ≤ #(zeros y) then 1 else 0) +
      (1 / 2 ^ 205 + few (w + 1) A + √(q ^ 18 * 8201 ^ 65 * many (w + 1) A)) := by
  obtain ⟨F, le, sq⟩ := fourier lo hw A
  split_ifs with h
  · refine (expect_le univ_nonempty fun B _ => gap_le_one lo w A _).trans (le_add_of_nonneg_right ?_)
    exact add_nonneg (add_nonneg (by positivity) (pair_nonneg (shape_envY hw) shape_envW A)) (Real.sqrt_nonneg _)
  · have s0 : 0 ≤ 𝔼 b, F b ^ 2 := expect_nonneg fun b _ => sq_nonneg _
    have p : (q : ℝ) ^ (6 * #(zeros y)) ≤ q ^ 18 := pow_le_pow_right₀ (by norm_num [q]) (by omega)
    have m := (reach y c (fun b => F b ^ 2) fun b => sq_nonneg _).trans (mul_le_mul p sq s0 (by positivity))
    rw [← mul_assoc] at m
    refine (expect_le_expect fun B _ => le _).trans ?_
    rw [expect_add_distrib, Fintype.expect_const, zero_add]
    exact add_le_add le_rfl (expect_le_sqrt (fun B : Mat => F (c + B.app y)) m)

theorem mean_gap : 𝔼 A : Mat, 𝔼 y : Vec 3 (Digit w), gap lo w A (A.app (glue (coeff lo y) 0)) ≤ 1 / 2 ^ 197 := by
  have root := expect_sqrt_le (manyMean hw).1 (k := q ^ 18 * 8201 ^ 65) (c := 1 / 2 ^ 207) (by positivity) (by positivity) (manyMean hw).2 (by norm_num [q])
  have each (A : Mat) : (𝔼 B : Mat, 𝔼 y : Vec 3 (Digit w), gap lo w (A + cut B) ((A + cut B).app (glue (coeff lo y) 0))) ≤
      1 / 2 ^ 209 + (1 / 2 ^ 205 + few (w + 1) A + √(q ^ 18 * 8201 ^ 65 * many (w + 1) A)) := by
    simp only [gap_cut, Regularity.add_app, cut_kept]
    rw [expect_comm]
    refine (expect_le_expect fun y _ => shifted_le lo hw A _ _).trans ?_
    rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add (vanish lo hw) le_rfl
  rw [expect_shift cut]
  refine (expect_le_expect fun A _ => each A).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const]
  refine (add_le_add le_rfl (add_le_add (add_le_add le_rfl (fewMean hw)) root)).trans ?_
  norm_num
end Short
theorem meanKept : MeanKept := fun r hr =>
  ((Finset.expect_le_expect fun A _ => Short.given _ _ A).trans (Short.mean_gap _ (by omega))).trans (by norm_num)
end ExactSeeds.Filter.Proof
