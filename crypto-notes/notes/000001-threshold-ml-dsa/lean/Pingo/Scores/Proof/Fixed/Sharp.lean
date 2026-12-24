import Pingo.Scores.Proof.Fixed.Small
import Pingo.Scores.Proof.Fixed.SharpA
import Pingo.Scores.Proof.Fixed.SharpB
import Pingo.Scores.Proof.Fixed.SharpC
import Pingo.Scores.Proof.Fixed.SharpD

/-! # The price of the sampler at the variances of the rows -/
noncomputable section
namespace Pingo.Scores.Fixed
open Finset Classical Real JointTest JointTest.Proof Pingo.Coin
open Pingo.Squares (variance)
open Common Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert Rime.Constants
open scoped ENNReal
set_option exponentiation.threshold 300

theorem close_at {V n : ℕ} (lo : 496 * 1 < V) (hi : V ≤ 496 * 4 ^ 12 * 1) (h : Under (V, n)) :
    SampClose V 1 (16384 : ℕ) (n / 2 ^ 131) (2 ^ (-23 : ℝ)) := by
  obtain ⟨r, hr, hm, h1, h2⟩ := cover V 1 one_pos lo hi
  have e : ((V : ℝ) / (1 : ℕ)) = V := by rw [Nat.cast_one, div_one]
  obtain ⟨par, chi, db, -⟩ := cert_all r hr ((V : ℝ) / (1 : ℕ)) (by rw [e]; exact_mod_cast (mul_one _).symm.trans_le h1)
    (by rw [e]; exact_mod_cast h2.trans_eq (mul_one _))
  obtain ⟨g, hg, hgr⟩ := List.any_eq_true.1 (List.all_eq_true.1 cover_bool r hr)
  rw [Bool.and_eq_true, beq_iff_eq] at hgr
  have ok := groups_ok g hg
  rw [full, Bool.and_eq_true, hgr.1, ← hm] at ok
  rw [← hm] at par chi db
  have c := chiR_le _ _ _ (K.heavy_sound_of K.partB _ ok.1) V (by omega) ((V : ℝ) / (1 : ℕ)) e.ge
  refine Asm.asm_of Fix.sNear ladEx V 1 one_pos par (WAll.weightsOK_all V 1 one_pos (by omega) hi) (Fix.fixErr V 1 one_pos par) _ _
    (core _ _ par) chi db V (mul_one V).ge 16384 (by norm_num) le_rfl _ ?_
  have k := (Nat.cast_le (α := ℝ)).2 h
  simp only [priceAt, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at k ⊢
  generalize (chiU _ V : ℝ) = U at c k
  generalize (linOf _ V : ℝ) = L at k ⊢
  generalize chiR _ _ = x at c ⊢
  calc _ ≤ 16384 / 2 * 1.007 * (1.001 * (U / 2 ^ 264) + 1 / 2 ^ 118) + 16384 / 2 ^ 114 + 1.001 * L / 2 ^ 104 := by linarith
    _ = (16384 * 1007 * (1001 * U + 1000 * 2 ^ 146) + 2000000 * 16384 * 2 ^ 150 + 2002000 * L * 2 ^ 160) / (2000000 * 2 ^ 264) := by
      ring
    _ ≤ n * (2000000 * 2 ^ 133) / (2000000 * 2 ^ 264) := div_le_div_of_nonneg_right k (by norm_num)
    _ = _ := by ring

theorem moment_at {v₁ v₂ : ℕ × ℕ} {e₁ e₂ d : ℝ} (hM : strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 5440) (p₁ : 0 < (v₁.1 : ℝ) / v₁.2)
    (p₂ : 0 < (v₂.1 : ℝ) / v₂.2) (h₁ : SampClose v₁.1 v₁.2 (16384 : ℕ) e₁ d) (h₂ : SampClose v₂.1 v₂.2 (16384 : ℕ) e₂ d) :
    Rime.Constants.moment 16384 (Rime.sampLaw v₁ v₂) (gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2)) ≤
      .ofReal (exp (16383 * (1280 * e₁ + 1536 * e₂ + 2 ^ (-118.1 : ℝ)))) := by
  let f (v : ℕ × ℕ) (y : ℤ) := ENNReal.ofReal (PV (blk v.1 v.2) y) ^ (16384 : ℝ) * gauss √(v.1 / v.2) 0 y ^ (1 - 16384 : ℝ)
  have one : ∀ {v : ℕ × ℕ} {e : ℝ}, 0 < (v.1 : ℝ) / v.2 → SampClose v.1 v.2 (16384 : ℕ) e d →
      ∑' y, f v y ≤ .ofReal (exp (16383 * e)) := fun {v e} p h => by
    have := h.1
    rw [Nat.cast_ofNat, show (16384 - 1 : ℝ) = 16383 by norm_num] at this
    refine le_trans (le_of_eq (tsum_congr fun y => ?_)) this
    simp only [f]
    rw [gauss_DV p, div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]
  have c0 : 0 ≤ 1 / (1 - void) := by unfold void; norm_num
  have e : ∀ x : Pair, Rime.sampLaw v₁ v₂ x ^ (16384 : ℝ) * gauss₂ √(v₁.1 / v₁.2) √(v₂.1 / v₂.2) x ^ (1 - 16384 : ℝ) ≤
      .ofReal ((1 / (1 - void)) ^ (16384 : ℝ)) * ((∏ i, f v₁ (x.1 i)) * ∏ i, f v₂ (x.2 i)) := fun x => by
    have := (sampLaw_le hM x).trans (mul_le_mul_right (samp_some hM x) _)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow this (by norm_num)) _).trans (le_of_eq ?_)
    have nt : ∀ {n} (s : ℝ) (z : Fin n → ℤ), ∏ i, gauss s 0 (z i) ≠ ⊤ := fun s z => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _
    rw [gauss₂_apply, ENNReal.ofReal_mul (prod_nonneg fun _ _ => Hop.PV_nonneg _ _),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _, ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_ne_top (nt _ _) (nt _ _), ENNReal.ofReal_rpow_of_nonneg c0 (by norm_num)]
    simp only [f, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (show (0 : ℝ) ≤ 16384 by norm_num),
      ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _]
    ring
  refine (ENNReal.tsum_le_tsum e).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [Scores.Proof.tsum_pi_prod fun (_ : Fin (5 * 256)) => f v₁, Scores.Proof.tsum_pi_prod fun (_ : Fin (6 * 256)) => f v₂]
  simp only [prod_const, card_univ, Fintype.card_fin]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal void_pow) (mul_le_mul' (pow_le_pow_left' (one p₁ h₁) _)
    (pow_le_pow_left' (one p₂ h₂) _))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  congr 2; push_cast; ring

/-- The variances of the rows with their bounds. -/
def listed : List (ℕ × ℕ) := [(4408333333, 188502864511), (131095094, 154297138478), (2645000000, 98990909501), (76420094, 90472423984),
  (3451562500, 169843924363), (102048219, 118637763802), (1889285714, 201548516026), (52987951, 164995149416),
  (1972321428, 174646805938), (55916522, 127288667421), (1534027777, 148443517482), (41102038, 60483579209),
  (1062019230, 245682608104), (29143170, 45611904960), (812132352, 230685004559), (22234799, 240921406602),
  (3852083333, 101673401417), (152095094, 50351891525), (3333333333, 200802542469), (144928427, 70939290515),
  (4033333333, 180776411997), (148490927, 59520413901), (1650892857, 93645628036), (65130808, 271976180656),
  (1406250000, 262719167779), (54470094, 144340409723)]

theorem listed_under : ∀ p ∈ listed, Under p := by
  simp only [listed, List.forall_mem_cons]
  exact ⟨under_4408333333, under_131095094, under_2645000000, under_76420094, under_3451562500, under_102048219,
    under_1889285714, under_52987951, under_1972321428, under_55916522, under_1534027777, under_41102038,
    under_1062019230, under_29143170, under_812132352, under_22234799, under_3852083333, under_152095094,
    under_3333333333, under_144928427, under_4033333333, under_148490927, under_1650892857, under_65130808,
    under_1406250000, under_54470094, nofun⟩

theorem rows_listed : ∀ r ∈ rows, ∃ p ∈ listed, ∃ p' ∈ listed, p.1 = (variance r false).toNat ∧ p'.1 = (variance r true).toNat ∧
    496 * 1 < p.1 ∧ 496 * 1 < p'.1 ∧ 1280 * p.2 + 1536 * p'.2 + 2 ^ 13 ≤ 680000000000000 := by decide +kernel

theorem figure_le : (680000000000000 : ℝ) / 2 ^ 131 ≤ 2 ^ (-81.72 : ℝ) := by
  exact_mod_cast le_rpow_of 680000000000000 8172 (-81.72) (by norm_num) (by decide +kernel)

theorem sharpBase : ∀ r ∈ rows, renyi 16384 (sampled r) (gaussVec (devs r)) ≤ .ofReal (exp (16383 * 2 ^ (-81.72 : ℝ))) := by
  intro r hr
  obtain ⟨fit, v0, -, -⟩ := rows_fit r hr
  obtain ⟨c1, c2⟩ := variance_cast_small v0
  obtain ⟨⟨V, n⟩, hp, ⟨V', n'⟩, hp', rfl, rfl, lo, lo', sum⟩ := rows_listed r hr
  have e1 : sampled r = (Rime.sampLaw ((variance r false).toNat, 1) ((variance r true).toNat, 1)).map (partsEquiv ℤ).symm := by
    rw [Rime.sampLaw, PMF.map_comp]; rfl
  have e2 : gaussVec (devs r) = (gauss₂ √(variances r).1 √(variances r).2).map (partsEquiv ℤ).symm := by
    ext y
    rw [Scores.Proof.map_equiv_apply, Equiv.symm_symm, gauss₂_apply, gaussVec, indep_apply,
      prod_split (a := 5 * 256) (b := 6 * 256) rfl]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => by rw [devs_low r i.2]; rfl)
      (prod_congr rfl fun i _ => by rw [devs_high r (by simp)]; rfl)
  have m := moment_at fit.1 fit.2.1.pos fit.2.2.pos (close_at lo fit.2.1.2.2 (listed_under _ hp))
    (close_at lo' fit.2.2.2.2 (listed_under _ hp'))
  simp only [Nat.cast_one, div_one, c1, c2] at m
  rw [e1, e2]
  refine (renyi_map (by norm_num) _ _ _).trans ((renyi_eq_sum _ _ _).trans_le (m.trans (ENNReal.ofReal_le_ofReal
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_trans ?_ figure_le) (by norm_num))))))
  have a : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 2⁻¹ ^ 118 := Glaze.Proof.two_rpow_le 118 (by norm_num)
  have s := (Nat.cast_le (α := ℝ)).2 sum
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at s
  calc _ ≤ 1280 * ((n : ℝ) / 2 ^ 131) + 1536 * (n' / 2 ^ 131) + 2⁻¹ ^ 118 := by linarith
    _ = (1280 * n + 1536 * n' + 2 ^ 13) / 2 ^ 131 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right s (by norm_num)

end Pingo.Scores.Fixed
