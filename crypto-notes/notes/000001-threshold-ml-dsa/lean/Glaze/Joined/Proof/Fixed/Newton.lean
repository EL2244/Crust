import Glaze.Centred.Game.Proof.Fixed.Newton
import Glaze.Joined.Proof.Fixed.Centre
/-! # The Newton steps of the code on the scale `S'` -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Finset Real Matrix Common.Negacyclic Pingo.Scores.Fixed Fixed.Centre
open Glaze.Proof hiding scaled
open Fixed.Newton hiding kappa_near load_near
open Common (Pair)
open JointTest (polyMul conjugate)
open Pingo.Squares (value_conj value_gram)
variable {L : Line} {x : Pair} {κ : Fin 128 → ℤ}

theorem kappa_near (h : L ∈ lines) (short : Short κ) (j : Fin 256) :
    ‖at96 (fun t => Spec.nearest (selfAdjoint κ t * 2 ^ 40 * L.follow.inverse) 70) j - value (L.checked x κ).kappa j‖ ≤ 2⁻¹ ^ 88 := by
  refine (at96_near (b := 1) (fun t => ?_) j).trans (by norm_num)
  have b (t) : |κ t| ≤ 29524 := (short t).trans (by split_ifs <;> norm_num)
  have c : |(selfAdjoint κ t : ℝ)| ≤ 29524 := by
    rw [selfAdjoint]; split_ifs
    · exact_mod_cast b _
    · norm_num
    · rw [Int.cast_neg, abs_neg]; exact_mod_cast b _
  have m := abs_le.1 (Fixed.Score.mul_le' c (consts h).inverse)
  have n := abs_le.1 (nearest_near (selfAdjoint κ t * 2 ^ 40 * L.follow.inverse) 69)
  rw [show (L.checked x κ).kappa t = selfAdjoint κ t * (1 / (L.scale * √(1 + L.t))) from div_eq_mul_one_div ..]
  rw [show 69 + 1 = 70 from rfl, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at n
  exact abs_le.2 ⟨by linarith [m.1, n.1], by linarith [m.2, n.2]⟩
/-- Cuts toward zero keep `Γ` self-adjoint, so that its error at a root is real. -/
theorem load_near (h : L ∈ lines) (j : Fin 256) : ‖at96 (Spec.weighed L.toRow x (Spec.flat x) (L.D ^ 2)) j - (L.checked x κ).load j‖ ≤ 2⁻¹ ^ 87 := by
  obtain ⟨-, -, -, D0, -⟩ := lines_var L h
  have cut := weighed_cut (x := x) (κ := κ) h (Spec.flat x) (d := L.D ^ 2) (by positivity)
  have odd (m : Fin 256) (hm : m ≠ 0) : Spec.weighed L.toRow x (Spec.flat x) (L.D ^ 2) (-m) = -Spec.weighed L.toRow x (Spec.flat x) (L.D ^ 2) m := by
    have (a : Fin 256 → ℤ) : polyMul (conjugate a) a (-m) = -polyMul (conjugate a) a m := by
      have := congrFun (conj_mul_conj a) m
      rw [conj, if_neg hm, Common.Negacyclic.mul_comm' a] at this
      exact neg_eq_iff_eq_neg.1 this
    simp only [Spec.weighed, this, sum_neg_distrib, neg_mul, Int.neg_tdiv]
  generalize Spec.weighed L.toRow x (Spec.flat x) (L.D ^ 2) = w at *
  have real : (at96 w j).im = 0 := Complex.conj_eq_iff_im.1 ((value_conj _ j).symm.trans (congrArg (value · j) (funext fun m => by
    rw [conj]; split_ifs with c
    · rw [c]
    · rw [odd m c]; push_cast; ring)))
  set K := L.checked x κ
  have e : value (∑ p, (K.dev p ^ 2)⁻¹ • mul (K.poly p) (conj (K.poly p))) j = K.load j := by
    simp only [value_sum, value_smul, value_gram, Checked.load, div_eq_inv_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← Complex.abs_re_eq_norm.2 (by rw [Complex.sub_im, real, Complex.ofReal_im, sub_zero]), ← e, at96, ← value_sub, value, Complex.re_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun t : Fin 256 => 3 / 2 ^ 96 * |(Glaze.root j ^ (t : ℕ)).re|) fun t _ => ?_).trans ?_)
  · rw [Complex.re_ofReal_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have a := abs_le.1 (cut t)
    have b : (∑ p, (K.dev p ^ 2)⁻¹ • mul (K.poly p) (conj (K.poly p))) t = ∑ p, polyMul (conjugate (Spec.poly (Spec.flat x) p))
        (Spec.poly (Spec.flat x) p) t / (K.dev p ^ 2 * (L.D ^ 2 : ℤ)) := by
      rw [Finset.sum_apply]
      refine sum_congr rfl fun p _ => ?_
      rw [Pi.smul_apply, Common.Negacyclic.mul_comm' (K.poly p), conj_poly', show K.poly p = _ from poly_eq (ρ := L.toRow) (κ := κ) p, smul_eq_mul,
        show mul (Fixed.Centre.scaled _ _) (Fixed.Centre.scaled _ _) t = _ from times_scaled .., show polyMul _ _ t = mul _ _ t from rfl]
      push_cast; ring
    rw [Pi.sub_apply, b, abs_le]
    constructor <;> linarith [a.1, a.2]
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (cos_sum j) (by positivity)).trans (by norm_num)

theorem newtonSteps (hL : L ∈ lines) {reciprocal root} (h : Starts reciprocal root) (pass : L.Passes x κ) : ∀ j, let K := L.checked x κ; let k := (value K.kappa j).re
    ‖k * value (fun t => L.D * (L.shape reciprocal root x κ).1 t / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 77 ∧
    ‖(k ^ 2 * (1 + √(1 - K.load j / k ^ 2)) : ℝ) * value (fun t => L.D * (L.shape reciprocal root x κ).2 t / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 65 := by
  obtain ⟨-, -, -, D0, D1, -⟩ := lines_var L hL
  have range := Rip.inRange (x := x) (κ := κ) hL
  obtain ⟨_, _, -, -, exact⟩ := roots range pass.2 (len_le hL)
  have hk := kappa_near (x := x) hL pass.1
  have hl := load_near (x := x) (κ := κ) hL
  have ω : 0.128 ^ 2 ≤ (L.checked x κ).reserve := le_trans (by norm_num) (Rip.lineFacts hL).omega.1
  have room := pass.2.2.2.1
  simp only [Line.shape]
  generalize L.checked x κ = K at *
  set k := fun j => (value K.kappa j).re
  have key (j) : 2⁻¹ ^ 10 ≤ k j ∧ k j ≤ 0.27 ∧ K.load j ≤ k j ^ 2 ∧ value K.kappa j = k j := by
    obtain ⟨k', e, a, b, c, -⟩ := exact j
    obtain rfl : k j = k' := (congrArg Complex.re e).trans (Complex.ofReal_re k')
    exact ⟨a, b, c, e⟩
  have kp (j) : 0 < k j := lt_of_lt_of_le (by positivity) (key j).1
  have k1 (j) : k j ≤ 1 := (key j).2.1.trans (by norm_num)
  have h1 (j) := (inverted_near h (d := 2⁻¹ ^ 78) (by norm_num) (fun j => ⟨(key j).1, by linarith [(key j).2.1],
    ((key j).2.2.2 ▸ hk j).trans (by linarith [(key j).1])⟩) j).trans (show _ ≤ 13.2 * 2⁻¹ ^ 81 by norm_num)
  have h2 (j) := (product (mul_pos (kp j) (kp j)).le (mul_le_one₀ (k1 j) (kp j).le (k1 j)) (h1 j) (h1 j)
    (at96_wide _ _ j)).trans (show _ ≤ 28 * 2⁻¹ ^ 81 by norm_num)
  have s0 (j) : 0.128 ^ 2 ≤ 1 - K.load j / k j ^ 2 := by
    have := (div_le_iff₀' (pow_pos (kp j) 2)).2 ((div_le_iff₀ (sub_pos.2 range.2.2.1)).1 (room j))
    linarith
  have s1 (j) : √(1 - K.load j / k j ^ 2) ≤ 1 := sqrt_le_one.2 (sub_le_self _ (div_nonneg (load_nonneg _ j) (sq_nonneg _)))
  have h3 := rooted_near h (S := fun j => √(1 - K.load j / k j ^ 2)) fun j => ⟨le_sqrt_of_sq_le (s0 j), s1 j, by
    rw [sq_sqrt (le_trans (by norm_num) (s0 j))]
    exact (at96_less 1 _ j).symm ▸ Int.cast_one (R := ℂ) ▸
      rest_near (key j).1 (load_nonneg _ j) (key j).2.2.1 (hl j) (h2 j) (at96_wide _ _ j)⟩
  have h4 := inverted_near h (d := 64300 * 2⁻¹ ^ 81) (by norm_num) fun j => ⟨by linarith [sqrt_nonneg (1 - K.load j / k j ^ 2)],
    by linarith [s1 j], (h3 j).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sqrt_nonneg _)))⟩
  intro j
  have m2 : k j ^ 2 * (1 + √(1 - K.load j / k j ^ 2)) ≤ 2 :=
    (mul_le_mul (pow_le_one₀ (kp j).le (k1 j)) (add_le_add le_rfl (s1 j)) (by positivity) zero_le_one).trans (by norm_num)
  exact ⟨(scaled_near D0 D1 (kp j).le (h1 j)).trans (by linarith only [(key j).2.1]), (scaled_near D0 D1 (by positivity)
    (product (by positivity) m2 (sq (k j) ▸ h2 j) (h4 j) (at96_wide _ _ j))).trans (by linarith only [m2])⟩

end Glaze.Game.Joined.Fix
