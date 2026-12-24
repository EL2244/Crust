import Graupel.Keygen.Whole.Witness.SizesRateFits
import Graupel.Keygen.Whole.Proof.Same
import Graupel.Keygen.Whole.Proof.Laws.Shifts
/-! # Key generation: the lengths and the digit sums of honest runs rarely pass their bounds -/
noncomputable section
namespace Graupel.Keygen.Whole.Rate
open Classical Finset Real Common Common.Subgaussian
open Checks (Bits)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep
variable {x : Place → ℤ} {U : Finset Party} {T : ℕ} (h1 : 1 ≤ T) (hT : T ≤ 128) (hU : #U ≤ T) (o : Bool)

theorem small_exp {y : ℝ} (h : 0.6931471808 * (14 : ℕ) ≤ y) : ENNReal.ofReal (1 / 2 ^ 18) + .ofReal (exp (-y)) ≤ .ofReal (1 / 2 ^ 13) :=
  add_le_ofReal (by positivity) (exp_pos _).le (by linarith [Products.exp_le_two 14 h])
include h1 hU in
theorem group_rare (g : Group) (b : Fin 55) (hb : group b = some g) : mean draws (fun f => mean (unif Bits) fun bits =>
    ind ((88 * T * layout.boundSq b / 128 : ℝ) < ∑ r, (∑ j : Fin 61440, (entry bits r j : ℝ) * ∑ i ∈ U, (flat ((f i).e g) j : ℝ) +
      ∑ i ∈ U, (masked (f i) b r : ℝ)) ^ 2)) ≤ .ofReal (1 / 2 ^ 13) := by
  have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
  have lt : b.val < 54 := Groups.group_eq_some.1 hb ▸ Groups.number_lt g
  have pos : 0 < maskSq b := by unfold maskSq; split_ifs <;> norm_num
  have w : 0 < errorWidth g := by linarith [(Widths.errorWidth_mem g).1]
  have short := len_tail (proxy_draws hU (proxy_e g) (sq_nonneg _)) (by positivity) (Fintype.card_fin 61440) (y := 0.03)
    (L := 61440 * (T * errorWidth g ^ 2) * 1.03) (by norm_num) (by push_cast; linarith)
  refine (projected_tail again_m.indep le_rfl (proxy_draws hU (proxy_masked b) pos.le) (by positivity) (fun _ _ => rfl) (fun _ _ => rfl)
    (short.trans (ENNReal.ofReal_le_ofReal (Products.exp_le_two 18 (by norm_num)))) (y := 0.35) (by norm_num) ?_).trans
    (small_exp (by norm_num))
  rw [errorWidth_sq hb, maskSq, show layout.boundSq b = if b.val < 51 then 42193 ^ 2 else if b.val < 54 then 2665511 ^ 2 else 2 ^ 75 from rfl]
  split_ifs <;> push_cast <;> linarith
include h1 hT hU in
theorem tie_rare : mean draws (fun f => mean (unif Bits) fun bits =>
    ind ((88 * T * 2 ^ 75 / 128 : ℝ) < ∑ r, (∑ k : Fin 128, (entry bits r k : ℝ) * tied x U (cover o ∘ f) k +
      ∑ i ∈ U, (masked (f i) 54 r : ℝ)) ^ 2)) ≤ .ofReal (1 / 2 ^ 10) := by
  have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
  have m : maskSq 54 = 36904 * 10 ^ 15 := rfl
  refine (projected_tail again_m.indep (by norm_num) (proxy_draws hU (proxy_masked 54) (by rw [m]; norm_num)) (by rw [m]; positivity)
    (fun _ _ => rfl) (fun _ _ => rfl) (tied_rare x h1 hT hU o) (y := 0.28) (by norm_num) (by rw [m]; linarith)).trans
    (add_le_ofReal (by positivity) (exp_pos _).le ?_)
  linarith [Products.exp_le_two (x := 128 * 0.28 ^ 2 / (1 + 0.28)) 11 (by norm_num)]
include h1 hU in
theorem masks_rare : mean draws (fun f => ind ((121 * 10 ^ 13 * T : ℝ) < ∑ j, (∑ i ∈ U, ((f i).m j : ℝ)) ^ 2)) ≤ .ofReal (1 / 2 ^ 24) := by
  have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
  exact (len_tail (proxy_draws hU proxy_m (by norm_num)) (by positivity) (Fintype.card_fin 28672) (y := 0.05) (by norm_num)
    (by push_cast; linarith)).trans (ENNReal.ofReal_le_ofReal (Products.exp_le_two 24 (by norm_num)))
include h1 hU in
theorem second_rare : mean draws (fun f => mean (unif Bits) fun bits =>
    ind ((88 * T * 2 ^ 63 / 128 : ℝ) < ∑ r, (∑ j : Fin 28672, (entry bits r j : ℝ) * ∑ i ∈ U, ((f i).m j : ℝ) +
      ∑ i ∈ U, ((f i).second r : ℝ)) ^ 2)) ≤ .ofReal (1 / 2 ^ 10) := by
  have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
  have w := Widths.secondWidth_mem
  refine (projected_tail again_second.indep (by norm_num) (proxy_draws hU proxy_second (sq_nonneg _)) (by have := w.1; positivity)
    (fun _ _ => rfl) (fun _ _ => rfl) (masks_rare h1 hU) (y := 0.28) (by norm_num) (by rw [Widths.secondWidth_sq]; linarith)).trans
    (add_le_ofReal (by positivity) (exp_pos _).le ?_)
  linarith [Products.exp_le_two (x := 128 * 0.28 ^ 2 / (1 + 0.28)) 11 (by norm_num)]
/-- The vector u of K3. -/
def offCentre (x : Place → ℤ) (U : Finset Party) (f : Party → Draw) (k : Fin 128) : ℤ :=
  gammaOf x U f k - rounded k * x (.auto k) - if k = 0 then 116906 else 0
theorem three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
include h1 in
theorem offCentre_sq (hx : Bounded x) {f} (h : ∑ k, (tied x U f k : ℝ) ^ 2 ≤ 5 * 10 ^ 18 * T) :
    ∑ k, (offCentre x U f k : ℝ) ^ 2 ≤ 6 * 10 ^ 12 * T := by
  have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
  have one (k) : 2 ^ 48 * (offCentre x U f k : ℝ) ^ 2 ≤ 3 * ((tied x U f k : ℝ) ^ 2 + 2 ^ 46 * (x (.auto k) : ℝ) ^ 2 + 2 ^ 48 * 116906 ^ 2) := by
    have := three (tied x U f k) ((weight k - 2 ^ 24 * rounded k) * x (.auto k)) (-(2 ^ 24 * if k = 0 then 116906 else 0))
    have a := sq_nonneg (x (.auto k) : ℝ)
    simp only [offCentre, tied, weight, rounded] at this ⊢
    split_ifs at this ⊢ <;> push_cast at this ⊢ <;> nlinarith
  have all := sum_le_sum (s := univ) fun k _ => one k
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  push_cast at all
  linarith [Shift.auto_sq hx]
include h1 hT hU in
theorem third_rare (hx : Bounded x) : mean draws (fun f => mean (unif Bits) fun bits =>
    ind ((88 * T * 2 ^ 69 / 128 : ℝ) < ∑ r, (∑ k : Fin 128, (entry bits r k : ℝ) * offCentre x U (cover o ∘ f) k +
      ∑ i ∈ U, ((f i).third r : ℝ)) ^ 2)) ≤ .ofReal (1 / 2 ^ 10) := by
  have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
  have w := Widths.thirdWidth_mem
  refine (projected_tail again_third.indep (by norm_num) (proxy_draws hU proxy_third (sq_nonneg _)) (by have := w.1; positivity)
    (fun _ _ => rfl) (fun _ _ => rfl) (B := 6 * 10 ^ 12 * T) ((mean_ind_mono _ fun f _ c => not_le.1 fun n =>
      c.not_ge (offCentre_sq h1 hx n)).trans (tied_rare x h1 hT hU o)) (y := 0.28) (by norm_num)
    (by rw [Widths.thirdWidth_sq]; linarith)).trans (add_le_ofReal (by positivity) (exp_pos _).le ?_)
  linarith [Products.exp_le_two (x := 128 * 0.28 ^ 2 / (1 + 0.28)) 11 (by norm_num)]
theorem digit_sq (P : Public) (d c) : (P.digits d c : ℝ) ^ 2 ≤ 1 := by
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by exact_mod_cast Checks.digit_abs ..)
theorem under_sq {ι : Type} [Fintype ι] {D z : ι → ℝ} {n : ℕ} (hn : Fintype.card ι = n) (h : ∀ i, D i ^ 2 ≤ 1) :
    (∑ i, D i * z i) ^ 2 ≤ n * ∑ i, z i ^ 2 :=
  (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right
    ((sum_le_card_nsmul _ _ 1 fun i _ => h i).trans_eq (by simp [hn])) (sum_nonneg fun _ _ => sq_nonneg _))
include h1 hU in
theorem digit_rare (P : Public) (d : Digit) : mean draws (fun f => ind (40 * (T * (4723 * 10 ^ 18) : ℝ) <
    (∑ i ∈ U, (∑ j, (P.digits d (.bare (.mask j)) : ℝ) * (f i).m j + (f i).n d)) ^ 2)) ≤ .ofReal (1 / 2 ^ 27) := by
  have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
  have few : ∑ j : Fin 28672, (P.digits d (.bare (.mask j)) : ℝ) ^ 2 ≤ 28672 :=
    (sum_le_card_nsmul _ _ 1 fun j _ => digit_sq P d _).trans_eq (by simp)
  have one := again_n.proxy1 (g := fun f => ∑ j, (P.digits d (.bare (.mask j)) : ℝ) * f.m j + f.n d)
    (proxy_form proxy_m fun j => P.digits d (.bare (.mask j))) (proxy_at proxy_n d) fun _ _ => by dsimp only
  refine (sq_tail (proxy1_draws hU (proxy1_mono one (w := 4723 * 10 ^ 18) (by rw [Widths.wide_sq]; linarith)) (by norm_num))
    (by positivity) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [Products.exp_le_two (x := 40 / 2) 28 (by norm_num)]
include hT in
theorem sumOn_sq (hx : Bounded x) (P : Public) (d) {f} (h : ∑ k, (tied x U f k : ℝ) ^ 2 ≤ 5 * 10 ^ 18 * T) :
    (sumOn P x (gammaOf x U f) d : ℝ) ^ 2 ≤ 3 * 10 ^ 20 := by
  have t : (T : ℝ) ≤ 128 := by exact_mod_cast hT
  have a := (under_sq (z := fun p => (x p : ℝ)) Widths.card_place fun p => digit_sq P d (.secret p))
  have b := (under_sq (z := fun k => (gammaOf x U f k : ℝ)) (Fintype.card_fin 128) fun k => digit_sq P d (.bare (.gamma k)))
  have one (k) : 2 ^ 48 * (gammaOf x U f k : ℝ) ^ 2 ≤ 2 * ((tied x U f k : ℝ) ^ 2 + 3478207438 ^ 2 * (x (.auto k) : ℝ) ^ 2) := by
    have := sq_nonneg ((tied x U f k : ℝ) - weight k * x (.auto k))
    have a := sq_nonneg (x (.auto k) : ℝ)
    simp only [tied, weight] at this ⊢
    split_ifs at this ⊢ <;> push_cast at this ⊢ <;> nlinarith
  have all := sum_le_sum (s := univ) fun k _ => one k
  simp only [← mul_sum, sum_add_distrib] at all
  have c := Shift.auto_sq hx
  have e := Shift.opened_sq hx
  rw [sumOn]
  push_cast at a b ⊢
  generalize ∑ p, (P.digits d (.secret p) : ℝ) * x p = s, ∑ k, (P.digits d (.bare (.gamma k)) : ℝ) * gammaOf x U f k = s' at a b ⊢
  nlinarith [sq_nonneg (s - s')]
end Graupel.Keygen.Whole.Rate
