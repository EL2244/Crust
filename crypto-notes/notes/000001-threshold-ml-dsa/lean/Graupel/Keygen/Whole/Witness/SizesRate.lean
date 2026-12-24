import Graupel.Keygen.Whole.Witness.SizesRateSums
import Graupel.Keygen.Whole.Witness.BitsRate
import Graupel.Keygen.Whole.Witness.Runs
import Graupel.Keygen.Whole.Proof.Laws.All
/-! # Key generation: honest runs pass the tests on sizes with chance 1/11 or more -/
noncomputable section
namespace Graupel.Keygen.Whole.Rate
open Classical Finset Real Common
open Checks (Bits lenSq)
open Relay (uploaders)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep
variable {T N : ℕ} {C : Finset Party} {κ : Made} {f : Party → Draw} {P : Public}

theorem len_of {y : Fin 512 → ℤ} {z : Fin 512 → ℝ} {B : ℤ} (e : ∀ r, (y r : ℝ) = z r) (h : ∑ r, z r ^ 2 ≤ (B : ℝ) / 128) :
    128 * lenSq y ≤ B := by
  have : (128 * lenSq y : ℤ) ≤ (B : ℝ) := by simp only [lenSq, Int.cast_mul, Int.cast_sum, Int.cast_pow, e]; push_cast; linarith
  exact_mod_cast this
theorem lowered_near (n x t) (d : Digit) : |lowered n x d - n d - t| ≤ 1 + |t| := by
  refine (abs_sub ..).trans (add_le_add_left ?_ _)
  unfold lowered
  rw [sub_sub_cancel_left, abs_neg]
  split
  exacts [by simp, Checks.digit_abs ..]
theorem joined_sq {t u w l : ℝ} (t1 : 1 ≤ t) (s : u ^ 2 ≤ 3 * 10 ^ 20) (k : w ^ 2 ≤ 40 * (t * (4723 * 10 ^ 18))) (h : l ^ 2 ≤ 128 ^ 2) :
    (u + w + l) ^ 2 ≤ 216048266591286268526592 * t := by
  nlinarith [sq_nonneg (w - 10 * (u + l)), sq_nonneg (u - l)]
/-- The tests pass off eight events. -/
theorem sizes_of (h1 : 1 ≤ T) (hT : T ≤ 128) (hx : Bounded κ.value) : let U := uploaders T N C; let x := κ.value
    (∀ p, 2 * |opened x U f p| < Checks.P') → (∀ i ∈ U, Fits ((f i).projected P.bits)) →
    (∀ g b, group (b : Fin 55) = some g → ∑ r, (∑ j : Fin 61440, (entry P.bits r j : ℝ) * ∑ i ∈ U, (flat ((f i).e g) j : ℝ) +
      ∑ i ∈ U, (masked (f i) b r : ℝ)) ^ 2 ≤ (88 * T * layout.boundSq b / 128 : ℝ)) →
    ∑ r, (∑ k : Fin 128, (entry P.bits r k : ℝ) * tied x U f k + ∑ i ∈ U, (masked (f i) 54 r : ℝ)) ^ 2 ≤ (88 * T * 2 ^ 75 / 128 : ℝ) →
    ∑ r, (∑ j : Fin 28672, (entry P.bits r j : ℝ) * ∑ i ∈ U, ((f i).m j : ℝ) + ∑ i ∈ U, ((f i).second r : ℝ)) ^ 2 ≤
      (88 * T * 2 ^ 63 / 128 : ℝ) →
    ∑ r, (∑ k : Fin 128, (entry P.bits r k : ℝ) * offCentre x U f k + ∑ i ∈ U, ((f i).third r : ℝ)) ^ 2 ≤ (88 * T * 2 ^ 69 / 128 : ℝ) →
    ∑ k, (tied x U f k : ℝ) ^ 2 ≤ 5 * 10 ^ 18 * T →
    (∀ d, (∑ i ∈ U, (∑ j, (P.digits d (.bare (.mask j)) : ℝ) * (f i).m j + (f i).n d)) ^ 2 ≤ 40 * (T * (4723 * 10 ^ 18) : ℝ)) →
    Control.Sizes T N C κ f P := by
  intro U x a b c d e g near k
  refine ⟨a, b, fun y => ?_, len_of (fun r => ?_) (e.trans_eq (by push_cast; ring)), len_of (fun r => ?_) (g.trans_eq (by push_cast; ring)), fun y => ?_⟩
  · cases h : group (y : Fin 55) with
    | some z =>
      refine len_of (fun r => ?_) ((c z y h).trans_eq (by push_cast; ring))
      beta_reduce
      rw [if_neg fun n => Option.some_ne_none _ (h.symm.trans (Groups.group_fin_eq_none.2 n)), add_zero, Finset.sum_apply]
      simp only [projected_group _ _ h, sum_add_distrib, mul_sum, Int.cast_add, Int.cast_sum, Int.cast_mul]
      exact congrArg (· + _) sum_comm
    | none =>
      obtain rfl := Groups.group_fin_eq_none.1 h
      refine len_of (fun r => ?_) (d.trans_eq (by rw [show layout.boundSq (54 : Fin 55) = 2 ^ 75 from rfl]; push_cast; ring))
      beta_reduce
      rw [if_pos rfl, Pi.add_apply, Finset.sum_apply, image_tie]
      simp only [projected_tie, tied_eq, sum_add_distrib, mul_add, mul_sum, Int.cast_add, Int.cast_sum, Int.cast_mul, Pi.zero_apply, add_zero]
      rw [sum_comm, add_right_comm]; rfl
  · simp only [Cells.sum_cell, Cells.sum_bare, Form.factor, zero_mul, mul_zero, sum_const_zero, ite_mul, one_mul, sum_ite_eq, mem_univ,
      if_true, zero_add, add_zero, Draw.own, Int.cast_add, Int.cast_sum, Int.cast_mul]
    rfl
  · beta_reduce
    rw [Cells.sum_cell, Cells.sum_auto _ fun p h => by cases p <;> first | exact (h _ rfl).elim | exact zero_mul _]
    have z : ∑ j : Fin 128, (entry P.bits r j : ℝ) * (if j = 0 then 116906 else 0) = 116906 * entry P.bits r 0 := by
      simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]; exact mul_comm ..
    simp only [Cells.sum_bare, Form.factor, zero_mul, mul_zero, sum_const_zero, ite_mul, one_mul, sum_ite_eq, mem_univ,
      if_true, zero_add, add_zero, Draw.own, offCentre, gammaOf]
    push_cast
    simp only [mul_sub, sum_sub_distrib, z, neg_mul, sum_neg_distrib, mul_assoc, mul_left_comm (entry P.bits r _ : ℝ)]
    unfold opened
    dsimp only [U, x, uploaders]
    ring
  · let ρ : Relay.Path := ⟨⟨κ, 0, 0, 0, 0⟩, f, 0, 0, P, 0, 0, fun _ J => J, fun _ l => l⟩
    have form := Relay.Path.digit_form (T := T) (N := N) (C := C) (ρ := ρ) y
    have split : (ρ.seen T N C).sums y = sumOn P x (gammaOf x U f) y + ∑ i ∈ U, (∑ j, P.digits y (.bare (.mask j)) * (f i).m j + (f i).n y) +
        ∑ i ∈ U, (lowered (f i).n (fun t => (join (f i).n t : ℤ)) y - (f i).n y - 0) := by
      have γ : (ρ.joint T N C).gamma + nearGamma (autoOf (x - (ρ.joint T N C).mask)) = gammaOf x U f := by
        funext j
        rw [Pi.add_apply, Relay.Path.joint_gamma, Finset.sum_apply, gammaOf]
        exact congrArg (fun o => _ + nearGamma (autoOf o) j) (Relay.Path.near_eq (ρ := ρ)).symm
      show sumOn P x ((ρ.joint T N C).gamma + nearGamma (autoOf (x - (ρ.joint T N C).mask))) y + _ + _ = _
      rw [γ, add_assoc, add_assoc, ← sum_add_distrib]
      simp only [Relay.Path.joint, Relay.Path.own, Finset.sum_apply, mul_sum, sub_zero, add_add_sub_cancel, sum_add_distrib]
      rw [sum_comm]; rfl
    have last : |∑ i ∈ U, (lowered (f i).n (fun t => (join (f i).n t : ℤ)) y - (f i).n y - 0)| ≤ 128 :=
      ((abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun i _ => lowered_near ..)).trans
        (by simpa using (card_le_univ U).trans_eq (Fintype.card_fin _))
    have t1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
    have s := sumOn_sq hT hx P y near
    have k := k y
    have last : ((∑ i ∈ U, (lowered (f i).n (fun t => (join (f i).n t : ℤ)) y - (f i).n y - 0) : ℤ) : ℝ) ^ 2 ≤ 128 ^ 2 := by
      exact_mod_cast sq_le_sq' (abs_le.1 last).1 (abs_le.1 last).2
    have : (((ρ.seen T N C).sums y ^ 2 : ℤ) : ℝ) ≤ (183 * 2 ^ 70 * T : ℤ) := by
      rw [split]
      generalize ∑ i ∈ U, (lowered (f i).n (fun t => (join (f i).n t : ℤ)) y - (f i).n y - 0) = l at last
      push_cast
      exact joined_sq t1 s k last
    exact (congrArg (· ^ 2) form).trans_le (Int.cast_le.1 this)

theorem card_uploaders : #(uploaders T N C) ≤ T :=
  (card_le_card_of_injOn (t := range T) Fin.val (fun _ m => mem_coe.2 (mem_range.2 (Relay.mem_uploaders.1 m).2))
    Fin.val_injective.injOn).trans_eq (card_range T)
theorem fails (h1 : 1 ≤ T) (hT : T ≤ 128) (hx : Bounded κ.value) (o : Bool) :
    mean draws (fun f => mean Public.law fun P => ind (¬ Control.Sizes T N C κ (cover o ∘ f) P)) ≤ .ofReal (1 / 50) := by
  have hU := card_uploaders (T := T) (N := N) (C := C)
  set U := uploaders T N C
  have bits (E : (Party → Draw) → Bits → Prop) : (mean draws fun f => mean Public.law fun P => ind (E f P.bits)) =
      mean draws fun f => mean (unif Bits) fun u => ind (E f u) := by simp only [Public.law, mean_bind', mean_pure', mean_const]
  have a := opened_rare hT hU hx o
  have b : (mean draws fun f => mean Public.law fun P => ind (¬ ∀ i ∈ U, Fits ((cover o (f i)).projected P.bits))) ≤ _ :=
    (mean_comm ..).trans_le (mean_le _ fun P _ => fits_rare o U P.bits)
  have c := union_le₂ (n := 54) Groups.card_group.le fun g : Group =>
    group_rare h1 hU g ⟨g.number, by have := Groups.number_lt g; omega⟩ (Groups.group_number g)
  have k : (mean draws fun f => mean Public.law fun P => ind (∃ d, 40 * (T * (4723 * 10 ^ 18) : ℝ) <
      (∑ i ∈ U, (∑ j, (P.digits d (.bare (.mask j)) : ℝ) * (f i).m j + (f i).n d)) ^ 2)) ≤ _ :=
    (mean_comm ..).trans_le (mean_le _ fun P _ => union_le Widths.card_digit.le (digit_rare h1 hU P))
  have all := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add a b) ((bits _).trans_le c))
    ((bits _).trans_le (tie_rare (x := κ.value) h1 hT hU o))) ((bits _).trans_le (second_rare h1 hU)))
    ((bits _).trans_le (third_rare h1 hT hU o hx))) (tied_rare κ.value h1 hT hU o)) k
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at all
  refine le_trans ?_ (all.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  simp only [← mean_add]
  refine mean_mono _ fun f _ => ?_
  rw [← mean_const Public.law (ind (¬ ∀ p, _)), ← mean_const Public.law (ind ((5 * 10 ^ 18 * T : ℝ) < _))]
  simp only [← mean_add]
  refine mean_mono _ fun P _ => le_trans (ind_mono fun no => ?_) ((ind_or_le _ _).trans (add_le_add_left ((ind_or_le _ _).trans
    (add_le_add_left ((ind_or_le _ _).trans (add_le_add_left ((ind_or_le _ _).trans (add_le_add_left ((ind_or_le _ _).trans
      (add_le_add_left ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _)) _)) _)) _)) _)) _))
  by_contra good
  simp only [not_or, not_not, not_exists, not_lt] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, g⟩, near⟩, k⟩ := good
  refine no (sizes_of h1 hT hx a b (fun z y h => ?_) d e g near k)
  obtain rfl : y = ⟨z.number, by have := Groups.number_lt z; omega⟩ := Fin.ext (Groups.group_eq_some.1 h).symm
  exact c z
theorem rated_ge (h1 : 1 ≤ T) (hT : T ≤ 128) (o : Bool) :
    1 / 11 ≤ Relay.rated fun κ f P => κ.bit = 1 ∧ Control.Sizes T N C κ (cover o ∘ f) P := by
  let S (κ : Made) := mean (indep fun _ : Party => Draw.law) fun f => mean Public.law fun P =>
    ind (κ.bit = 1 ∧ Control.Sizes T N C κ (cover o ∘ f) P)
  have ratio := Samplers.ratio_indep (ι := Party) 128 (by simp) (by positivity) fun _ => chains.1
  have two : Hop.Moment.ex ((128 : ℕ) * 2 ^ (-78 : ℝ)) ≤ .ofReal 2 := ENNReal.ofReal_le_ofReal
    ((exp_le_exp.2 (le_trans (by norm_num) log_two_gt_d9.le)).trans_eq (exp_log two_pos))
  have one (κ : Made) : .ofReal (24 / 25) * ind (κ.bit = 1) ≤ S κ + ind (κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s)) := by
    by_cases b : κ.bit = 1
    swap; · rw [ind_neg b, mul_zero]; exact zero_le
    rw [ind_pos b, mul_one]
    by_cases good : Bounded κ.value ∧ KeyTest κ.s
    swap; · rw [ind_pos ⟨b, good⟩]; exact le_add_left (ENNReal.ofReal_le_one.2 (by norm_num))
    refine le_add_right ((ENNReal.add_le_add_iff_right (a := .ofReal (1 / 25)) ENNReal.ofReal_ne_top).1 ?_)
    have rare := (ratio.mean_le _).trans (mul_le_mul' two (fails (N := N) (C := C) h1 hT good.1 o))
    rw [← ENNReal.ofReal_mul zero_le_two, show (2 * (1 / 50) : ℝ) = 1 / 25 by norm_num] at rare
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (24 / 25 + 1 / 25 : ℝ) = 1 by norm_num, ENNReal.ofReal_one]
    refine le_trans (le_of_eq ?_) (add_le_add_right rare _)
    simp only [S, b, true_and, ← mean_add, ind_add_ind_not, mean_const]
  have all := (mul_le_mul_right Control.bits_tenth _).trans ((mean_mul ..).ge.trans ((mean_mono _ fun κ _ => one κ).trans
    ((mean_add ..).trans_le (add_le_add_right all_tails _))))
  have e : Relay.rated (fun κ f P => κ.bit = 1 ∧ Control.Sizes T N C κ (cover o ∘ f) P) = (mean Made.law S).toReal := by
    rw [Relay.rated, ← mean_ind_true]; simp only [S, Public.law, mean_bind', mean_pure']
  have top : mean Made.law S ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..
  have real := toReal_le_add_ofReal top (by positivity) all
  have small : (2 : ℝ) ^ (-139.9 : ℝ) ≤ 2 ^ (-8 : ℝ) := by gcongr <;> norm_num
  rw [e]
  norm_num [ENNReal.toReal_ofReal] at real small ⊢
  linarith
theorem often : Control.Often := fun T N C h1 h2 h3 =>
  ⟨rated_ge (by omega) (h1.trans h2) true, rated_ge (by omega) (h1.trans h2) false⟩
end Graupel.Keygen.Whole.Rate
