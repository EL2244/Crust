import Ml87.Glaze.Game.Proof.Signing.LongKey
import Ml87.Glaze.Game.Proof.Signing.Accepts
import Ml87.Glaze.Steps.Proof.Spectrum
import Common.Tools.ChallengeMomentBase
import Common.Tools.SpectrumCells
-- A copy of `Glaze.Game.Proof.Signing.Long` at the constants of ML-DSA-87.
/-! # Few coefficients of the response reach the bound -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Gauss JointTest Classical Real Prem
open Finset hiding image pi
open scoped ENNReal Matrix
namespace Lengths

/-! ## Tails -/
variable {s l : ℝ} {n : ℕ}
/-- One tail. The weights lie below an exponential of slope `l`, whose sum is geometric. -/
theorem tail_one (hs : 3 ≤ s) (hl : 0 < l) (u : ℝ) (t : ℤ) : mean (gauss s u) (fun x => ind (t ≤ x)) ≤
    .ofReal ((1 + l⁻¹) / (2.5066 * s) * exp (l ^ 2 * s ^ 2 / 2 - l * (t - u))) := by
  have s0 : 0 < s := by linarith
  have th : 2.5066 * s ≤ theta s u := by
    have d : delta 3 ≤ 2⁻¹ ^ 20 := delta_three_le.trans (by
      rw [inv_pow, ← rpow_natCast, ← rpow_neg (by norm_num)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have h : 2.50662 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d6])
    calc _ ≤ s * 2.50662 * (1 - 2⁻¹ ^ 20) := by linarith
      _ ≤ s * √(2 * π) * (1 - delta 3) := by gcongr
      _ ≤ _ := (theta_mem (by norm_num) hs u).1
  have r : exp (-l) < 1 := exp_lt_one_iff.2 (by linarith)
  have g : (1 - exp (-l))⁻¹ ≤ 1 + l⁻¹ := by
    have : exp (-l) ≤ (1 + l)⁻¹ := by rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp l])
    calc _ ≤ (1 - (1 + l)⁻¹)⁻¹ := inv_anti₀ (sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))) (by linarith)
      _ = _ := by rw [show 1 - (1 + l)⁻¹ = l / (1 + l) by field_simp; ring, inv_div, add_div, div_self hl.ne', one_div, add_comm]
  set E := exp (l ^ 2 * s ^ 2 / 2 - l * (t - u)) with hE
  have E0 : 0 < E := exp_pos _
  rw [mean, ← Function.Injective.tsum_eq (g := fun k : ℕ => t + k) (fun _ _ h => by simpa using h) fun x hx =>
    ⟨(x - t).toNat, by have : t ≤ x := by_contra fun k => hx (by simp [ind_neg k]); simp only; omega⟩]
  calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (E / (2.5066 * s) * exp (-l) ^ k) := ENNReal.tsum_le_tsum fun k => by
        refine (mul_le_of_le_one_right' (ind_le_one _)).trans ?_
        rw [gauss_apply s0.ne', div_mul_eq_mul_div, hE, ← exp_nat_mul, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (div_le_div₀ (exp_pos _).le (exp_le_exp.2 ?_) (by positivity) th)
        rw [div_le_iff₀ (by positivity)]
        push_cast
        nlinarith [sq_nonneg (t + k - u - l * s ^ 2)]
    _ = .ofReal (E / (2.5066 * s) * (1 - exp (-l))⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_geometric_of_lt_one (exp_pos _).le r).mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le r]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by ring))
theorem interp {b C : ℝ} (hC : 0 < C) (h : |b| ≤ C) (hl : 0 < l) : exp (l * b) + exp (-(l * b)) ≤ 2 + b ^ 2 / C ^ 2 * exp (l * C) := by
  have k := Challenge.cosh_le_interp (l * b) (l * C) (b ^ 2 / C ^ 2) (by positivity)
    ((div_le_one (by positivity)).2 (sq_le_sq.2 (h.trans (le_abs_self C)))) (by field_simp)
  have e : exp (-(l * C)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rw [cosh_eq, cosh_eq] at k
  nlinarith [div_nonneg (sq_nonneg b) (sq_nonneg C)]
theorem tail_two (hs : 3 ≤ s) (hl : 0 < l) (u : ℝ) (a b t : ℤ) {C : ℝ} (hC : 0 < C) (h : |a + u + b| ≤ C) :
    mean (gauss s u) (fun x => ind (t ≤ |a + x + b|)) ≤
      .ofReal ((1 + l⁻¹) / (2.5066 * s) * exp (l ^ 2 * s ^ 2 / 2 - l * t) * (2 + (a + u + b) ^ 2 / C ^ 2 * exp (l * C))) := by
  have s0 : 0 < s := by linarith
  have h2 := tail_one hs hl (-u) (t + a + b)
  rw [← gauss_map_neg s0.ne', mean_map] at h2
  refine (mean_ind_mono _ fun x _ hx => ?_).trans ((mean_ind_or_le ..).trans ((add_le_add (tail_one hs hl u (t - a - b)) h2).trans ?_))
  · rw [le_abs] at hx; omega
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (interp hC h hl) (by positivity)))
  rw [mul_add, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  congr 3 <;> push_cast <;> ring
theorem count_le (hs : 3 ≤ s) (hl : 0 < l) (u : Fin n → ℝ) (a b : Fin n → ℤ) (t : ℤ) {C N : ℝ} (hC : 0 < C)
    (h : ∀ j, |a j + u j + b j| ≤ C) (hN : ∑ j, (a j + u j + b j) ^ 2 ≤ N) :
    mean (each n fun j => gauss s (u j)) (fun y => #{j | t ≤ |(a + y + b) j|}) ≤
      .ofReal ((1 + l⁻¹) / (2.5066 * s) * exp (l ^ 2 * s ^ 2 / 2 - l * t) * (2 * n + N / C ^ 2 * exp (l * C))) := by
  have s0 : 0 < s := by linarith
  have e (y : Fin n → ℤ) : (#{j | t ≤ |(a + y + b) j|} : ℝ≥0∞) = ∑ j, ind (t ≤ |a j + y j + b j|) := by
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun j _ => by rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← mul_ind, one_mul]; rfl
  simp only [e, mean_sum, fun j => mean_each_coord (fun j => gauss s (u j)) j fun x => ind (t ≤ |a j + x + b j|)]
  refine (sum_le_sum fun j _ => tail_two hs hl (u j) (a j) (b j) t hC (h j)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← mul_sum, sum_add_distrib, ← sum_mul, ← sum_div, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ)]
  gcongr

/-! ## Lengths -/
/-- The Euclidean length. -/
def len (v : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖
theorem len_sq (v : Fin n → ℝ) : len v ^ 2 = ∑ j, v j ^ 2 := EuclideanSpace.real_norm_sq_eq _
theorem len_le {v : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∑ j, v j ^ 2 ≤ a ^ 2) : len v ≤ a :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) ha two_ne_zero).1 ((len_sq v).trans_le h)
theorem len_add (v w : Fin n → ℝ) : len (v + w) ≤ len v + len w := norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 w)
theorem abs_le_len (v : Fin n → ℝ) (j) : |v j| ≤ len v := PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) j
theorem len_sum {ι : Type} (S : Finset ι) (v : ι → Fin n → ℝ) : len (∑ i ∈ S, v i) ≤ ∑ i ∈ S, len (v i) := by
  rw [len, WithLp.toLp_sum]; exact norm_sum_le ..
theorem abs_offset (o j) : |(offsetVec o j : ℝ)| ≤ 1 := by
  rw [offsetVec]; split_ifs <;> simp
theorem len_offset (o) : len (fun j => (offsetVec o j : ℝ)) ≤ 43 :=
  len_le (by norm_num) ((sum_le_card_nsmul _ _ 1 fun j _ => (sq_le_one_iff_abs_le_one _).2 (abs_offset o j)).trans (by simp; norm_num))
theorem len_scale {c : Chal} (f : Fit c) (v : Common.Vec n ℤ) :
    ∑ j, ((scale c v j : ℤ) : ℝ) ^ 2 ≤ 938.4 * ∑ j, (v j : ℝ) ^ 2 := by
  have h (j : Fin 128) : ‖Spectral.ev (Spectral.toR c) (Spectral.zz j)‖ ≤ √938.4 := by
    have k := (sqrt_le_iff.1 (JointTest.Proof.fit_admissible f).2).2
    rw [avg, div_le_iff₀ (by norm_num)] at k
    have one := (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (j.castLE (by norm_num)))).trans k
    rw [Glaze.Proof.value_eq] at one
    exact le_sqrt_of_sq_le (sub_le_iff_le_add.1 (abs_le_of_sq_le_sq' (b := 878.4) (one.trans (by norm_num)) (by norm_num)).2 |>.trans (by norm_num))
  have k := pow_le_pow_left₀ (Spectral.nrm_nonneg _) (Spectral.nrm_scale h v) 2
  rwa [mul_pow, Spectral.nrm, Spectral.nrm, sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity), square_cast, square_cast] at k
variable {ρ : Row}
/-- The first part of the shift of a rest that passes the key check is short. -/
theorem len_shift (row : ρ ∈ rows) {x : Pair} {κ : Fin 128 → ℤ} (p : ρ.Passes x κ) {c : Chal} (f : Fit c) :
    len (-shifted c ((ρ.D : ℝ)⁻¹ • real x)).1 ≤ ρ.bt / 10000 * ρ.dev.1 := by
  have k := (keyCheck' _ _ _ _ _ _ (inRange row) p.2 (JointTest.Proof.fit_admissible f)).2.1
  rw [Glaze.Proof.shiftSq_eq (inRange row)] at k
  have part := (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map (Fin.castLEEmb (show 7 * 256 ≤ 15 * 256 by norm_num))))
    fun _ _ _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans k
  have r := rowFacts row
  have d0 : 0 < ρ.dev.1 := by linarith [r.dev.1]
  have b : ρ.B ≤ ρ.bt / 10000 := by
    rw [Row.B, Row.b, div_le_iff₀ r.scale]
    exact (Int.floor_le _).trans_eq (by ring)
  rw [sum_map, sum_congr rfl (g := fun i => (-shifted c ((ρ.D : ℝ)⁻¹ • real x)).1 i ^ 2 / ρ.dev.1 ^ 2) fun i _ => ?_, ← sum_div,
    div_le_iff₀ (by positivity), show (ρ.checked x κ).len = ρ.B from rfl] at part
  · refine len_le (by positivity) (part.trans ?_)
    have := pow_le_pow_left₀ (by linarith [r.B.1]) b 2
    rw [mul_pow]
    gcongr; linarith
  · have l : (Fin.castLEEmb (show 7 * 256 ≤ 15 * 256 by norm_num) i).divNat.val < 7 := by show i.val / 256 < 7; omega
    refine congrArg₂ (· / ·) ?_ (by simp only [Row.checked, if_pos l, (dev_sq row).1, sub_add_cancel])
    rw [Prod.fst_neg, Pi.neg_apply, neg_sq]
    exact congrArg (· ^ 2) (congrFun (congrArg Prod.fst (parts_shift (ρ := ρ) (x := x) (κ := κ) (c := c))) i)

/-! ## The rows -/
def longQ (ρ : Row) : ℚ :=
  if ρ.dev₁ ≤ 105000 then 0.002 else if ρ.dev₁ ≤ 110000 then 0.004 else if ρ.dev₁ ≤ 112500 then 0.007 else if ρ.dev₁ ≤ 115000 then 0.01 else 0.025
theorem longQ_eq : (longQ ρ : ℝ) = ρ.long := by
  rw [longQ, Row.long]; split_ifs <;> norm_num
def varQ (ρ : Row) : ℚ := ρ.α₀.getD (ρ.N.choose (ρ.T - 1) * ρ.α)
/-- Bounds on `√keyVar`, on the deviation of one party, on the shift, on one centre and on the length of all centres. -/
def rootQ (ρ : Row) : ℕ := ⌈varQ ρ⌉.toNat.sqrt + 1
def devQ (ρ : Row) : ℕ := (ρ.dev₁ ^ 2 / ρ.T').sqrt + 1
def moveQ (ρ : Row) : ℚ := ρ.T' * (ρ.bt / 10000 * devQ ρ)
def capQ (ρ : Row) : ℚ := 1 + moveQ ρ + 74.4 * rootQ ρ
def normQ (ρ : Row) : ℚ := 43 + moveQ ρ + 1507 * rootQ ρ
def lowQ (ρ : Row) (C : ℚ) : ℕ := Spectrum.expLo (524168 / ρ.dev₁ ^ 2 * (524168 / 2 - C))
theorem rows_long : ∀ ρ ∈ rows, varQ ρ ≤ rootQ ρ ^ 2 ∧ ρ.dev₁ ^ 2 ≤ devQ ρ ^ 2 * ρ.T' ∧ 0 < lowQ ρ 0 ∧ 0 < lowQ ρ (capQ ρ) ∧
    (1 + ρ.dev₁ ^ 2 / 524168) / (2.5066 * ρ.dev₁) * (3584 * (Spectrum.unit / lowQ ρ 0) +
      normQ ρ ^ 2 / capQ ρ ^ 2 * (Spectrum.unit / lowQ ρ (capQ ρ))) ≤ longQ ρ := by
  decide +kernel
theorem exp_le_low {C : ℚ} (h : 0 < lowQ ρ C) : exp (-(524168 / ρ.dev₁ ^ 2 * (524168 / 2 - C))) ≤ Spectrum.unit / lowQ ρ C := by
  have k := Spectrum.expLo_le (524168 / ρ.dev₁ ^ 2 * (524168 / 2 - C))
  push_cast at k
  rw [exp_neg, le_div_iff₀ (Nat.cast_pos.2 h), inv_mul_le_iff₀ (exp_pos _)]
  exact k
end Lengths
open Lengths

theorem longSmall : LongSmall := by
  intro Γ S d c o rest short fit cap
  obtain ⟨q1, q2, q3, q4, q5⟩ := rows_long _ rest.row
  have T : (0 : ℝ) < (Γ.row #S).T' := Nat.cast_pos.2 (rowFacts rest.row).t.1
  have s : (105000 : ℝ) ≤ (Γ.row #S).dev₁ := by exact_mod_cast (Accepting.rows_width _ rest.row).1
  have w : √(Γ.row #S).T' * (Γ.row #S).dev.1 = (Γ.row #S).dev₁ := by
    simp only [Row.dev, ← sqrt_mul T.le, mul_div_cancel₀ _ T.ne', sqrt_sq (Nat.cast_nonneg _)]
  have one : (Γ.ρ.width.1 : ℝ) = 1 := by rw [show Γ.ρ.width.1 = 1 from (rows_widths _ rest.row).1, Rat.cast_one]
  have root : √(keyVar Γ.ρ) ≤ rootQ (Γ.row #S) := sqrt_le_iff.2 ⟨by positivity, by rw [keyVar]; exact_mod_cast q1⟩
  have dev : (Γ.row #S).dev.1 ≤ devQ (Γ.row #S) := sqrt_le_iff.2 ⟨by positivity, by rw [div_le_iff₀ T]; exact_mod_cast q2⟩
  set u := (-shifted c ((Γ.ρ.D : ℝ)⁻¹ • real (∑ i ∈ S, Γ.Δ.rest d S i))).1 with hu
  have move : len u ≤ moveQ (Γ.row #S) := by
    rw [hu, ← Accepting.centre, Prod.fst_sum]
    refine (len_sum ..).trans ((sum_le_card_nsmul _ _ _ fun (i : S) _ => len_shift rest.row (rest.check i i.2) fit).trans ?_)
    rw [card_univ, Fintype.card_coe, nsmul_eq_mul, moveQ, ← rest.size]
    push_cast
    gcongr
  have key : len (fun j => ((scale c d.secret.1 j : ℤ) : ℝ)) ≤ 1507 * rootQ (Γ.row #S) := by
    refine len_le (by positivity) ((len_scale fit _).trans ?_)
    have := (sqrt_le_iff.1 root).2
    have : 0 < keyVar Γ.ρ := var_pos (ρ := Γ.row #S) rest.row
    have := short.1
    rw [one] at this
    linarith
  have m0 : (0 : ℝ) ≤ moveQ (Γ.row #S) := (norm_nonneg _).trans move
  have all := (len_add _ _).trans (add_le_add ((len_add _ _).trans (add_le_add (len_offset o) move)) key)
  have h := count_le (s := (Γ.row #S).dev₁) (l := 524168 / (Γ.row #S).dev₁ ^ 2) (by linarith) (by positivity) u (offsetVec o) (scale c d.secret.1) 524168
    (C := capQ (Γ.row #S)) (N := normQ (Γ.row #S) ^ 2) (by rw [capQ]; push_cast; positivity) (fun j => ?_) ?_
  · simp only [noiseAt, around, mean_indep₂, mean_const, w]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have e0 := exp_le_low q3
    have e1 := exp_le_low q4
    have q5 := (Rat.cast_le (K := ℝ)).2 q5
    rw [longQ_eq] at q5
    push_cast at q5 e0 ⊢
    refine le_trans ?_ q5
    rw [mul_assoc, mul_add, mul_comm (exp _), mul_left_comm (exp _), ← exp_add, inv_div]
    refine mul_le_mul (by norm_num) (add_le_add (mul_le_mul (by norm_num) (le_trans (le_of_eq ?_) e0) (exp_pos _).le (by norm_num))
      (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) e1) (by positivity))) (by positivity) (by positivity)
    all_goals congr 1; field_simp; ring
  · have := cap.1 j
    rw [one] at this
    have := abs_offset o j
    have := abs_le_len u j
    rw [capQ]
    push_cast
    linarith [abs_add_three (offsetVec o j : ℝ) (u j) (scale c d.secret.1 j : ℤ)]
  · refine (len_sq _).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (all.trans_eq ?_) 2)
    rw [normQ]
    push_cast; rfl

end Glaze.Game.Signing
