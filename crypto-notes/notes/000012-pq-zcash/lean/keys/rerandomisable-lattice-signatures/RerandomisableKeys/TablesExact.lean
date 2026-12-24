import RerandomisableKeys.TablesSigner
/-! The exact test: its integer ratio is (1 - 2 ^ (-168)) w / W0, and small errors in computing it keep the test inside its margin. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
open Real Finset NegacyclicNorm
open scoped ENNReal
variable {K : Type} [CommRing K] [Algebra ℝ K] (N : Neg 256 K)
/-- <z, z> in the integer form -/
noncomputable def form (z : Y N) : ℤ := ∑ q, by2 (2 ^ 28) 5 q * coords N z q ^ 2
/-- apart from the step weights, which cancel their factors 2 ^ 32: num / den = (1 - 2 ^ (-168)) D(z) / (ϖ(y) W0) -/
theorem test_ratio (y z : Y N) (h : (pub N).π y ≠ 0) : (pub N).D z / ((pub N).π y * (pub N).W0) * .ofReal (1 - 1 / 2 ^ 168) =
    .ofReal (2 ^ (-(form N z : ℝ) / 2 ^ 30) * testConst / ∏ q, (by2 wt0 wt1 q (coords N y q) : ℕ)) := by
  have T : ∀ q, (0 : ℝ) < (by2 (2 ^ 32) tot1 q : ℕ) := fun q => by rcases q with ⟨_ | _, _⟩ <;> norm_num [by2_none, by2_some, tot1]
  have p : (pub N).π y = .ofReal ((∏ q, (by2 wt0 wt1 q (coords N y q) : ℕ) : ℕ) / ((2 ^ 32) ^ 256 * tot1 ^ 4096)) := by
    have := prod_by2 (fun n : ℕ => (n : ℝ)) (2 ^ 32) tot1
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    rw [pub_π, ← this, Nat.cast_prod, ← prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun q _ => div_nonneg (Nat.cast_nonneg _) (T q).le]
    exact prod_congr rfl fun q _ => by rw [ENNReal.ofReal_div_of_pos (T q), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mask1]
  have e : exp (-‖emb c0 c1 z‖ ^ 2) = 2 ^ (-(form N z : ℝ) / 2 ^ 30) := by
    rw [rpow_def_of_pos two_pos, EuclideanSpace.norm_sq_eq, form, Int.cast_sum, neg_div, mul_neg, sum_div, mul_sum]
    congr 2; refine sum_congr rfl fun ⟨o, i⟩ _ => ?_
    cases o <;> simp [emb, by2, coords, cf_cast, mul_pow, sq_sqrt c_pos.1.le, sq_sqrt c_pos.2.le] <;> simp only [c0, c1] <;> ring
  have w : 0 < W0 := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (pub N).W1.2.2.1)
  have t := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (p ▸ h))
  have z0 := Z_pos; have c := const_pos
  have A : (0 : ℝ) < (2 ^ 32) ^ 256 * tot1 ^ 4096 := mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num [tot1]) _)
  have P := (div_pos_iff_of_pos_right A).1 t
  have m : (0 : ℝ) < 1 - 1 / 2 ^ 168 := by norm_num
  rw [p, show (pub N).D z = .ofReal (exp (-‖emb c0 c1 z‖ ^ 2) / Z) from rfl, show (pub N).W0 = .ofReal W0 from rfl, ← ENNReal.ofReal_mul t.le,
    ← ENNReal.ofReal_div_of_pos (mul_pos t w), ← ENNReal.ofReal_mul (div_nonneg (div_nonneg (exp_pos _).le z0.le) (mul_pos t w).le), e, W0]
  generalize ((2 : ℝ) ^ 32) ^ 256 * tot1 ^ 4096 = a at *; generalize (1 - 1 / 2 ^ 168 : ℝ) = μ at *
  congr 1; field_simp
/-- a ratio computed to relative error 2 ^ (-174), compared with a coin to absolute error 2 ^ (-189) from below -/
theorem rounded_test {x r q : ℝ} (x0 : 0 ≤ x) (h : |r - (1 - 1 / 2 ^ 168) * x| ≤ x / 2 ^ 174) (a : q ≤ r) (b : x ≤ 1 → r - 1 / 2 ^ 189 ≤ q) :
    q ≤ x ∧ (x ≤ 1 → x ≤ q + 33 / 2 ^ 173) := by
  have := abs_le.1 h
  exact ⟨by nlinarith, fun l => by have := b l; nlinarith⟩
/-- n products, each cut to a relative error η -/
theorem cut_products {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1) (cut : ℝ → ℝ) (h : ∀ x, 0 ≤ x → (1 - η) * x ≤ cut x ∧ cut x ≤ x) :
    ∀ l : List ℝ, (∀ v ∈ l, 0 ≤ v) → (1 - l.length * η) * l.prod ≤ l.foldr (fun v a => cut (v * a)) 1 ∧ l.foldr (fun v a => cut (v * a)) 1 ≤ l.prod ∧
      0 ≤ l.foldr (fun v a => cut (v * a)) 1
  | [], _ => by simp
  | v :: l, p => by
    obtain ⟨a, b, c⟩ := cut_products η0 η1 cut h l fun u m => p u (.tail _ m)
    have v0 := p v (.head _); have k := h _ (mul_nonneg v0 c); have n := Nat.cast_nonneg (α := ℝ) l.length
    simp only [List.foldr, List.prod_cons, List.length_cons, Nat.cast_succ]
    have s := mul_le_mul_of_nonneg_left a (mul_nonneg (sub_nonneg.2 η1) v0)
    exact ⟨by nlinarith [mul_nonneg (mul_nonneg v0 (c.trans b)) (mul_nonneg n (mul_nonneg η0 η0))], k.2.trans (mul_le_mul_of_nonneg_left b v0),
      (mul_nonneg (sub_nonneg.2 η1) (mul_nonneg v0 c)).trans k.1⟩
end EitherOrderSigning.ManyMessageSet.Tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.test_ratio
#print axioms EitherOrderSigning.ManyMessageSet.Tables.rounded_test
#print axioms EitherOrderSigning.ManyMessageSet.Tables.cut_products
