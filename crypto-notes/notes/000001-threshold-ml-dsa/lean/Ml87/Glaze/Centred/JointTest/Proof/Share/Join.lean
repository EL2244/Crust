import Ml87.Glaze.Centred.JointTest.Proof.Share.Moments
import Ml87.Glaze.Centred.JointTest.Proof.Share.Powers
import Ml87.Glaze.Centred.JointTest.Proof.Share.Wick
import Ml87.Glaze.Centred.JointTest.Proof.Share.Mains
-- A copy of `Glaze.Centred.JointTest.Proof.Share.Join` at the constants of ML-DSA-87.
/-! # From five moments to the share -/
noncomputable section
namespace JointTest.Share
open Common Finset Classical Polynomial Glaze Glaze.Proof JointTest.Proof Matrix
open scoped ComplexConjugate
set_option linter.constructorNameAsVariable false
attribute [local irreducible] tuples Ball
namespace Join

theorem shapes : ∀ k ∈ kinds, (∀ i, k.μ i ≤ 5) ∧ ∑ i, k.μ i ≤ 5 ∧ (∀ i j, i ≠ j → k.μ i * k.μ j ≤ k.μ 0 * k.μ 1) ∧ 0 ≤ k.chance := by decide +kernel
def count : ℚ := 256 * 254 * 252 * 250 * 248
def mid (k : Kind) : ℚ := k.chance * (k.main / 1000)
def err (k : Kind) : ℚ := k.chance * (1 / 1000 + (4 * (k.μ 0 * k.μ 1) * 256 ^ 3 * k.all + 256 ^ 4 / 2 * k.twins) / count)
def at_ (f : Kind → ℚ) (m : ℕ) : ℚ := ((kinds.filter (·.m = m)).map f).sum
theorem figure : 3015 * (4125 * 6235) ^ 2 / 3400 ≤ -1119529938515625 + 3200887659375 * (at_ mid 1 - at_ err 1) + 1282805250 * (at_ mid 2 - at_ err 2) -
    9055150 * (at_ mid 3 + at_ err 3) + 5735 * (at_ mid 4 - at_ err 4) - (at_ mid 5 + at_ err 5) := by decide +kernel
theorem ball_pos : (0 : ℝ) < #Ball := by exact_mod_cast Ball_nonempty.card_pos
theorem count_eq : (#tuples : ℝ) = count := by rw [counts.1, count]; norm_num

/-- The mean of a product of powers, over challenges and tuples of roots. -/
def both (μ : Fin 5 → ℕ) : ℝ := (∑ c ∈ Ball, (∑ l ∈ tuples, ∏ i, W (energy c (l i)) ^ μ i) / #tuples) / #Ball
theorem near (hr : Remainder) (hs : Rests) {k} (hk : k ∈ kinds) : |k.chance * both k.μ - mid k| ≤ err k := by
  obtain ⟨le, sum, pair, pos⟩ := shapes k hk
  choose z hz using fun l => hasExp.2 (block (Res l))
  choose A hA using fun l => hasExp.1 (cap (Res l))
  obtain ⟨z₀, hz₀⟩ := hasExp.2 (block Level)
  obtain ⟨A₀, hA₀⟩ := hasExp.1 (cap Level)
  have box (a) (ha : a ∈ Iic fun i => 2 * k.μ i) : size (diag a) ≤ 20 ∧ ∀ i j, i ≠ j → a i * a j ≤ 4 * (k.μ 0 * k.μ 1) := by
    have b (i) : a i ≤ 2 * k.μ i := mem_Iic.1 ha i
    refine ⟨(sum_le_sum (g := fun i => 4 * k.μ i) fun i _ => by have := b i; simp only [diag]; omega).trans (by rw [← mul_sum]; omega), fun i j ne => ?_⟩
    exact (Nat.mul_le_mul (b i) (b j)).trans (by have := pair i j ne; nlinarith)
  have one (l) (hl : l ∈ tuples) : ∑ c ∈ Ball, ∏ i, W (energy c (l i)) ^ k.μ i = #Ball * read k.μ fun α => Λ (z l α) := by
    simp only [wicks _ (le _), prod_univ_sum, prod_mul_distrib]
    rw [sum_comm, read, mul_sum]
    refine sum_congr (by ext; simp [Pi.le_def]) fun a ha => ?_
    rw [← mul_sum, moments l hl _ (hz l) a (box a ha).1, mul_left_comm]
  have T : (0 : ℝ) < #tuples := by rw [count_eq, count]; norm_num
  have e : both k.μ = (∑ l ∈ tuples, read k.μ fun α => Λ (z l α)) / #tuples := by
    rw [both, ← sum_div, sum_comm, sum_congr rfl one, ← mul_sum, mul_div_assoc, mul_div_cancel_left₀ _ ball_pos.ne']
  have gap : |(∑ l ∈ tuples, read k.μ fun α => Λ (z l α)) - #tuples * read k.μ fun α => Λ (z₀ α)| ≤
      4 * (k.μ 0 * k.μ 1) * 256 ^ 3 * k.all + 256 ^ 4 / 2 * k.twins := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    simp only [read, ← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun a => (∏ i, ((wick (k.μ i)).getD (a i) 0 : ℝ)) * (fact (diag a) *
      ((4 * (k.μ 0 * k.μ 1) : ℕ) * 256 ^ 3 * all (diag a) + 256 ^ 4 / 2 * conv twins all (diag a)))) fun a ha => ?_).trans (le_trans (le_of_eq ?_) (add_le_add
      (mul_le_mul_of_nonneg_left (hs k hk).1 (by positivity)) (mul_le_mul_of_nonneg_left (hs k hk).2 (by positivity)))))
    · rw [← mul_sum, ← mul_sum, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ((sum_le_sum fun l _ =>
        compare l _ _ _ _ (hz l) hz₀ (hA l) hA₀ _ (box a ha).1).trans (hr A A₀ (fun l _ => hA l) hA₀ a _ (box a ha).1 (box a ha).2))) (by positivity))
        (by positivity)
    · rw [read, read, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by push_cast; ring
  have main := mains z₀ hz₀ k hk
  rw [mid, err]
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (by exact_mod_cast pos), ← count_eq, e]
  refine mul_le_mul_of_nonneg_left ((abs_sub_le _ (read k.μ fun α => Λ (z₀ α)) _).trans ?_) (by exact_mod_cast pos)
  rw [add_comm, div_sub' T.ne', abs_div, abs_of_pos T]
  exact add_le_add main (div_le_div_of_nonneg_right gap T.le)

theorem energy_rev (c : Chal) (j : Fin 256) : energy c j.rev = energy c j := by
  have r : root j.rev = conj (root j) := by
    have h := conj_root_pow j 1
    rw [pow_one] at h
    rw [eq_inv_of_mul_eq_one_left h]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [Mom.root_base j, Mom.root_base j.rev, ← pow_add, show 2 * j.rev.val + 1 + (2 * j.val + 1) = 512 by rw [Fin.val_rev]; omega]
    exact Mom.prim.pow_eq_one
  rw [energy, energy, ← Complex.norm_conj (value _ j)]
  simp [value, r]
/-- The tested sum less 3,600. -/
def excess (c : Chal) : ℝ := avg fun j => W (energy c j)
theorem moment (hr : Remainder) (hs : Rests) (m : ℕ) (h1 : 1 ≤ m) (h5 : m ≤ 5) : |(∑ c ∈ Ball, excess c ^ m) / #Ball - at_ mid m| ≤ at_ err m := by
  simp only [excess, fun c => powers (fun j => W (energy c j)) (fun j => by rw [energy_rev]) m h1 h5, at_]
  have sub : ∀ k ∈ kinds.filter (·.m = m), k ∈ kinds := fun k h => List.mem_of_mem_filter h
  generalize kinds.filter (·.m = m) = L at sub
  induction L with
  | nil => simp
  | cons k L ih =>
    have a := near hr hs (sub k List.mem_cons_self)
    have b := ih fun k h => sub k (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, add_div, ← mul_sum, mul_div_assoc, Rat.cast_add]
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add a b)
theorem quartic (c : Chal) : ((∑ t, polyMul c (conjugate c) t ^ 2 : ℤ) : ℝ) = avg fun j => energy c j * energy c j := by
  have e (t : Fin 256) : ((polyMul c (conjugate c) t : ℤ) : ℝ) = (times (fun i => (c i : ℝ)) *ᵥ fun i => (conjugate c i : ℝ)) t := by
    simp only [polyMul, times, mulVec, dotProduct]
    push_cast
    rfl
  push_cast
  simp only [e, sq_times, value_conjugate, Complex.norm_conj, energy]
theorem below {c : Chal} (hc : c ∈ Ball) : (-585 - excess c) * ((excess c - 525) * (excess c - 2635)) ^ 2 ≤
    if Fit c then 3015 * (4125 * 6235) ^ 2 else 0 := by
  rw [Challenge.ball_eq, Challenge.mem_ball] at hc
  have sq : ∑ k, c k ^ 2 = 60 := by
    rw [show (60 : ℤ) = (Challenge.weight c : ℕ) by rw [hc.2]; rfl, Challenge.weight, card_filter]
    push_cast
    exact sum_congr rfl fun k _ => by rcases hc.1 k with e | e | e <;> simp [e]
  have mean : ∑ j, energy c j = 256 * 60 := by
    have p := (avg_value_sq fun k => (c k : ℝ)).trans (show _ = (60 : ℝ) by exact_mod_cast sq)
    rw [avg, div_eq_iff (by norm_num)] at p
    exact p.trans (mul_comm ..)
  have x : excess c = (∑ t, polyMul c (conjugate c) t ^ 2 : ℤ) - 7200 := by
    rw [quartic]
    simp only [excess, avg, W, sum_add_distrib, sum_sub_distrib, ← mul_sum, mean, sq, pow_two, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have low : -3600 ≤ excess c := by
    have : 0 ≤ ∑ j, (energy c j - 60) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [excess, avg, W, sum_add_distrib, sum_sub_distrib, ← mul_sum, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at this ⊢; linarith
  by_cases high : -585 ≤ excess c
  · refine (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans ?_
    split_ifs <;> norm_num
  rw [if_pos ⟨sq, by
    have : (∑ t, polyMul c (conjugate c) t ^ 2 : ℤ) < 6615 := by rw [x] at high; exact_mod_cast (by linarith : ((_ : ℤ) : ℝ) < 6615)
    omega, fun k => by rcases hc.1 k with e | e | e <;> simp [e]⟩, show (excess c - 525) * (excess c - 2635) = (525 - excess c) * (2635 - excess c) by ring]
  have := not_le.1 high
  gcongr <;> first | linarith | exact mul_nonneg (by linarith) (by linarith)
end Join
open Join

theorem share_of (hr : Remainder) (hs : Rests) : Share := by
  have f : ((3015 * (4125 * 6235) ^ 2 / 3400 : ℚ) : ℝ) ≤ _ := Rat.cast_le.2 figure
  have m (n a b) := abs_le.1 (moment hr hs n a b)
  have m1 := m 1 le_rfl (by norm_num); have m2 := m 2 (by norm_num) (by norm_num); have m3 := m 3 (by norm_num) (by norm_num)
  have m4 := m 4 (by norm_num) (by norm_num); have m5 := m 5 (by norm_num) le_rfl
  have s := div_le_div_of_nonneg_right (sum_le_sum fun c hc => below hc) ball_pos.le
  have p (x : ℝ) : (-585 - x) * ((x - 525) * (x - 2635)) ^ 2 =
      -1119529938515625 + 3200887659375 * x ^ 1 + 1282805250 * x ^ 2 - 9055150 * x ^ 3 + 5735 * x ^ 4 - x ^ 5 := by ring
  simp only [p, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, add_div, sub_div, mul_div_assoc, ← sum_filter,
    mul_div_cancel_left₀ _ ball_pos.ne'] at s
  push_cast at f
  have g : (1 : ℝ) / 3400 ≤ #{c ∈ Ball | Fit c} / #Ball := by
    rw [← mul_div_assoc _ ((4125 * 6235) ^ 2 : ℝ), mul_comm _ ((4125 * 6235) ^ 2 : ℝ), mul_div_assoc] at s
    have : 3015 * (4125 * 6235) ^ 2 / 3400 ≤ 3015 * ((4125 * 6235) ^ 2 * ((#{c ∈ Ball | Fit c} : ℝ) / #Ball)) :=
      f.trans (le_trans (by linarith [m1.1, m2.1, m3.2, m4.1, m5.2]) s)
    linarith
  rw [div_le_div_iff₀ (by norm_num) ball_pos] at g
  unfold Share
  exact_mod_cast (by linarith : (#Ball : ℝ) ≤ 3400 * #{c ∈ Ball | Fit c})

end JointTest.Share
