import ExactSeeds.Statement.Values
/-! # Means of products over independent places, and tails of counts

Places may be independent only once a cell is given for each of them. A bound that holds in each cell then multiplies over
the places. A bound on the mean of a power of a count gives a bound on the tail of the count. -/
noncomputable section
namespace ExactSeeds.Proof.Wide.Mix
open Classical Finset Common
open scoped BigOperators

/-- The mean of a product over independent places is the product of the means. -/
theorem expect_pi {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (f : ι → α → ℝ) :
    𝔼 z : ι → α, ∏ i, f i (z i) = ∏ i, 𝔼 a, f i a := by
  simp only [expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- Places that are independent once their cells are given. The factor at a place may read all cells. -/
theorem cells_prod_le {ι X κ : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] [Fintype κ] [DecidableEq κ]
    (cell : X → κ) (φ : (ι → κ) → ι → X → ℝ) (β : ι → ℝ) (φ0 : ∀ a k x, 0 ≤ φ a k x)
    (h : ∀ a k, 𝔼 x, (if cell x = a k then φ a k x else 0) ≤ (𝔼 x, if cell x = a k then (1 : ℝ) else 0) * β k) :
    𝔼 w : ι → X, ∏ k, φ (fun k => cell (w k)) k (w k) ≤ ∏ k, β k := by
  have split (w : ι → X) : ∏ k, φ (fun k => cell (w k)) k (w k) =
      ∑ a : ι → κ, ∏ k, if cell (w k) = a k then φ a k (w k) else 0 := by
    rw [sum_eq_single (fun k => cell (w k)) (fun a _ ha => ?_) (by simp)]
    · simp only [if_true]
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
      exact prod_eq_zero (mem_univ k) (if_neg hk.symm)
  have one : ∑ c : κ, (𝔼 x, if cell x = c then (1 : ℝ) else 0) = 1 := by
    rw [← expect_sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true, Fintype.expect_const]
  simp only [split]
  rw [expect_sum_comm]
  calc ∑ a : ι → κ, 𝔼 w : ι → X, ∏ k, (if cell (w k) = a k then φ a k (w k) else 0)
      ≤ ∑ a : ι → κ, ∏ k, (𝔼 x, if cell x = a k then (1 : ℝ) else 0) * β k := sum_le_sum fun a _ => by
        rw [expect_pi fun k x => if cell x = a k then φ a k x else 0]
        exact prod_le_prod₀ (fun k _ => expect_nonneg fun x _ => by split_ifs; exacts [φ0 _ _ _, le_rfl]) fun k _ => h a k
    _ = ∏ k, ∑ c : κ, (𝔼 x, if cell x = c then (1 : ℝ) else 0) * β k := by rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ k, β k := by simp only [← sum_mul, one, one_mul]

/-- A value that is `c` on a share of at most `χ` of a cell, and the smaller `d` on the rest of the cell. -/
theorem expect_cell_two {X : Type} [Fintype X] (r p : X → Prop) [DecidablePred r] [DecidablePred p] {c d χ : ℝ} (hd : d ≤ c)
    (h : (#{x | r x ∧ p x} : ℝ) ≤ χ * #{x | r x}) :
    𝔼 x, (if r x then if p x then c else d else 0) ≤ (𝔼 x, if r x then (1 : ℝ) else 0) * ((1 - χ) * d + χ * c) := by
  have e (x : X) : (if r x then if p x then c else d else 0) =
      d * (if r x then 1 else 0) + (c - d) * if r x ∧ p x then 1 else 0 := by
    by_cases h1 : r x <;> by_cases h2 : p x <;> simp [h1, h2]
  simp only [e, expect_eq_sum_div_card, sum_add_distrib, ← mul_sum, sum_boole]
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hd)]

/-- The same with no cells. -/
theorem expect_two {X : Type} [Fintype X] [Nonempty X] (p : X → Prop) [DecidablePred p] {c d χ : ℝ} (hd : d ≤ c)
    (h : (#{x | p x} : ℝ) ≤ χ * Fintype.card X) : 𝔼 x, (if p x then c else d) ≤ (1 - χ) * d + χ * c := by
  have := expect_cell_two (fun _ : X => True) p (χ := χ) hd (by simpa using h)
  simpa using this

/-- A product with the factor `l` at each member of a set. -/
theorem prod_weight {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (l : ℝ) :
    ∏ k, (if k ∈ S then l else 1) = l ^ #S := by
  rw [prod_ite_mem, univ_inter, prod_const]

/-- A count above `K` has a power of at least `l ^ (K + 1)`. -/
theorem ite_le_pow {l : ℝ} (hl : 1 ≤ l) (K n : ℕ) : (if K < n then (1 : ℝ) else 0) ≤ l ^ n / l ^ (K + 1) := by
  split_ifs with h
  · exact (one_le_div (by positivity)).2 (pow_le_pow_right₀ hl h)
  · positivity

/-- Chernoff's bound on the tail of a count. -/
theorem chernoff {X : Type} [Fintype X] (N : X → ℕ) {l M : ℝ} (hl : 1 ≤ l) (K : ℕ) (h : 𝔼 x, l ^ N x ≤ M) :
    𝔼 x, (if K < N x then (1 : ℝ) else 0) ≤ M / l ^ (K + 1) := by
  refine (expect_le_expect fun x _ => ite_le_pow hl K (N x)).trans ?_
  rw [← expect_div]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The tail of a count of independent places, each of which joins with chance at most `χ`. -/
theorem binomial_tail {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] (p : ι → X → Prop)
    [∀ i, DecidablePred (p i)] {χ l : ℝ} (hl : 1 ≤ l) (h : ∀ i, (#{x | p i x} : ℝ) ≤ χ * Fintype.card X) (K : ℕ) :
    𝔼 z : ι → X, (if K < #{i | p i (z i)} then (1 : ℝ) else 0) ≤ (1 - χ + χ * l) ^ Fintype.card ι / l ^ (K + 1) := by
  refine chernoff (fun z : ι → X => #{i | p i (z i)}) hl K ?_
  simp only [← prod_weight, mem_filter, mem_univ, true_and]
  rw [expect_pi fun i x => if p i x then l else 1, ← card_univ (α := ι), ← prod_const]
  refine prod_le_prod₀ (fun i _ => expect_nonneg fun x _ => by split_ifs <;> linarith) fun i _ => ?_
  exact (expect_two (p i) hl (h i)).trans_eq (by ring)

/-! ## One coefficient of the low part -/

theorem both_range (w : Fq) : -1 ≤ both w ∧ both w ≤ 8380415 := by
  have h : ((4190208 : Fq) - 16 * w).val < 8380417 := ZMod.val_lt _
  simp only [both, q]
  split_ifs <;> omega
theorem cast_both (w : Fq) : ((both w : ℤ) : Fq) = 4190208 - 16 * w := by
  have h : ((((4190208 : Fq) - 16 * w).val : ℤ) : Fq) = 4190208 - 16 * w := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [both]
  split_ifs with e
  · rw [← h, e, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, Int.cast_neg]
  · exact h
/-- Two integers of the range with one residue are equal. -/
theorem eq_of_cast {x y : ℤ} (hx : -1 ≤ x ∧ x ≤ 8380415) (hy : -1 ≤ y ∧ y ≤ 8380415) (h : (x : Fq) = y) : x = y := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub x y q).1 h
  simp only [q, Nat.cast_ofNat] at this
  omega
theorem both_eq {w : Fq} {x : ℤ} (hx : -1 ≤ x ∧ x ≤ 8380415) (h : (x : Fq) = 4190208 - 16 * w) : both w = x :=
  eq_of_cast (both_range w) hx ((cast_both w).trans h.symm)
theorem sixteen : (16 : Fq) * 7856641 = 1 := by decide +kernel
theorem both_injective : Function.Injective both := fun w w' h => by
  have e := (cast_both w).symm.trans ((congrArg (fun x : ℤ => (x : Fq)) h).trans (cast_both w'))
  linear_combination (-7856641) * e - (w - w') * sixteen
/-- The high bits and `κ` fix the value. -/
theorem eq_of_top {w w' : Fq} (h : top w = top w') (hk : kappa w = kappa w') : w = w' := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 16).1 h
  simp only [kappa, Nat.cast_ofNat] at this hk
  exact both_injective (by omega)
theorem kappa_range (w : Fq) : -1 ≤ kappa w ∧ kappa w ≤ 523775 := by
  have := both_range w
  simp only [kappa]
  omega
/-- Each cell has at least `G` values. -/
theorem card_cell (α : ZMod 16) : 523776 ≤ #{w : Fq | top w = α} := by
  have lt : α.val < 16 := ZMod.val_lt α
  let f (j : ℕ) : Fq := (4190208 - ((16 * j + α.val : ℤ) : Fq)) * 7856641
  have b (j : ℕ) (hj : j ∈ range 523776) : both (f j) = 16 * j + α.val := by
    have := mem_range.1 hj
    refine both_eq (by omega) ?_
    simp only [f]
    generalize ((16 * j + α.val : ℤ) : Fq) = x
    linear_combination (4190208 - x) * sixteen
  refine (card_range 523776).symm.trans_le (card_le_card_of_injOn f (fun j hj => ?_) fun i hi j hj e => ?_)
  · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [top, b j (mem_coe.1 hj)]
    push_cast
    rw [ZMod.natCast_zmod_val, show (16 : ZMod 16) = 0 from rfl, zero_mul, zero_add]
  · have := (b i (mem_coe.1 hi)).symm.trans ((congrArg both e).trans (b j (mem_coe.1 hj)))
    omega
end ExactSeeds.Proof.Wide.Mix
