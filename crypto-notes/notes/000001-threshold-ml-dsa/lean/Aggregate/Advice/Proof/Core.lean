import Aggregate.Advice.Statement
/-! The core: for each fixed advice string the blocks are independent, and a sum over all strings pays for the choice. -/
noncomputable section
namespace Aggregate.Advice.Proof
open Classical Common Finset Real
open scoped BigOperators
variable {ι C A : Type} {V : C → Type}

theorem mix_mix (D : C → Prop) (O O' O'' : Table V) : mix D (mix D O O') O'' = mix D O O'' := by
  funext c; by_cases h : D c <;> simp [mix, h]
theorem mix_swap (D : C → Prop) (O O' : Table V) : mix D (mix D O O') (mix D O' O) = O := by
  funext c; by_cases h : D c <;> simp [mix, h]
theorem mix_comm (D E : C → Prop) (O O' O'' : Table V) :
    mix D (mix E O O') O'' = mix E (mix D O O'') (mix D O' O'') := by
  funext c; by_cases h : D c <;> by_cases h' : E c <;> simp [mix, h, h']
/-- Two tables exchange their values on the cells of a block. -/
def exchange (D : C → Prop) : Equiv.Perm (Table V × Table V) where
  toFun z := (mix D z.1 z.2, mix D z.2 z.1)
  invFun z := (mix D z.1 z.2, mix D z.2 z.1)
  left_inv z := by simp [mix_swap]
  right_inv z := by simp [mix_swap]

variable [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)]
/-- A uniform table with one block drawn again is uniform. -/
theorem expect_mix (D : C → Prop) (h : Table V → ℝ) : 𝔼 O, 𝔼 O', h (mix D O O') = 𝔼 O, h O := by
  have e1 := expect_product' (univ : Finset (Table V)) (univ : Finset (Table V)) fun O O' => h (mix D O O')
  have e2 := expect_product' (univ : Finset (Table V)) (univ : Finset (Table V)) fun O _ => h O
  simp only [univ_product_univ, Fintype.expect_const] at e1 e2
  rw [← e1, ← e2]
  exact Fintype.expect_equiv (exchange D) _ _ fun _ => rfl

/-- Factors that ignore each other's blocks, each of mean at most 1 over its own block, have a product of mean at most 1. -/
theorem expect_prod_le (D : ι → C → Prop) (g : ι → Table V → ℝ) (h0 : ∀ i O, 0 ≤ g i O)
    (hD : ∀ i j, i ≠ j → ∀ O O', g i (mix (D j) O O') = g i O) (h1 : ∀ i O, 𝔼 O', g i (mix (D i) O O') ≤ 1)
    (s : Finset ι) : 𝔼 O, ∏ i ∈ s, g i O ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    refine le_trans ?_ ih
    rw [← expect_mix (D i)]
    refine expect_le_expect fun O _ => ?_
    have : ∀ O', ∏ j ∈ insert i s, g j (mix (D i) O O') = g i (mix (D i) O O') * ∏ j ∈ s, g j O := fun O' => by
      rw [prod_insert hi, prod_congr rfl fun j hj => hD j i (fun e => hi (e ▸ hj)) O O']
    simp only [this, ← expect_mul]
    exact mul_le_of_le_one_left (prod_nonneg fun j _ => h0 j O) (h1 i O)

theorem exp_le {φ : ℝ} (h : φ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : exp (t * φ) ≤ 1 + (exp t - 1) * φ := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.2 h.2) h.1 (sub_add_cancel 1 φ)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at this
  rw [mul_comm t]; linarith

variable [Fintype ι] [Fintype A]
theorem blocks : Blocks ι C A V := by
  intro f D Φ t h01 hD
  set k := exp t - 1
  let ε : ι → A → Table V → ℝ := fun i a O => 𝔼 O', Φ i a (mix (D i) O O')
  let g : A → ι → Table V → ℝ := fun a i O => exp (t * Φ i a O - k * ε i a O)
  have hg : ∀ a, 𝔼 O, ∏ i, g a i O ≤ 1 := fun a => by
    refine expect_prod_le D (g a) (fun _ _ => (exp_pos _).le) (fun i j hij O O' => ?_) (fun i O => ?_) univ
    · simp only [g, ε, mix_comm (D i) (D j), hD i j hij]
    · simp only [g, ε, mix_mix, exp_sub, ← expect_div]
      rw [div_le_one (exp_pos _)]
      refine le_trans (expect_le_expect fun O' _ => exp_le (h01 i a _) t) ?_
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, add_comm]
      exact add_one_le_exp _
  have hN : (0 : ℝ) < Fintype.card A := by
    have : Nonempty A := ⟨f (Classical.arbitrary _)⟩
    exact_mod_cast Fintype.card_pos
  have key : ∀ O, ∑ i, (t * Φ i (f O) O - k * ε i (f O) O) ≤
      log (Fintype.card A) - 1 + (∑ a, ∏ i, g a i O) / Fintype.card A := fun O => by
    have h1 := add_one_le_exp (∑ i, (t * Φ i (f O) O - k * ε i (f O) O) - log (Fintype.card A))
    rw [exp_sub, exp_log hN, exp_sum] at h1
    have h2 : ∏ i, g (f O) i O ≤ ∑ a, ∏ i, g a i O :=
      single_le_sum (f := fun a => ∏ i, g a i O) (fun a _ => prod_nonneg fun _ _ => (exp_pos _).le) (mem_univ _)
    have h3 := div_le_div_of_nonneg_right h2 hN.le
    simp only [g] at h3 ⊢
    linarith
  have h := expect_le_expect (s := univ) fun O _ => key O
  rw [expect_add_distrib, Fintype.expect_const, ← expect_div] at h
  have h4 : (𝔼 O, ∑ a, ∏ i, g a i O) / Fintype.card A ≤ 1 := by
    rw [div_le_one hN, expect_sum_comm]
    simpa using sum_le_sum (s := univ) fun a _ => hg a
  simp only [sum_sub_distrib, ← mul_sum, expect_sub_distrib, ← mul_expect, ε, ← expect_sum_comm] at h
  linarith

theorem product : Product C A V := fun f Φ t h => by
  simpa [mix] using blocks (ι := C) f (fun i c => c = i) (fun i a O => Φ i a (O i)) t (fun i a O => h i a _)
    fun i j hij a O O' => by simp [mix, hij]
end Aggregate.Advice.Proof
