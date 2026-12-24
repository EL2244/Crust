import Quantum.Proof.RangePlan
/-! # Interpolation at the nodes 0 and 1 / r i -/
noncomputable section
namespace Quantum.Range.Poly
open Polynomial Finset

/-- One minus a product of numbers 1 - a j is at most the sum of the a j. -/
theorem one_sub_prod_le (s : Finset ℕ) (a : ℕ → ℝ) (h : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1) :
    0 ≤ 1 - ∏ j ∈ s, (1 - a j) ∧ 1 - ∏ j ∈ s, (1 - a j) ≤ ∑ j ∈ s, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hs := ih fun j hj => h j (mem_insert_of_mem hj)
    have ha := h k (mem_insert_self _ _)
    have hp : 0 ≤ ∏ j ∈ s, (1 - a j) := prod_nonneg fun j hj => by linarith [(h j (mem_insert_of_mem hj)).2]
    rw [prod_insert hk, sum_insert hk]
    constructor <;> nlinarith [hs.1, hs.2, ha.1, ha.2]

/-- The nodes. -/
def node (r : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else 1 / r i

theorem gap_le (p : ℝ[X]) (d : ℕ) (r : ℕ → ℝ) (x : ℝ) (hp : p.natDegree ≤ d)
    (hr : ∀ i ∈ Icc 1 d, 0 < r i) (hne : ∀ i ∈ Icc 1 d, ∀ j ∈ Icc 1 d, i ≠ j → r i ≠ r j)
    (h0 : p.eval 0 ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i ∈ Icc 1 d, p.eval (1 / r i) ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hxr : ∀ i ∈ Icc 1 d, x * r i ≤ 1)
    (hα : ∀ i ∈ Icc 1 d, ∏ j ∈ (Icc 1 d).erase i, r i / |r j - r i| ≤ 2) :
    |p.eval x - p.eval 0| ≤ 3 / 2 * x * ∑ i ∈ Icc 1 d, r i := by
  have hs0 : (0 : ℕ) ∉ Icc 1 d := by simp
  set s := insert 0 (Icc 1 d) with hs
  have nd : ∀ i ∈ Icc 1 d, node r i = 1 / r i := fun i hi => if_neg (by have := (mem_Icc.1 hi).1; omega)
  have n0 : node r 0 = 0 := if_pos rfl
  have inj : Set.InjOn (node r) s := by
    intro i hi j hj e
    rcases mem_insert.1 (mem_coe.1 hi) with rfl | hi <;> rcases mem_insert.1 (mem_coe.1 hj) with rfl | hj
    · rfl
    · rw [n0, nd j hj] at e; exact absurd e.symm (one_div_pos.2 (hr j hj)).ne'
    · rw [n0, nd i hi] at e; exact absurd e (one_div_pos.2 (hr i hi)).ne'
    · by_contra hij
      rw [nd i hi, nd j hj, one_div, one_div, inv_inj] at e
      exact hne i hi j hj hij e
  have card : s.card = d + 1 := by rw [hs, card_insert_of_notMem hs0]; simp
  have deg : p.degree < s.card := by
    rw [card]; exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  have e1 : p.eval x = ∑ i ∈ s, p.eval (node r i) * (Lagrange.basis s (node r) i).eval x := by
    conv_lhs => rw [Lagrange.eq_interpolate inj deg]
    simp [Lagrange.interpolate_apply, eval_finsetSum]
  have e2 : ∑ i ∈ s, (Lagrange.basis s (node r) i).eval x = 1 := by
    rw [← eval_finsetSum, Lagrange.sum_basis inj ⟨0, mem_insert_self _ _⟩, eval_one]
  have ev : ∀ i, (Lagrange.basis s (node r) i).eval x = ∏ j ∈ s.erase i, (node r i - node r j)⁻¹ * (x - node r j) := by
    intro i; simp [Lagrange.basis, eval_prod, Lagrange.basisDivisor]
  set L := fun i => (Lagrange.basis s (node r) i).eval x with hL
  have L0 : L 0 = ∏ j ∈ Icc 1 d, (1 - x * r j) := by
    simp only [hL]; rw [ev, hs, erase_insert hs0]
    refine prod_congr rfl fun j hj => ?_
    have := (hr j hj).ne'
    rw [n0, nd j hj]; field_simp; ring
  have b0 := one_sub_prod_le (Icc 1 d) (fun j => x * r j) fun j hj => ⟨mul_nonneg hx (hr j hj).le, hxr j hj⟩
  have Li : ∀ i ∈ Icc 1 d, |L i| ≤ 2 * (x * r i) := by
    intro i hi
    have i0 : (0 : ℕ) ≠ i := by have := (mem_Icc.1 hi).1; omega
    have hi' := hr i hi
    simp only [hL]
    rw [ev, hs, erase_insert_of_ne i0, prod_insert (fun h => hs0 (mem_of_mem_erase h)), abs_mul, abs_prod, n0, nd i hi]
    have a1 : |(1 / r i - 0)⁻¹ * (x - 0)| = x * r i := by
      rw [sub_zero, sub_zero, one_div, inv_inv, abs_of_nonneg (by positivity), mul_comm]
    rw [a1, mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_) (hα i hi))
      (by positivity)
    have hj' := mem_of_mem_erase hj
    have rj := hr j hj'
    have ne : r j - r i ≠ 0 := sub_ne_zero.2 (hne j hj' i hi (ne_of_mem_erase hj))
    have t : (1 / r i - 1 / r j)⁻¹ * (x - 1 / r j) = r i / (r j - r i) * (x * r j - 1) := by field_simp
    rw [nd j hj', t, abs_mul, abs_div, abs_of_pos hi']
    refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [mul_nonneg hx rj.le]
    · linarith [hxr j hj']
  have e3 : p.eval x - p.eval 0 = (p.eval 0 - 1 / 2) * (L 0 - 1) + ∑ i ∈ Icc 1 d, (p.eval (1 / r i) - 1 / 2) * L i := by
    rw [hs, sum_insert hs0] at e1 e2
    rw [sum_congr rfl fun i hi => by rw [nd i hi], n0] at e1
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    simp only [hL, hs] at *
    linarith
  have c0 : |(p.eval 0 - 1 / 2) * (L 0 - 1)| ≤ 1 / 2 * ∑ j ∈ Icc 1 d, x * r j := by
    rw [abs_mul]
    refine mul_le_mul (abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_sub_comm, L0, abs_of_nonneg b0.1]; exact b0.2
  have c1 : |∑ i ∈ Icc 1 d, (p.eval (1 / r i) - 1 / 2) * L i| ≤ ∑ j ∈ Icc 1 d, x * r j := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    have := mul_le_mul (abs_le.2 ⟨by linarith [(hv i hi).1], by linarith [(hv i hi).2]⟩ :
      |p.eval (1 / r i) - 1 / 2| ≤ 1 / 2) (Li i hi) (abs_nonneg _) (by norm_num)
    linarith
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  rw [← mul_sum] at c0 c1
  linarith
end Quantum.Range.Poly
