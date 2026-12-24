import Nunatak.Engine.Statement.Check
import Common.Tools.Given
/-! # Interpolation, roots and the distribution of a point

The values that a verifier takes at a point are those of Lagrange's interpolant, which Mathlib's `Lagrange.interpolate`
gives. Two distinct polynomials of degree at most `d` agree at no more than `d` elements, and a point drawn by `Coin` hits
a set of `d` elements with chance at most `d / (|E| - 2^16)`. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Polynomial Common
open scoped ENNReal

section Interp
variable {E : Type} [Field E]

theorem lag_eq (nd : ℕ → E) (a b k : ℕ) (z : E) : lag nd a b k z = (Lagrange.basis (Icc a b) nd k).eval z := by
  unfold lag Lagrange.basis
  rw [eval_prod]
  refine prod_congr rfl fun m _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_inv_mul]

/-- The value that a verifier takes at a point is that of the interpolant. -/
theorem takeAt_eq (nd : ℕ → E) (a b : ℕ) (g : ℕ → E) (z : E) :
    takeAt nd a b g z = (Lagrange.interpolate (Icc a b) nd g).eval z := by
  unfold takeAt
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, lag_eq, mul_comm]

theorem takeAt_congr (nd : ℕ → E) (a b : ℕ) {g g' : ℕ → E} (h : ∀ k ∈ Icc a b, g k = g' k) (z : E) :
    takeAt nd a b g z = takeAt nd a b g' z := by
  unfold takeAt; exact sum_congr rfl fun k hk => by rw [h k hk]

theorem takeAt_add (nd : ℕ → E) (a b : ℕ) (g g' : ℕ → E) (z : E) :
    takeAt nd a b g z + takeAt nd a b g' z = takeAt nd a b (fun k => g k + g' k) z := by
  unfold takeAt; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring

theorem interp_degree_lt (nd : ℕ → E) (a b : ℕ) (g : ℕ → E) (h : Set.InjOn nd (Icc a b)) :
    (Lagrange.interpolate (Icc a b) nd g).degree < (Icc a b).card :=
  Lagrange.degree_interpolate_lt _ h

theorem interp_natDegree_le (nd : ℕ → E) (a b : ℕ) (g : ℕ → E) (h : Set.InjOn nd (Icc a b)) :
    (Lagrange.interpolate (Icc a b) nd g).natDegree ≤ b - a := by
  have h1 := interp_degree_lt nd a b g h
  rw [Nat.card_Icc] at h1
  by_cases h0 : Lagrange.interpolate (Icc a b) nd g = 0
  · rw [h0]; simp
  · rw [degree_eq_natDegree h0] at h1
    have : (Lagrange.interpolate (Icc a b) nd g).natDegree < b + 1 - a := by exact_mod_cast h1
    omega

theorem takeAt_node (nd : ℕ → E) (a b : ℕ) (g : ℕ → E) (h : Set.InjOn nd (Icc a b)) {k : ℕ} (hk : k ∈ Icc a b) :
    takeAt nd a b g (nd k) = g k := by
  rw [takeAt_eq]; exact Lagrange.eval_interpolate_at_node g h hk

/-- A polynomial of degree at most `b - a` is its own interpolant through the nodes `a` to `b`. -/
theorem takeAt_poly (nd : ℕ → E) (a b : ℕ) (p : E[X]) (h : Set.InjOn nd (Icc a b)) (hp : p.natDegree ≤ b - a)
    (hab : a ≤ b) (z : E) : takeAt nd a b (fun k => p.eval (nd k)) z = p.eval z := by
  rw [takeAt_eq, ← Lagrange.eq_interpolate h]
  rw [Nat.card_Icc]
  refine lt_of_le_of_lt (degree_le_natDegree) ?_
  exact_mod_cast (show p.natDegree < b + 1 - a by omega)

/-- The interpolant takes the given values at the nodes. -/
theorem interp_eval_node (nd : ℕ → E) (a b : ℕ) (g : ℕ → E) (h : Set.InjOn nd (Icc a b)) {k : ℕ}
    (hk : k ∈ Icc a b) : (Lagrange.interpolate (Icc a b) nd g).eval (nd k) = g k :=
  Lagrange.eval_interpolate_at_node g h hk

/-- A node's weight in the value at a point that is no node of the level is not zero. -/
theorem lag_ne_zero (nd : ℕ → E) (a b k : ℕ) (z : E) (h : Set.InjOn nd (Icc a b)) (hk : k ∈ Icc a b)
    (hz : ∀ m ∈ Icc a b, z ≠ nd m) : lag nd a b k z ≠ 0 := by
  unfold lag
  rw [prod_ne_zero_iff]
  intro m hm
  rw [mem_erase] at hm
  refine div_ne_zero (sub_ne_zero.2 (hz m hm.2)) (sub_ne_zero.2 fun e => hm.1 ?_)
  exact (h hm.2 hk e.symm)

end Interp

section Roots
variable {E : Type} [Field E]

/-- Two distinct polynomials of degree at most `d` agree at no more than `d` elements. -/
theorem agree_encard_le (p q : E[X]) (hne : p ≠ q) (d : ℕ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    {z | p.eval z = q.eval z}.encard ≤ d := by
  have hr : p - q ≠ 0 := sub_ne_zero.2 hne
  have hs : {z | p.eval z = q.eval z} = ((p - q).roots.toFinset : Set E) := by
    ext z
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hr, IsRoot.def, eval_sub,
      sub_eq_zero]
  rw [hs, Set.encard_coe_eq_coe_finsetCard]
  have h1 : (p - q).roots.toFinset.card ≤ (p - q).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  have h2 : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq)
  exact_mod_cast h1.trans h2

end Roots

section Coin
variable {E : Type} [Field E] [Fintype E]

theorem card_nodes (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) :
    (univ.filter fun z => IsNode nd z).card = 2 ^ 16 := by
  have : (univ.filter fun z => IsNode nd z) = (range (2 ^ 16)).image nd := by
    ext z; simp [IsNode, eq_comm]
  rw [this, card_image_of_injOn]
  · simp
  · intro x hx y hy e; exact hnd (by simpa using hx) (by simpa using hy) e

/-- `Coin` gives each element that is no node the chance `1 / (|E| - 2^16)`, and a node none. -/
theorem coin_le (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) (hE : 2 ^ 16 < Fintype.card E) (z : E) :
    coin nd z ≤ 1 / (Fintype.card E - 2 ^ 16 : ℕ) := by
  have hc := card_nodes nd hnd
  have hfilt : (univ.filter fun z => ¬ IsNode nd z).card = Fintype.card E - 2 ^ 16 := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), hc, card_univ]
  have hmass : (unif E).toOuterMeasure {x | ¬ IsNode nd x} = ((Fintype.card E - 2 ^ 16 : ℕ) : ℝ≥0∞) / Fintype.card E := by
    rw [PMF.toOuterMeasure_apply_fintype]
    simp only [Set.indicator_apply, Set.mem_setOf_eq, PMF.uniformOfFintype_apply]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, hfilt, nsmul_eq_mul, div_eq_mul_inv]
  have hpos : (0 : ℝ≥0∞) < (Fintype.card E - 2 ^ 16 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hE
  have hne : (unif E).toOuterMeasure {x | ¬ IsNode nd x} ≠ 0 := by
    rw [hmass]; exact ENNReal.div_pos_iff.2 ⟨hpos.ne', ENNReal.natCast_ne_top _⟩ |>.ne'
  unfold coin
  rw [given_apply hne, hmass]
  have hE0 : (Fintype.card E : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hEt : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  by_cases hz : IsNode nd z
  · simp only [hz, not_true_eq_false, if_false, zero_mul]; exact zero_le
  · simp only [hz, not_false_eq_true, if_true]
    rw [PMF.uniformOfFintype_apply, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hEt)) (Or.inl (ENNReal.inv_ne_top.2 hE0)), inv_inv,
      ← mul_assoc, ENNReal.inv_mul_cancel hE0 hEt, one_mul, one_div]

/-- A point drawn by `Coin` falls in a set of at most `d` elements with chance at most `d / (|E| - 2^16)`. -/
theorem mean_coin_le (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) (hE : 2 ^ 16 < Fintype.card E) (S : Set E)
    (d : ℕ) (hS : S.encard ≤ d) : mean (coin nd) (fun z => ind (z ∈ S)) ≤ d / (Fintype.card E - 2 ^ 16 : ℕ) := by
  refine (mean_ind_mem_le _ (coin_le nd hnd hE) S d hS).trans (le_of_eq ?_)
  rw [one_div, div_eq_mul_inv]

/-- No point that `Coin` draws is a node. -/
theorem coin_not_node (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16))) (hE : 2 ^ 16 < Fintype.card E) {z : E}
    (hz : z ∈ (coin nd).support) : ¬ IsNode nd z := by
  by_contra c
  have := coin_le nd hnd hE z
  unfold coin at hz
  have hc := card_nodes nd hnd
  have hne : (unif E).toOuterMeasure {x | ¬ IsNode nd x} ≠ 0 := by
    rw [event_ne_zero_iff]
    obtain ⟨y, hy⟩ : ∃ y, ¬ IsNode nd y := by
      by_contra h; push_neg at h
      have : (univ.filter fun z => IsNode nd z) = univ := by ext; simp [h]
      rw [this, card_univ] at hc; omega
    exact ⟨y, hy, by simp [PMF.mem_support_iff]⟩
  exact given_passes hne hz c

end Coin
end Nunatak.Engine.Check
