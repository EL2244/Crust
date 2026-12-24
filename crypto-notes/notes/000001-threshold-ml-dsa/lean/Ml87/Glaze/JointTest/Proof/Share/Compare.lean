import Ml87.Glaze.JointTest.Proof.Share.Lists
-- A copy of `JointTest.Proof.Share.Compare`, cut to what is used here, with no constant changed. It reads a changed constant through its imports.
/-! # The moments beside their main part -/
noncomputable section
namespace JointTest.Share
open Finset Classical Polynomial

/-- `x` bounds `Λ p`, and so on for each product with cumulants of orders that add up to at most `2 N`. -/
def good : ℕ → ℕ → List ℤ → ℚ → Bool
  | 0, _, p, x => decide (|lam p| ≤ x)
  | f + 1, N, p, x => decide (|lam p| ≤ x) &&
      (List.range N).all fun j => good f (N - 1 - j) (pmul p (cum (2 * j + 2))) (x * omega (2 * j + 2))
theorem good_start : good 10 10 [1] 1 = true := by decide +kernel
theorem good_base {f N p x} (h : good f N p x = true) : |Λ (poly p)| ≤ x := by
  have : |lam p| ≤ x := by
    cases f with
    | zero => exact of_decide_eq_true h
    | succ f => exact of_decide_eq_true (Bool.and_eq_true_iff.1 h).1
  rw [Λ_poly]; exact_mod_cast this
theorem odd_zero : ∀ j < 10, cum (2 * j + 1) = [] ∧ omega (2 * j + 1) = 0 := by decide +kernel

theorem size_sub {α β : Deg} (h : β ≤ α) : size (α - β) + size β = size α := by
  rw [size, size, size, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have a := (h i).1; have b := (h i).2
  simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
  omega
theorem size_eq_zero {α : Deg} (h : size α = 0) : α = 0 := funext fun i => by
  have := (sum_eq_zero_iff.1 h) i (mem_univ i)
  exact Prod.ext (by simp only [Pi.zero_apply, Prod.fst_zero]; omega) (by simp only [Pi.zero_apply, Prod.snd_zero]; omega)
theorem Level.res {β : Deg} (h : Level β) (l) : Res l β := by simp [Res, skew, h _]

theorem block_step {P z} (h : IsExp (block P) z) {α} (le : size α ≤ 20) (q : ℝ[X]) : size α * Λ (q * z α) =
    ∑ β ∈ Iic α, if P β then size β / fact β * Λ (q * poly (cum (size β)) * z (α - β)) else 0 := by
  have e : (size α : ℝ) * Λ (q * z α) = Λ (q * ((size α : ℝ[X]) * z α)) := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_C_mul, C_eq_natCast, mul_left_comm]
  rw [e, h.2 α le, conv, mul_sum, map_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [block]
  split_ifs
  · rw [← smul_eq_mul (_ / _ : ℝ), ← map_smul, smul_eq_C_mul, smul_eq_C_mul, div_eq_mul_inv, C_mul, C_eq_natCast]
    exact congrArg Λ (by ring)
  · simp
theorem cap_step {P A} (h : IsExp (cap P) A) {α} (le : size α ≤ 20) : size α * A α =
    ∑ β ∈ Iic α, if P β then size β / fact β * (omega (size β) * A (α - β)) else 0 := by
  rw [h.2 α le, conv]
  refine sum_congr rfl fun β _ => ?_
  rw [cap]
  split_ifs
  · ring
  · simp

theorem compare_from {l z z₀ A A₀} (hz : IsExp (block (Res l)) z) (hz₀ : IsExp (block Level) z₀) (hA : IsExp (cap (Res l)) A)
    (hA₀ : IsExp (cap Level) A₀) (f : ℕ) : ∀ N p x, good f N p x = true → N ≤ f → N ≤ 10 → ∀ α, size α ≤ 2 * N →
      |Λ (poly p * z α)| ≤ x * A α ∧ |Λ (poly p * z α) - Λ (poly p * z₀ α)| ≤ x * (A α - A₀ α) := by
  have base {f N p x} (g : good f N p x = true) {α} (e : size α = 0) :
      |Λ (poly p * z α)| ≤ x * A α ∧ |Λ (poly p * z α) - Λ (poly p * z₀ α)| ≤ x * (A α - A₀ α) := by
    rw [size_eq_zero e, hz.1, hz₀.1, hA.1, hA₀.1]
    simpa using good_base g
  induction f with
  | zero => exact fun N p x g _ _ α _ => base g (by omega)
  | succ f ih =>
    intro N p x g nf n10 α le
    by_cases e : size α = 0
    · exact base g e
    have pos : (0 : ℝ) < size α := by positivity
    have next (β) (hβ : β ∈ Iic α) :
        |size β / fact β * Λ (poly p * poly (cum (size β)) * z (α - β))| ≤ x * (size β / fact β * (omega (size β) * A (α - β))) ∧
        |size β / fact β * Λ (poly p * poly (cum (size β)) * z (α - β)) - size β / fact β * Λ (poly p * poly (cum (size β)) * z₀ (α - β))| ≤
          x * (size β / fact β * (omega (size β) * A (α - β)) - size β / fact β * (omega (size β) * A₀ (α - β))) := by
      have s := size_sub (mem_Iic.1 hβ)
      obtain ⟨j, h | h⟩ := (size β).even_or_odd'
      · cases j with
        | zero => simp [h]
        | succ j =>
          have h' : size β = 2 * j + 2 := by omega
          obtain ⟨a, b⟩ := ih _ _ _ (List.all_eq_true.1 (Bool.and_eq_true_iff.1 g).2 j (List.mem_range.2 (by omega))) (by omega) (by omega)
            (α - β) (by omega)
          rw [poly_pmul, ← h'] at a b
          push_cast at a b
          have c : (0 : ℝ) ≤ size β / fact β := by positivity
          rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg c]
          exact ⟨(mul_le_mul_of_nonneg_left a c).trans_eq (by ring), (mul_le_mul_of_nonneg_left b c).trans_eq (by ring)⟩
      · obtain ⟨a, b⟩ := odd_zero j (by omega)
        rw [h, a, b]
        simp
    have l20 : size α ≤ 20 := by omega
    constructor
    · refine le_of_mul_le_mul_left ?_ pos
      rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, block_step hz l20, mul_left_comm, cap_step hA l20, mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun β hβ => ?_)
      split_ifs
      · exact (next β hβ).1
      · simp
    · refine le_of_mul_le_mul_left ?_ pos
      rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, mul_sub, block_step hz l20, block_step hz₀ l20, mul_left_comm, mul_sub (size α : ℝ),
        cap_step hA l20, cap_step hA₀ l20, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun β hβ => ?_)
      by_cases v : Level β
      · simp only [if_pos v, if_pos (v.res l)]
        exact (next β hβ).2
      · simp only [if_neg v, sub_zero]
        split_ifs
        · exact (next β hβ).1
        · simp

theorem compare : Compare := fun _ _ _ _ _ hz hz₀ hA hA₀ α le => by
  simpa [poly_one] using (compare_from hz hz₀ hA hA₀ 10 10 [1] 1 good_start le_rfl le_rfl α le).2

end JointTest.Share
