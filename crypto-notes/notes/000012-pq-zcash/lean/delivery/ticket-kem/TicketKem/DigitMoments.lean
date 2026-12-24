import TicketKem.PackUniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Steps (i) and (ii) of Lemma 4: moment generating functions of digits and remainders. -/
open Finset BigOperators FiniteLaw

namespace TicketKem

theorem sum_range_double (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n * 2), f i = ∑ i ∈ range n, (f i + f (n + i)) := by
  rw [mul_two, Finset.sum_range_add, Finset.sum_add_distrib]

theorem mgf_range (b : ℕ) (t : ℝ) :
    ∑ i ∈ range (2 ^ b), Real.exp (t * (i - (2 ^ b - 1) / 2))
      ≤ 2 ^ b * Real.exp (t ^ 2 * (((2 : ℝ) ^ b) ^ 2 - 1) / 24) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ 2 b, sum_range_double]
    have e : ∀ i : ℕ, Real.exp (t * (i - (2 ^ (b + 1) - 1) / 2))
        + Real.exp (t * ((2 ^ b + i : ℕ) - (2 ^ (b + 1) - 1) / 2))
        = Real.exp (t * (i - (2 ^ b - 1) / 2)) * (2 * Real.cosh (t * 2 ^ b / 2)) := fun i => by
      rw [Real.cosh_eq, mul_div_cancel₀ _ (two_ne_zero), mul_add, ← Real.exp_add, ← Real.exp_add,
        add_comm]
      push_cast
      congr 2 <;> ring
    simp only [e, ← Finset.sum_mul]
    calc _ ≤ (2 ^ b * Real.exp (t ^ 2 * (((2 : ℝ) ^ b) ^ 2 - 1) / 24))
          * (2 * Real.exp ((t * 2 ^ b / 2) ^ 2 / 2)) := by
          have := Real.cosh_le_exp_half_sq (t * 2 ^ b / 2)
          have := Real.cosh_pos (t * 2 ^ b / 2)
          gcongr
      _ = _ := by
          rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_succ]
          congr 2; ring

/-- A centred uniform on B = 2^b points is subgaussian with proxy (B^2-1)/12. -/
theorem mgf_unif (b : ℕ) (t : ℝ) :
    𝔼 a : Fin (2 ^ b), Real.exp (t * ((a : ℕ) - (2 ^ b - 1) / 2))
      ≤ Real.exp (t ^ 2 * (((2 : ℝ) ^ b) ^ 2 - 1) / 24) := by
  rw [expect_eq, Fin.sum_univ_eq_sum_range (fun i => Real.exp (t * (i - (2 ^ b - 1) / 2))),
    Fintype.card_fin, div_le_iff₀' (by positivity)]
  exact_mod_cast mgf_range b t

/-- A linear form, with fixed coefficients, in centred values on power-of-two grids. -/
noncomputable def form {J : Type*} [Fintype J] (b : J → ℕ) (c : J → ℝ) (a : (j : J) → Fin (2 ^ b j)) : ℝ :=
  ∑ j, c j * ((a j : ℕ) - (2 ^ b j - 1) / 2)

theorem mgf_form {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J] {b : J → ℕ}
    {f : Ω → (j : J) → Fin (2 ^ b j)} (hf : IsUnif f) (c : J → ℝ) (θ : ℝ) :
    𝔼 ω, Real.exp (θ * form b c (f ω)) ≤ Real.exp (θ ^ 2 * ∑ j, c j ^ 2 * (((2 : ℝ) ^ b j) ^ 2 - 1) / 24) := by
  simp only [form, Finset.mul_sum, Real.exp_sum, ← mul_assoc]
  rw [hf.expect_prod fun j a => Real.exp (θ * c j * ((a : ℕ) - (2 ^ b j - 1) / 2))]
  refine Finset.prod_le_prod₀ (fun j _ => Finset.expect_nonneg fun a _ => by positivity) fun j _ => ?_
  exact (mgf_unif _ _).trans (le_of_eq (by congr 1; ring))

open Classical in
/-- **Step (ii).** For all tickets and every path of the tree, and for coefficients fixed by the keys. -/
theorem pack_mgf {L : ℕ} {G : ℕ → Type*} [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]
    (u : ℕ → G 0) (step : ∀ j, G j → G j → G (j + 1)) (path : ℕ → ℕ)
    {P : Fin (L + 1) → Type*} [∀ j, Fintype (P j)] (b : (Σ j, P j) → ℕ)
    (e : ∀ j : Fin (L + 1), G j → (a : P j) → Fin (2 ^ b ⟨j, a⟩)) (he : ∀ j, Function.Bijective (e j))
    (c : (Σ j, P j) → ℝ) (θ : ℝ) :
    𝔼 z : (i : Fin (L + 1)) → G i,
        Real.exp (θ * form b c fun v => e v.1 (pack u step z v.1 v.1.2 (path v.1) + z v.1) v.2)
      ≤ Real.exp (θ ^ 2 * ∑ v, c v ^ 2 * (((2 : ℝ) ^ b v) ^ 2 - 1) / 24) :=
  mgf_form ((pack_uniform u step path e he).comp (IsUnif.of_bijective
    (Equiv.piCurry fun j (a : P j) => Fin (2 ^ b ⟨j, a⟩)).symm.bijective)) c θ

#print axioms mgf_unif
#print axioms pack_mgf
end TicketKem
