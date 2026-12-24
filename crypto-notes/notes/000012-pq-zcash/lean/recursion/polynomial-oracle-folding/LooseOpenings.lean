import Mathlib
/-! Loose openings bind (loose_opening_binds); identity step (identity_step) and error accounting (error_accounting). -/
open Finset
namespace LooseOpeningBinding
section BindingViews
variable {R S V n : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup V] [Module S V]

/-- reduction modulo p, entry by entry -/
def red (S : Type*) [CommRing S] [Algebra R S] (x : n → R) : n → S := fun i => algebraMap R S (x i)

/-- (z, c) is a loose opening of U with view s: z is short, c is a unit of S that stretches by at most 2T,
A z = c U, and s = z / c in S -/
structure Loose (A : (n → S) →ₗ[S] V) (U : V) (N : (n → R) → ℝ) (T bz : ℝ) (z : n → R) (c : R)
    (s : n → S) : Prop where
  short : N z ≤ 2 * bz
  unit : IsUnit (algebraMap R S c)
  stretch : ∀ x, N (c • x) ≤ 2 * T * N x
  opens : A (red S z) = algebraMap R S c • U
  view : algebraMap R S c • s = red S z

/-- Lemma 1. S = R_p, A any S-linear map, N any function with the triangle inequality for differences.
If the views differ, c' z - c z' is nonzero in S, lies in the kernel and has norm at most 8 T bz. -/
theorem loose_opening_binds {A : (n → S) →ₗ[S] V} {U : V} {N : (n → R) → ℝ} {T bz : ℝ} (hT : 0 ≤ T)
    (hN : ∀ x y, N (x - y) ≤ N x + N y) {z z' : n → R} {c c' : R} {s s' : n → S}
    (h : Loose A U N T bz z c s) (h' : Loose A U N T bz z' c' s') (hs : s ≠ s') :
    red S (c' • z - c • z') ≠ 0 ∧ A (red S (c' • z - c • z')) = 0 ∧ N (c' • z - c • z') ≤ 8 * T * bz := by
  have e : red S (c' • z - c • z') = algebraMap R S c' • red S z - algebraMap R S c • red S z' := by
    ext i; simp [red, Algebra.smul_def]
  refine ⟨fun h0 => hs ?_, ?_, ?_⟩
  · rw [e, ← h.view, ← h'.view, smul_comm, ← smul_sub, ← smul_sub, h.unit.smul_eq_zero,
      h'.unit.smul_eq_zero] at h0
    exact sub_eq_zero.1 h0
  · rw [e, map_sub, map_smul, map_smul, h.opens, h'.opens, smul_comm, sub_self]
  · have h1 := hN (c' • z) (c • z')
    have h2 := h'.stretch z
    have h3 := h.stretch z'
    have h4 := mul_le_mul_of_nonneg_left h.short hT
    have h5 := mul_le_mul_of_nonneg_left h'.short hT
    nlinarith

/-- a view opens the commitment -/
theorem Loose.view_opens {A : (n → S) →ₗ[S] V} {U : V} {N : (n → R) → ℝ} {T bz : ℝ} {z : n → R} {c : R}
    {s : n → S} (h : Loose A U N T bz z c s) : A s = U := by
  have := h.opens
  rw [← h.view, map_smul] at this
  exact h.unit.smul_left_cancel.1 this

/-- The hypotheses hold together, and the bound is met with equality. Over Z modulo 101, under the zero key,
(1, 1) and (-1, 1) are loose openings with views 1 and -1, at T = bz = 1/2; the kernel vector has size 2. -/
example : let N : (Unit → ℤ) → ℝ := fun x => |(x () : ℝ)|
    Loose (S := ZMod 101) (0 : _ →ₗ[_] ZMod 101) 0 N (1/2) (1/2) 1 1 1 ∧
    Loose (S := ZMod 101) (0 : _ →ₗ[_] ZMod 101) 0 N (1/2) (1/2) (-1) 1 (-1) ∧
    N ((1 : ℤ) • 1 - (1 : ℤ) • (-1)) = 8 * (1/2) * (1/2) := by
  refine ⟨⟨by simp, by simp, by simp, by simp, by ext; simp [red]⟩,
    ⟨by simp, by simp, by simp, by simp, by ext; simp [red]⟩, by norm_num⟩

/-- The key x ↦ x₀ + 3 x₁ modulo 101, and the sum of absolute values. -/
def key3 : (Fin 2 → ZMod 101) →ₗ[ZMod 101] ZMod 101 := LinearMap.proj 0 + (3 : ZMod 101) • LinearMap.proj 1
def size1 (x : Fin 2 → ℤ) : ℝ := |(x 0 : ℝ)| + |(x 1 : ℝ)|

/-- All hypotheses of Lemma 1 under a nonzero key and two multipliers: ((2, 1), 1) and ((1, 3), 2) are loose openings
of 5 with views (2, 1) and (1/2, 3/2), at T = 1 and bz = 2. -/
theorem loose_instance : (0 : ℝ) ≤ 1 ∧ (∀ x y, size1 (x - y) ≤ size1 x + size1 y) ∧
    Loose key3 5 size1 1 2 ![2, 1] 1 ![2, 1] ∧ Loose key3 5 size1 1 2 ![1, 3] 2 ![51, 52] ∧
    (![2, 1] : Fin 2 → ZMod 101) ≠ ![51, 52] := by
  have st : ∀ c : ℤ, |(c : ℝ)| ≤ 2 → ∀ x, size1 (c • x) ≤ 2 * 1 * size1 x := fun c h x => by
    simp only [size1, Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, ← mul_add, mul_one]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine ⟨zero_le_one, fun x y => ?_, ⟨by norm_num [size1], by simp, st _ (by norm_num), by decide, by decide⟩,
    ⟨by norm_num [size1], IsUnit.of_mul_eq_one 51 (by decide), st _ (by norm_num), by decide, by decide⟩, by decide⟩
  have := abs_sub (x 0 : ℝ) (y 0)
  have := abs_sub (x 1 : ℝ) (y 1)
  simp only [size1, Pi.sub_apply, Int.cast_sub]
  linarith
end BindingViews

section IdentityClaims
variable {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F] {m : ℕ}

/-- univariate evaluation claim on a content vector -/
def ev (v : Fin m → F) (x : F) : F := ∑ k, v k * x ^ (k : ℕ)

lemma roots_le (v : Fin m → F) (hv : v ≠ 0) (E : Finset F) :
    #{x ∈ E | ev v x = 0} ≤ m - 1 := by
  set P : Polynomial F := ∑ k : Fin m, Polynomial.C (v k) * Polynomial.X ^ (k : ℕ) with hP
  have hc : ∀ k : Fin m, P.coeff k = v k := by
    intro k
    simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [sum_eq_single k] <;> simp +contextual [Fin.ext_iff, eq_comm]
  have hP0 : P ≠ 0 := by
    intro h; apply hv; ext k; rw [← hc, h]; simp
  have hdeg : P.natDegree ≤ m - 1 := by
    have := Polynomial.degree_sum_fin_lt v
    rw [← hP, ← Polynomial.natDegree_lt_iff_degree_lt hP0] at this
    omega
  refine le_trans (card_le_card (t := P.roots.toFinset) ?_)
    ((Multiset.toFinset_card_le _).trans (P.card_roots'.trans hdeg))
  intro x hx
  have hx2 : ∑ k, v k * x ^ (k : ℕ) = 0 := (mem_filter.mp hx).2
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
  simp [hP, Polynomial.eval_finsetSum, hx2]

/-- Identity step: one false fresh oracle passes all identity claims for at most m-1 points. -/
theorem identity_step {I J : Type*} [Fintype I] [Fintype J] (U' : I → Fin m → F) (a : I → J → F)
    (w : J → Fin m → F) (hbad : ¬ ∀ i, U' i = ∑ j, a i j • w j) (E : Finset F) :
    #{x ∈ E | ∀ i, ev (U' i - ∑ j, a i j • w j) x = 0} ≤ m - 1 := by
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  refine le_trans (card_le_card ?_) (roots_le _ (sub_ne_zero.mpr hi) E)
  intro x hx; simp only [mem_filter] at *; exact ⟨hx.1, hx.2 i⟩

/-- Error accounting. ω = run of the underlying reduction (weights μ), fixing contents w, coefficients a and the
fresh oracles U'; bad ω U = "accept, its claims true, output relation true on carried contents U, input relation false".
η uniform on E, independent. Then the error of the normal form is at most eps + (m-1)/|E|. -/
theorem error_accounting {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (U' : Ω → I → Fin m → F) (a : Ω → I → J → F) (w : Ω → J → Fin m → F)
    (bad : Ω → (I → Fin m → F) → Prop) [∀ ω U, Decidable (bad ω U)] (E : Finset F) (hE : E.Nonempty)
    (eps : ℝ) (heps : ∑ ω, (if bad ω (fun i => ∑ j, a ω i j • w ω j) then μ ω else 0) ≤ eps) :
    ∑ ω, μ ω * ((#{x ∈ E | bad ω (U' ω) ∧ ∀ i, ev (U' ω i - ∑ j, a ω i j • w ω j) x = 0} : ℝ) / #E)
      ≤ eps + ((m - 1 : ℕ) : ℝ) / #E := by
  have hE' : (0 : ℝ) < #E := by exact_mod_cast hE.card_pos
  have h0 : (0:ℝ) ≤ ((m - 1 : ℕ) : ℝ) / #E := by positivity
  calc _ ≤ ∑ ω, ((if bad ω (fun i => ∑ j, a ω i j • w ω j) then μ ω else 0)
            + μ ω * (((m - 1 : ℕ) : ℝ) / #E)) := by
        refine sum_le_sum fun ω _ => ?_
        have hm := mul_nonneg (hμ ω) h0
        by_cases hU : ∀ i, U' ω i = ∑ j, a ω i j • w ω j
        · rw [← funext hU]
          by_cases hb : bad ω (U' ω)
          · rw [if_pos hb]
            refine le_add_of_le_of_nonneg (mul_le_of_le_one_right (hμ ω) ?_) hm
            rw [div_le_one hE']; exact_mod_cast card_filter_le _ _
          · simp [hb, hm]
        · refine le_add_of_nonneg_of_le (by split_ifs; exacts [hμ ω, le_rfl]) ?_
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hE'.le) (hμ ω)
          refine Nat.cast_le.mpr (le_trans (card_le_card ?_) (identity_step _ _ _ hU E))
          intro x hx; simp only [mem_filter] at *; exact ⟨hx.1, hx.2.2⟩
    _ ≤ _ := by rw [sum_add_distrib, ← sum_mul, hμ1, one_mul]; linarith
end IdentityClaims
end LooseOpeningBinding
#print axioms LooseOpeningBinding.loose_opening_binds
#print axioms LooseOpeningBinding.loose_instance
#print axioms LooseOpeningBinding.identity_step
#print axioms LooseOpeningBinding.error_accounting
