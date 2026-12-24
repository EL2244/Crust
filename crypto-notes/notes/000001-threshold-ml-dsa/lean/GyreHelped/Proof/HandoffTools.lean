import GyreHelped.Statement.Handoff
/-! # Tools for the packed hand-off

General facts that the proofs of the hand-off use: polynomials from coefficient vectors, interpolation through any
distinct points, the Lagrange weights of a set of senders, and three facts on uniform draws (a shift that a bijection
realises keeps the law, two laws that are flat on one set agree, and an affine map of a uniform draw is flat on its
image). -/
noncomputable section
namespace GyreHelped.Handoff
open Classical Finset Function Common
open scoped BigOperators ENNReal Polynomial

/-- The modulus `q` is prime, so `ℤ/q` is a field. -/
instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-! ## Polynomials and their values -/

/-- The polynomial with coefficients `c`. -/
def toPoly {n : ℕ} (c : Fin n → Fq) : Fq[X] := ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem evalAt_eq_eval {n : ℕ} (c : Fin n → Fq) (x : Fq) : evalAt c x = (toPoly c).eval x := by
  simp [evalAt, toPoly, Polynomial.eval_finsetSum]

theorem degree_toPoly_lt {n : ℕ} (c : Fin n → Fq) : (toPoly c).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  simp only [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun i _ => if_neg ?_
  have := i.2
  omega

/-- A polynomial of degree below `n` is the polynomial of its first `n` coefficients. -/
theorem evalAt_coeff {n : ℕ} (p : Fq[X]) (hp : p.degree < n) (x : Fq) :
    evalAt (fun i : Fin n => p.coeff i) x = p.eval x := by
  by_cases h0 : p = 0
  · subst h0; simp [evalAt]
  have hn : p.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt h0).2 hp
  rw [Polynomial.eval_eq_sum_range' hn, evalAt, ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i) n]

theorem evalAt_add {n : ℕ} (c c' : Fin n → Fq) (x : Fq) : evalAt (c + c') x = evalAt c x + evalAt c' x := by
  simp [evalAt, add_mul, Finset.sum_add_distrib]

theorem evalAt_sub {n : ℕ} (c c' : Fin n → Fq) (x : Fq) : evalAt (c - c') x = evalAt c x - evalAt c' x := by
  simp [evalAt, sub_mul, Finset.sum_sub_distrib]

/-- Through any distinct points there is a polynomial of degree below their number with any given values. -/
theorem exists_poly {ι : Type} [Fintype ι] (x : ι → Fq) (hx : Injective x) (y : ι → Fq) :
    ∃ p : Fq[X], p.degree < Fintype.card ι ∧ ∀ i, p.eval (x i) = y i := by
  refine ⟨Lagrange.interpolate univ x y, ?_, fun i => ?_⟩
  · simpa using Lagrange.degree_interpolate_lt y (s := univ) hx.injOn
  · exact Lagrange.eval_interpolate_at_node y hx.injOn (mem_univ i)

/-- The same with `n` coefficients, for at most `n` distinct points. -/
theorem exists_coeffs {ι : Type} [Fintype ι] {n : ℕ} (x : ι → Fq) (hx : Injective x) (hn : Fintype.card ι ≤ n)
    (y : ι → Fq) : ∃ c : Fin n → Fq, ∀ i, evalAt c (x i) = y i := by
  obtain ⟨p, hp, he⟩ := exists_poly x hx y
  have hp' : p.degree < n := lt_of_lt_of_le hp (by exact_mod_cast hn)
  exact ⟨fun i => p.coeff i, fun i => by rw [evalAt_coeff p hp', he]⟩

/-- **Lagrange interpolation.** The weights of the senders `H'` at a lane give the value there of any polynomial of degree
below `|H'|` from its values at the senders. -/
theorem lagrange_sum {m k : ℕ} (P : Points m k) (H' : Finset (Fin m)) (p : Fq[X]) (hp : p.degree < H'.card) (s : Fin k) :
    ∑ a ∈ H', lagrange P H' s a * p.eval (P.helper a) = p.eval (P.lane s) := by
  have e := Lagrange.eq_interpolate (s := H') (v := P.helper) P.helper_inj.injOn hp
  conv_rhs => rw [e]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_sub, Polynomial.eval_X, lagrange]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun b _ => mul_comm _ _

/-! ## Uniform draws -/

/-- A uniform draw given a test that some value passes is a uniform draw from the values that pass it. -/
theorem given_unif_eq {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) [Nonempty {a // P a}] :
    given (unif α) P = (unif {a // P a}).map Subtype.val := by
  obtain ⟨a0, h0⟩ := ‹Nonempty {a // P a}›
  rw [given, dif_pos ⟨a0, h0, by simp⟩]
  ext a
  have hN : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hs : ∑' b, {x | P x}.indicator (unif α) b = Fintype.card {a // P a} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, Fintype.card_subtype]
    simp [Set.indicator, ← Finset.sum_filter]
  rw [PMF.filter_apply, hs, PMF.map_apply, tsum_fintype]
  by_cases h : P a
  · rw [Finset.sum_eq_single ⟨a, h⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e.symm)) (by simp)]
    simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, PMF.uniformOfFintype_apply]
    rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_left_comm, ENNReal.inv_mul_cancel hN (by simp), mul_one]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun e : a = b.1 => h (e ▸ b.2)]
    simp [Set.indicator, h]

/-- If a bijection of the draws moves the value by `t`, the law of the value is the same at `y` and at `y + t`. -/
theorem map_unif_shift {X W : Type} [Fintype X] [Nonempty X] [AddCommGroup W] (f : X → W) (e : X ≃ X) (t : W)
    (he : ∀ x, f (e x) = f x + t) (y : W) : (unif X).map f (y + t) = (unif X).map f y := by
  rw [PMF.map_apply, PMF.map_apply]
  conv_lhs => rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [he, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
  simp only [add_left_inj]

/-- Two laws that vanish off a set `S` and are flat on it are equal. -/
theorem pmf_eq_of_flat {W : Type} [Fintype W] (μ ν : PMF W) (S : Set W)
    (hμ : ∀ y ∉ S, μ y = 0) (hν : ∀ y ∉ S, ν y = 0)
    (cμ : ∀ y ∈ S, ∀ y' ∈ S, μ y = μ y') (cν : ∀ y ∈ S, ∀ y' ∈ S, ν y = ν y') : μ = ν := by
  let T : Finset W := univ.filter (· ∈ S)
  have total (ρ : PMF W) (hρ : ∀ y ∉ S, ρ y = 0) : ∑ y ∈ T, ρ y = 1 := by
    rw [← ρ.tsum_coe, tsum_fintype]
    exact Finset.sum_subset (subset_univ T) fun y _ hy => hρ y (by simpa [T] using hy)
  by_cases hS : ∃ y0, y0 ∈ S
  · obtain ⟨y0, h0⟩ := hS
    have flat (ρ : PMF W) (hρ : ∀ y ∉ S, ρ y = 0) (cρ : ∀ y ∈ S, ∀ y' ∈ S, ρ y = ρ y') :
        (T.card : ℝ≥0∞) * ρ y0 = 1 := by
      rw [← total ρ hρ, Finset.sum_congr rfl fun y hy => cρ y (by simpa [T] using hy) y0 h0, Finset.sum_const,
        nsmul_eq_mul]
    have hT : (T.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (by simpa [T] using h0))
    have e : μ y0 = ν y0 :=
      (ENNReal.mul_right_inj hT (ENNReal.natCast_ne_top _)).1 ((flat μ hμ cμ).trans (flat ν hν cν).symm)
    ext y
    by_cases hy : y ∈ S
    · rw [cμ y hy y0 h0, cν y hy y0 h0, e]
    · rw [hμ y hy, hν y hy]
  · simp only [not_exists] at hS
    have := total μ hμ
    rw [Finset.sum_eq_zero fun y hy => hμ y (hS y)] at this
    exact absurd this (by simp)

/-- The law of an affine map of a uniform draw vanishes off the map's image and is flat on it. -/
theorem map_unif_affine {X W : Type} [AddCommGroup X] [Fintype X] [Nonempty X] [AddCommGroup W] (f : X → W)
    (hf : ∀ x y, f (x + y) = f x + f y - f 0) :
    (∀ y ∉ Set.range f, (unif X).map f y = 0) ∧
      ∀ y ∈ Set.range f, ∀ y' ∈ Set.range f, (unif X).map f y = (unif X).map f y' := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [PMF.map_apply]
    exact ENNReal.tsum_eq_zero.2 fun x => if_neg fun e => hy ⟨x, e.symm⟩
  · rintro _ ⟨x1, rfl⟩ _ ⟨x2, rfl⟩
    have h2 := hf (x2 - x1) x1
    rw [sub_add_cancel] at h2
    have h3 : f (x2 - x1) = f x2 - f x1 + f 0 := by rw [h2]; abel
    have key : ∀ x, f (Equiv.addRight (x2 - x1) x) = f x + (f x2 - f x1) := by
      intro x
      rw [Equiv.coe_addRight, hf, h3]
      abel
    have := map_unif_shift f (Equiv.addRight (x2 - x1)) (f x2 - f x1) key (f x1)
    have e2 : f x1 + (f x2 - f x1) = f x2 := by abel
    rw [e2] at this
    exact this.symm

/-- Two affine maps of uniform draws with the same image have the same law. -/
theorem map_unif_eq_of_range {X Z W : Type} [AddCommGroup X] [Fintype X] [Nonempty X] [AddCommGroup Z] [Fintype Z]
    [Nonempty Z] [AddCommGroup W] [Fintype W] (f : X → W) (g : Z → W) (hf : ∀ x y, f (x + y) = f x + f y - f 0)
    (hg : ∀ x y, g (x + y) = g x + g y - g 0) (h : Set.range f = Set.range g) : (unif X).map f = (unif Z).map g := by
  obtain ⟨f0, f1⟩ := map_unif_affine f hf
  obtain ⟨g0, g1⟩ := map_unif_affine g hg
  rw [← h] at g0 g1
  exact pmf_eq_of_flat _ _ (Set.range f) f0 g0 f1 g1

/-- A map of a uniform draw is uniform if every shift of the value is realised by a bijection of the draws. -/
theorem map_unif_eq_unif {X W : Type} {_ : Fintype X} {_ : Nonempty X} [AddCommGroup W] [Fintype W] [Nonempty W]
    (f : X → W) (shift : ∀ t, ∃ e : X ≃ X, ∀ x, f (e x) = f x + t) : (unif X).map f = unif W := by
  refine pmf_eq_of_flat _ _ Set.univ (by simp) (by simp) ?_ ?_
  · intro y _ y' _
    obtain ⟨e, he⟩ := shift (y' - y)
    have := map_unif_shift f e (y' - y) he y
    have e2 : y + (y' - y) = y' := by abel
    rw [e2] at this
    exact this.symm
  · intro y _ y' _
    rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]

end GyreHelped.Handoff
