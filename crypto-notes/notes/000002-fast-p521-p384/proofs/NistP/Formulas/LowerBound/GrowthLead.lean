import NistP.Formulas.LowerBound.Growth
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tools for lower bounds on the growth of dimensions

Independence by top parts for a weight, independence over a ring of polynomials in three values, and the number of
monomials in three variables. The results are in `GrowthDoublings`.
-/
namespace NistP.LowerBound

open MvPolynomial
open Finsupp (weight single weight_single)

variable {K : Type*} [Field K]

/-! ## Top parts -/
section Top
variable {σ : Type*} {w : σ → ℤ} {f g t u : MvPolynomial σ K} {d e : ℤ}

/-- The polynomials whose monomials have weight at most `e`. -/
noncomputable def Fil (K : Type*) [Field K] (w : σ → ℤ) (e : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {m | weight w m ≤ e}

theorem mem_Fil : f ∈ Fil K w e ↔ ∀ m, f.coeff m ≠ 0 → weight w m ≤ e :=
  (mem_restrictSupport_iff K).trans ⟨fun h m hm => h (mem_support_iff.2 hm), fun h m hm => h m (mem_support_iff.1 hm)⟩

theorem Fil.mul (hf : f ∈ Fil K w d) (hg : g ∈ Fil K w e) : f * g ∈ Fil K w (d + e) := by
  have := Submodule.mul_mem_mul hf hg
  rw [Fil, Fil, ← restrictSupport_add] at this
  refine restrictSupport_mono K ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [Set.mem_setOf_eq, map_add] at *
  omega

theorem Fil.mono (hf : f ∈ Fil K w d) (h : d ≤ e) : f ∈ Fil K w e :=
  restrictSupport_mono K (fun _ hm => le_trans hm h) hf

theorem Fil.of_hom (h : IsWeightedHomogeneous w f d) : f ∈ Fil K w d :=
  mem_Fil.2 fun _ hm => (h hm).le

theorem Fil.coeff_eq_zero (hf : f ∈ Fil K w d) {m : σ →₀ ℕ} (h : d < weight w m) : f.coeff m = 0 := by
  by_contra h0
  exact absurd (mem_Fil.1 hf m h0) (not_le.2 h)

theorem Fil.one : (1 : MvPolynomial σ K) ∈ Fil K w 0 := Fil.of_hom (isWeightedHomogeneous_one K w)

theorem Fil.pow (hf : f ∈ Fil K w 0) (k : ℕ) : f ^ k ∈ Fil K w 0 := by
  induction k with
  | zero => simpa using Fil.one
  | succ k ih => simpa [pow_succ] using Fil.mul ih hf

theorem Fil.component (hf : f ∈ Fil K w d) (h : d < e) : weightedHomogeneousComponent w e f = 0 := by
  ext m
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hm
  · exact Fil.coeff_eq_zero hf (hm ▸ h)
  · rfl

/-- The values of weight at most 0 are closed under substitution into a polynomial. -/
theorem Fil.aeval {τ : Type*} {y : τ → MvPolynomial σ K} (hy : ∀ i, y i ∈ Fil K w 0) (p : MvPolynomial τ K) :
    aeval y p ∈ Fil K w 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [smul_eq_C_mul] using (Fil K w 0).smul_mem c Fil.one
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using Fil.mul hp (hy i)

/-- `t` has weight `d`, and `f - t` has lower weight. -/
structure Top (w : σ → ℤ) (f t : MvPolynomial σ K) (d : ℤ) : Prop where
  hom : IsWeightedHomogeneous w t d
  low : f - t ∈ Fil K w (d - 1)

theorem Top.of_hom (h : IsWeightedHomogeneous w f d) : Top w f f d := ⟨h, by simp⟩

theorem Top.mem (h : Top w f t d) : f ∈ Fil K w d := by
  simpa using add_mem (Fil.mono h.low (by omega)) (Fil.of_hom h.hom)

theorem Top.mul (h : Top w f t d) (h' : Top w g u e) : Top w (f * g) (t * u) (d + e) :=
  ⟨h.hom.mul h'.hom, by
    rw [show f * g - t * u = (f - t) * g + t * (g - u) by ring]
    exact add_mem (Fil.mono (Fil.mul h.low h'.mem) (by omega))
      (Fil.mono (Fil.mul (Fil.of_hom h.hom) h'.low) (by omega))⟩

theorem Top.pow (h : Top w f t d) (k : ℕ) : Top w (f ^ k) (t ^ k) (k * d) := by
  induction k with
  | zero => simpa using Top.of_hom (isWeightedHomogeneous_one K w)
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul h

theorem Top.component (h : Top w f t d) : weightedHomogeneousComponent w d f = t := by
  rw [← sub_add_cancel f t, map_add, Fil.component h.low (by omega), zero_add,
    h.hom.weightedHomogeneousComponent_same]

theorem exists_top (hf : f ≠ 0) : ∃ t d, t ≠ 0 ∧ Top w f t d := by
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (weight w) (support_nonempty.2 hf)
  refine ⟨weightedHomogeneousComponent w (weight w m) f, weight w m, fun h => ?_,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, mem_Fil.2 fun m' h0 => ?_⟩
  · have := congrArg (fun p => p.coeff m) h
    rw [coeff_weightedHomogeneousComponent, if_pos rfl] at this
    exact mem_support_iff.1 hm this
  · rw [coeff_sub, coeff_weightedHomogeneousComponent] at h0
    split_ifs at h0 with h
    · simp at h0
    · have := hmax m' (mem_support_iff.2 (by simpa using h0))
      omega

variable {ι : Type*}

theorem top_sum {f t : ι → MvPolynomial σ K} {d : ι → ℤ} (h : ∀ i, Top w (f i) (t i) (d i)) (s : Finset ι)
    (c : ι → K) {i : ι} (hi : i ∈ s) (hc : c i ≠ 0) : ∃ j ∈ s, c j ≠ 0 ∧
      weightedHomogeneousComponent w (d j) (∑ i ∈ s, c i • f i) = ∑ i ∈ s with d i = d j, c i • t i := by
  classical
  obtain ⟨j, hj, hmax⟩ := (s.filter (c · ≠ 0)).exists_max_image d ⟨i, by simp [hi, hc]⟩
  rw [Finset.mem_filter] at hj
  refine ⟨j, hj.1, hj.2, ?_⟩
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hk0 : c k = 0
  · simp [hk0]
  rw [map_smul]
  split_ifs with e
  · rw [← e, (h k).component]
  · rw [Fil.component (h k).mem (lt_of_le_of_ne (hmax k (by simp [hk, hk0])) e), smul_zero]

/-- A family is independent if the top parts of each weight are. -/
theorem linearIndependent_of_top {f t : ι → MvPolynomial σ K} {d : ι → ℤ} (h : ∀ i, Top w (f i) (t i) (d i))
    (ht : ∀ e, LinearIndepOn K t {i | d i = e}) : LinearIndependent K f := by
  refine linearIndependent_iff'.2 fun s c h0 i hi => by_contra fun hc => ?_
  obtain ⟨j, hj, hcj, e⟩ := top_sum h s c hi hc
  rw [h0, map_zero] at e
  exact hcj (linearIndepOn_iff'.1 (ht (d j)) _ c (fun k hk => by simpa using (Finset.mem_filter.1 hk).2)
    e.symm j (by simp [hj]))

/-- The top part of `f` is a multiple, not zero, of the monomial with the exponents `m`. -/
def Lead (w : σ → ℤ) (f : MvPolynomial σ K) (m : σ →₀ ℕ) : Prop :=
  ∃ c : K, c ≠ 0 ∧ f - monomial m c ∈ Fil K w (weight w m - 1)

theorem Lead.top {m : σ →₀ ℕ} {c : K} (h : f - monomial m c ∈ Fil K w (weight w m - 1)) :
    Top w f (monomial m c) (weight w m) := ⟨isWeightedHomogeneous_monomial w m c rfl, h⟩

theorem Lead.mul {m m' : σ →₀ ℕ} (h : Lead w f m) (h' : Lead w g m') : Lead w (f * g) (m + m') := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
  simpa [monomial_mul] using ((Lead.top h).mul (Lead.top h')).low

theorem Lead.monomial (m : σ →₀ ℕ) : Lead w (monomial m (1 : K)) m := ⟨1, one_ne_zero, by simp⟩

theorem Lead.pow {m : σ →₀ ℕ} (h : Lead w f m) (k : ℕ) : Lead w (f ^ k) (k • m) := by
  induction k with
  | zero => simpa using Lead.monomial 0
  | succ k ih => simpa [pow_succ, succ_nsmul] using ih.mul h

/-- In a combination of polynomials with different leading monomials, one of these monomials occurs. -/
theorem lead_sum {f : ι → MvPolynomial σ K} {m : ι → σ →₀ ℕ} (h : ∀ i, Lead w (f i) (m i))
    (hm : Function.Injective m) (s : Finset ι) (c : ι → K) {i : ι} (hi : i ∈ s) (hc : c i ≠ 0) :
    ∃ j, (∑ i ∈ s, c i • f i).coeff (m j) ≠ 0 := by
  classical
  choose u hu h using h
  obtain ⟨j, hj, hcj, e⟩ := top_sum (fun i => Lead.top (h i)) s c hi hc
  refine ⟨j, fun h0 => ?_⟩
  have := congrArg (fun p => p.coeff (m j)) e
  rw [coeff_weightedHomogeneousComponent, if_pos rfl, h0, coeff_sum,
    Finset.sum_eq_single_of_mem j (by simp [hj]) (fun k _ hk => by simp [coeff_monomial, hm.ne hk])] at this
  simp [hcj, hu j] at this

theorem linearIndependent_of_lead {f : ι → MvPolynomial σ K} {m : ι → σ →₀ ℕ} (h : ∀ i, Lead w (f i) (m i))
    (hm : Function.Injective m) : LinearIndependent K f :=
  linearIndependent_iff'.2 fun s c h0 i hi => by_contra fun hc => by
    obtain ⟨j, hj⟩ := lead_sum h hm s c hi hc
    simp [h0] at hj

/-- An independent family whose images have weight at most 0 for `v`, joined with a family whose images have different
leading monomials of positive weight for `v`. -/
theorem linearIndependent_sum_of_lead {R : Type*} [AddCommGroup R] [Module K R] (θ : R →ₗ[K] MvPolynomial σ K)
    {κ : Type*} {g : κ → R} (hg : LinearIndependent K g) {v : σ → ℤ} (hv : ∀ j, θ (g j) ∈ Fil K v 0)
    {f : ι → R} {m : ι → σ →₀ ℕ} (h : ∀ i, Lead w (θ (f i)) (m i)) (hm : Function.Injective m)
    (hpos : ∀ i, 0 < weight v (m i)) : LinearIndependent K (Sum.elim g f) := by
  refine hg.sum_type (.of_comp θ (linearIndependent_of_lead h hm)) (Submodule.disjoint_def.2 fun y hy hy' => ?_)
  have h₁ : θ y ∈ Fil K v 0 :=
    (Submodule.span_le (p := (Fil K v 0).comap θ)).2 (by rintro _ ⟨j, rfl⟩; exact hv j) hy
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy'
  by_contra h0
  obtain ⟨i, hi⟩ : c.support.Nonempty := Finsupp.support_nonempty_iff.2 (by rintro rfl; simp at h0)
  obtain ⟨j, hj⟩ := lead_sum h hm c.support c hi (Finsupp.mem_support_iff.1 hi)
  refine hj (Fil.coeff_eq_zero ?_ (hpos j))
  simpa [Finsupp.sum, map_sum] using h₁

end Top

/-! ## Monomials in three values -/

/-- The monomial in three values with the exponents `p`. -/
def pw {R : Type*} [CommRing R] (a b c : R) (p : ℕ × ℕ × ℕ) : R := a ^ p.1 * b ^ p.2.1 * c ^ p.2.2

/-- The exponents as a function on the three variables. -/
noncomputable def ex (a b c : ℕ) : Fin 3 →₀ ℕ := single 0 a + single 1 b + single 2 c

@[simp] theorem ex_zero (a b c : ℕ) : ex a b c 0 = a := by simp [ex]
@[simp] theorem ex_one (a b c : ℕ) : ex a b c 1 = b := by simp [ex]
@[simp] theorem ex_two (a b c : ℕ) : ex a b c 2 = c := by simp [ex]

theorem ex_inj {a b c a' b' c' : ℕ} (h : ex a b c = ex a' b' c') : a = a' ∧ b = b' ∧ c = c' :=
  ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1,
    by simpa using DFunLike.congr_fun h 2⟩

theorem ex_add (a b c a' b' c' : ℕ) : ex a b c + ex a' b' c' = ex (a + a') (b + b') (c + c') := by
  ext i; fin_cases i <;> simp

theorem smul_ex (k a b c : ℕ) : k • ex a b c = ex (k * a) (k * b) (k * c) := by
  ext i; fin_cases i <;> simp

theorem weight_ex (w : Fin 3 → ℤ) (a b c : ℕ) : weight w (ex a b c) = a * w 0 + b * w 1 + c * w 2 := by
  simp [ex, weight_single]

theorem monomial_ex (a b c : ℕ) (k : K) : monomial (ex a b c) k = (C k * X 0 ^ a * X 1 ^ b * X 2 ^ c : A K) := by
  simp [ex, X_pow_eq_monomial, monomial_mul, C_mul_monomial]

theorem mon_mem_Fil {w : Fin 3 → ℤ} {e : ℤ} (k : K) (a b c : ℕ) (h : a * w 0 + b * w 1 + c * w 2 ≤ e) :
    (C k * X 0 ^ a * X 1 ^ b * X 2 ^ c : A K) ∈ Fil K w e := by
  rw [← monomial_ex]
  exact (monomial_mem_restrictSupport K).2 (.inl (by simpa [weight_ex] using h))

theorem pw_X (p : ℕ × ℕ × ℕ) : pw (X 0) (X 1) (X 2) p = (monomial (ex p.1 p.2.1 p.2.2) 1 : A K) := by
  simp [pw, monomial_ex]

theorem map_pw {R S : Type*} [CommRing R] [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F)
    (a b c : R) (p : ℕ × ℕ × ℕ) : φ (pw a b c p) = pw (φ a) (φ b) (φ c) p := by simp [pw]

theorem pw_add {R : Type*} [CommRing R] (a b c : R) (p q : ℕ × ℕ × ℕ) :
    pw a b c (p + q) = pw a b c p * pw a b c q := by
  simp only [pw, Prod.fst_add, Prod.snd_add, pow_add]; ring

theorem linearIndependent_pw : LinearIndependent K (pw (X 0) (X 1) (X 2) : ℕ × ℕ × ℕ → A K) :=
  linearIndependent_of_lead (w := 0) (m := fun p => ex p.1 p.2.1 p.2.2)
    (fun p => pw_X (K := K) p ▸ Lead.monomial _) fun p q h => by
      obtain ⟨h₁, h₂, h₃⟩ := ex_inj h
      exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem mem_span_pw (f : A K) : f ∈ Submodule.span K (Set.range (pw (X 0) (X 1) (X 2) : ℕ × ℕ × ℕ → A K)) := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have : m = ex (m 0) (m 1) (m 2) := by ext i; fin_cases i <;> simp
  rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m 0, m 1, m 2), pw_X _⟩)

/-- The exponents of the monomials of degree at most `D`. -/
def simplex (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (D + 1) ×ˢ Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter fun p => p.1 + p.2.1 + p.2.2 ≤ D

theorem mem_simplex {D : ℕ} {p : ℕ × ℕ × ℕ} : p ∈ simplex D ↔ p.1 + p.2.1 + p.2.2 ≤ D := by
  simp only [simplex, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem six_mul_card_simplex (D : ℕ) : 6 * (simplex D).card = (D + 1) * (D + 2) * (D + 3) := by
  have e : (simplex D).card = ((Finset.range (D + 1)).sigma fun i => (Finset.range (i + 1)).sigma fun j =>
      Finset.range (j + 1)).card := by
    refine Finset.card_nbij' (fun p => ⟨p.1 + p.2.1 + p.2.2, p.2.1 + p.2.2, p.2.2⟩)
      (fun q => (q.1 - q.2.1, q.2.1 - q.2.2, q.2.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have := mem_simplex.1 hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio]
      omega
    · rintro ⟨i, j, k⟩ hq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hq
      refine mem_simplex.2 ?_
      simp only
      omega
    · rintro ⟨a, b, c⟩ -
      simp only [Prod.mk.injEq, and_true]
      omega
    · rintro ⟨i, j, k⟩ hq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hq
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ j by omega)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a + k ≤ i by omega)
      simp [add_assoc]
  have two : ∀ i, 2 * ∑ j ∈ Finset.range (i + 1), (j + 1) = (i + 1) * (i + 2) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  simp only [e, Finset.card_sigma, Finset.card_range]
  clear e
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show 6 = 3 * 2 by rfl, mul_assoc 3, two]; ring

theorem card_simplex_mono {D E : ℕ} (h : D ≤ E) : (simplex D).card ≤ (simplex E).card :=
  Finset.card_le_card fun _ hp => mem_simplex.2 ((mem_simplex.1 hp).trans h)

theorem card_simplex_shift (m d : ℕ) :
    6 * (simplex (m + d)).card ≤ 6 * (simplex m).card + 3 * d * (m + d + 3) ^ 2 := by
  rw [six_mul_card_simplex, six_mul_card_simplex]
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc]; nlinarith [Nat.zero_le (d * m), Nat.zero_le (d * d)]

/-- A shift of the degree changes the number of monomials by less than any share of it. -/
theorem exists_card_simplex_lt (M d : ℕ) : ∃ k, M * (simplex (2 * k + 1 + d)).card
    < M * (simplex (2 * k + 1)).card + (simplex k).card := by
  refine ⟨27 * M * d + d + 4, Nat.lt_of_mul_lt_mul_left (a := 6) ?_⟩
  generalize hk : 27 * M * d + d + 4 = k
  rw [mul_add, mul_left_comm, mul_left_comm 6 M, six_mul_card_simplex k]
  have h₁ := Nat.mul_le_mul_left M (card_simplex_shift (2 * k + 1) d)
  have h₂ : (2 * k + 1 + d + 3) ^ 2 ≤ (3 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h₃ : M * (3 * d * (2 * k + 1 + d + 3) ^ 2) ≤ k * k ^ 2 :=
    calc M * (3 * d * (2 * k + 1 + d + 3) ^ 2) ≤ M * (3 * d * (3 * k) ^ 2) := by gcongr
      _ = 27 * M * d * k ^ 2 := by ring
      _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have h₄ : k * k ^ 2 < (k + 1) * (k + 2) * (k + 3) := by nlinarith [Nat.zero_le k, Nat.zero_le (k * k)]
  rw [mul_add M (6 * _)] at h₁
  omega

section Ring
variable {R : Type*} [CommRing R] [Algebra K R]

theorem pw_mem {W : Submodule K R} (h1 : (1 : R) ∈ W) {a b c : R} {k D : ℕ} (ha : a ∈ W ^ k) (hb : b ∈ W ^ k)
    (hc : c ∈ W ^ k) {p : ℕ × ℕ × ℕ} (hp : p ∈ simplex D) : pw a b c p ∈ W ^ (k * D) := by
  refine pow_le_pow_of_one_mem h1 (Nat.mul_le_mul_left k (mem_simplex.1 hp)) ?_
  rw [mul_add, mul_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ ha _) (Submodule.pow_mem_pow _ hb _))
    (Submodule.pow_mem_pow _ hc _)

/-- Finitely many polynomials in known values are sums of products of a bounded number of them. -/
theorem exists_mem_pow {σ : Type*} {W : Submodule K R} (h1 : (1 : R) ∈ W) (φ : MvPolynomial σ K →ₐ[K] R)
    (hφ : ∀ i, φ (X i) ∈ W) {ι : Type*} [Fintype ι] (g : ι → MvPolynomial σ K) : ∃ d, ∀ i, φ (g i) ∈ W ^ d := by
  have one : ∀ p, ∃ d, φ p ∈ W ^ d := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨1, by simpa [Algebra.algebraMap_eq_smul_one] using W.smul_mem c h1⟩
    | add p q hp hq =>
      obtain ⟨d, hd⟩ := hp
      obtain ⟨e, he⟩ := hq
      exact ⟨d + e, by
        simpa using add_mem (pow_le_pow_of_one_mem h1 (Nat.le_add_right d e) hd)
          (pow_le_pow_of_one_mem h1 (Nat.le_add_left e d) he)⟩
    | mul_X p i hp =>
      obtain ⟨d, hd⟩ := hp
      exact ⟨d + 1, by simpa [pow_succ] using Submodule.mul_mem_mul hd (hφ i)⟩
  choose d hd using fun i => one (g i)
  exact ⟨∑ i, d i, fun i => pow_le_pow_of_one_mem h1
    (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hd i)⟩

/-- The values `g` are independent over the polynomials in `τ X, τ N, τ L`, which have no relation. -/
def FreeOver {ι : Type*} [Fintype ι] (τ : A K →ₐ[K] R) (g : ι → R) : Prop :=
  ∀ p : ι → A K, ∑ j, τ (p j) * g j = 0 → p = 0

variable {ι : Type*} [Fintype ι] {τ : A K →ₐ[K] R} {g : ι → R}

private noncomputable def combine (τ : A K →ₐ[K] R) (g : ι → R) : (ι → A K) →ₗ[K] R :=
  ∑ j, (LinearMap.mulRight K (g j)).comp (τ.toLinearMap.comp (LinearMap.proj j))

private theorem combine_apply (p : ι → A K) : combine τ g p = ∑ j, τ (p j) * g j := by simp [combine]

private theorem combine_single [DecidableEq ι] (j : ι) (p : A K) : combine τ g (Pi.single j p) = τ p * g j := by
  rw [combine_apply, Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem FreeOver.linearIndependent (h : FreeOver τ g) {κ : Type*} {f : κ → A K} (hf : LinearIndependent K f) :
    LinearIndependent K fun q : κ × ι => τ (f q.1) * g q.2 := by
  classical
  have := ((Pi.linearIndependent_single (R := K) (fun _ : ι => f) fun _ => hf).map' (combine τ g)
    (LinearMap.ker_eq_bot'.2 fun p hp => h p ((combine_apply (τ := τ) (g := g) p).symm.trans hp))).comp
    (fun q : κ × ι => (⟨q.2, q.1⟩ : Σ _ : ι, κ)) (fun p q e => by
      simp only [Sigma.mk.injEq, heq_eq_eq] at e; exact Prod.ext e.2 e.1)
  convert this using 2 with q
  simp [combine_single]

theorem freeOver_of_linearIndependent
    (h : LinearIndependent K fun q : (ℕ × ℕ × ℕ) × ι => τ (pw (X 0) (X 1) (X 2) q.1) * g q.2) : FreeOver τ g := by
  classical
  have inj := LinearMap.injective_of_linearIndependent (f := combine τ g)
    (v := fun q : (ℕ × ℕ × ℕ) × ι => (Pi.single q.2 (pw (X 0) (X 1) (X 2) q.1) : ι → A K))
    (eq_top_iff.2 fun p _ => by
      rw [← Finset.univ_sum_single p]
      refine Submodule.sum_mem _ fun j _ => ?_
      have := Submodule.mem_map_of_mem (f := LinearMap.single K (fun _ : ι => A K) j) (mem_span_pw (p j))
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨(q, j), rfl⟩)
    (by convert h using 2 with q; simp [combine_single])
  exact fun p hp => inj (by rw [combine_apply, hp, map_zero])

end Ring

theorem inputs_fg {σ : Type*} [Finite σ] : (inputs K σ).FG :=
  Submodule.fg_span ((Set.finite_range _).insert _)

/-- The products of `D` of the values `1, a, b, c` are spanned by the monomials of degree at most `D`. -/
theorem span_pow_le {R : Type*} [CommRing R] [Algebra K R] (a b c : R) (D : ℕ) :
    Submodule.span K {1, a, b, c} ^ D ≤ Submodule.span K (Set.range fun p : simplex D => pw a b c p) := by
  induction D with
  | zero => rw [pow_zero, Submodule.one_le]; exact Submodule.subset_span ⟨⟨0, by decide⟩, by simp [pw]⟩
  | succ D ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨⟨p, hp⟩, rfl⟩, y, hy, rfl⟩
    have := mem_simplex.1 hp
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨⟨p, mem_simplex.2 (by omega)⟩, by simp⟩
    · exact ⟨⟨p + (1, 0, 0), mem_simplex.2 (by simp; omega)⟩, by simp [pw]; ring⟩
    · exact ⟨⟨p + (0, 1, 0), mem_simplex.2 (by simp; omega)⟩, by simp [pw]; ring⟩
    · exact ⟨⟨p + (0, 0, 1), mem_simplex.2 (by simp; omega)⟩, by simp [pw]; ring⟩

theorem growth_inputs (D : ℕ) : growth (inputs K (Fin 3)) D ≤ (simplex D).card := by
  have : inputs K (Fin 3) ≤ Submodule.span K {1, X 0, X 1, X 2} := Submodule.span_mono (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · simp
    · fin_cases i <;> simp)
  simpa using growth_le_card _ ((pow_le_pow_left' this D).trans (span_pow_le _ _ _ D))

end NistP.LowerBound
