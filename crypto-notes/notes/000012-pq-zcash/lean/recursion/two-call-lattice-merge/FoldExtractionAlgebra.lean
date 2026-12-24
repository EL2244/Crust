import Mathlib
/-! Algebra of fold extraction (fold_column_diff, cross_kernel, short_multiple_solves, recompose_switch) and the error bound for a late opening (merge_soundness).
R a domain, K = Frac R, S any R-algebra (R/q, R/a, or an R/a-algebra). -/
set_option linter.unusedSectionVars false
open Finset Matrix MeasureTheory
namespace ForkAlgebra
variable (R K S : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [Algebra R S]

/-- (x,s) ∈ Red: x has a denominator that is a unit in S, and x mod S = s. -/
def Red : Subalgebra R (K × S) where
  carrier := {p | ∃ d z : R, IsUnit (algebraMap R S d) ∧ algebraMap R K d * p.1 = algebraMap R K z ∧
    algebraMap R S d * p.2 = algebraMap R S z}
  mul_mem' := by
    rintro ⟨x, s⟩ ⟨y, t⟩ ⟨d, z, h, h1, h2⟩ ⟨d', z', h', h1', h2'⟩
    refine ⟨d * d', z * z', by simpa using h.mul h', ?_, ?_⟩ <;> simp only [map_mul, Prod.mk_mul_mk] at *
    · rw [← h1, ← h1']; ring
    · rw [← h2, ← h2']; ring
  add_mem' := by
    rintro ⟨x, s⟩ ⟨y, t⟩ ⟨d, z, h, h1, h2⟩ ⟨d', z', h', h1', h2'⟩
    refine ⟨d * d', z * d' + d * z', by simpa using h.mul h', ?_, ?_⟩ <;>
      simp only [map_mul, map_add, Prod.mk_add_mk] at *
    · rw [← h1, ← h1']; ring
    · rw [← h2, ← h2']; ring
  algebraMap_mem' r := ⟨1, r, by simp, by simp, by simp⟩

variable {R K S}

/-- the reading mod S is unique -/
theorem red_unique {x : K} {s t : S} (hs : (x, s) ∈ Red R K S) (ht : (x, t) ∈ Red R K S) : s = t := by
  obtain ⟨d, z, h, h1, h2⟩ := (Red R K S).sub_mem hs ht
  simp only [Prod.mk_sub_mk, sub_self, mul_zero] at h1 h2
  have hz : z = 0 := by simpa using h1.symm
  rw [hz, map_zero] at h2
  exact sub_eq_zero.mp (h.mul_right_eq_zero.mp h2)

/-- den x -/
def den (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K] (x : K) : Ideal R where
  carrier := {d | ∃ z : R, algebraMap R K d * x = algebraMap R K z}
  add_mem' := by rintro a b ⟨z, h⟩ ⟨z', h'⟩; exact ⟨z + z', by simp [add_mul, h, h']⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by rintro c a ⟨z, h⟩; exact ⟨c * z, by simp [mul_assoc, h]⟩

/-- den prime to a, S an R/a-algebra: the reading exists. -/
theorem red_exists (a : Ideal R) (ha : ∀ r ∈ a, algebraMap R S r = 0) (x : K)
    (hx : den R x ⊔ a = ⊤) : ∃ s, (x, s) ∈ Red R K S := by
  obtain ⟨d, ⟨z, hz⟩, r, hr, h⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hx)
  have : algebraMap R S d = 1 := by simpa [ha r hr] using congrArg (algebraMap R S) h
  exact ⟨algebraMap R S z, d, z, by simp [this], hz, by simp [this]⟩

/-- conversely, for S = R/a a reading exists only if den is prime to a. -/
theorem den_coprime (a : Ideal R) (x : K) (s : R ⧸ a) (h : (x, s) ∈ Red R K (R ⧸ a)) :
    den R x ⊔ a = ⊤ := by
  obtain ⟨d, z, hu, h1, -⟩ := h
  obtain ⟨t, ht⟩ := hu.exists_left_inv
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [Ideal.eq_top_iff_one]
  refine Submodule.mem_sup.mpr ⟨t * d, (den R x).mul_mem_left t ⟨z, h1⟩, 1 - t * d, ?_, by ring⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]; simp at ht ⊢; simp [ht]

variable {n1 n2 V J : Type*} [Fintype n1] [Fintype n2] [Fintype J] [AddCommGroup V] [Module S V]

def Reads (R : Type*) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] [Algebra R S]
    (W : Matrix n1 n2 K) (w : Matrix n1 n2 S) : Prop := ∀ i j, (W i j, w i j) ∈ Red R K S

/-- W opens U: W reads modulo S as w, and A w = U. -/
def Opens (R : Type*) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] [Algebra R S]
    (A : Matrix n1 n2 S →ₗ[S] V) (W : Matrix n1 n2 K) (U : V) : Prop :=
  ∃ w, Reads R W w ∧ A w = U

local notation "κ" => algebraMap R K
local notation "π" => algebraMap R S

lemma red_smul {x y : K} {s t : S} (h : (x, s) ∈ Red R K S) (h' : (y, t) ∈ Red R K S) :
    (x * y, s * t) ∈ Red R K S := (Red R K S).mul_mem h h'

/-- fold_column_diff: two accepted folds whose challenges differ in column j0 only, difference a unit mod q. -/
theorem fold_column_diff [Nontrivial S] [DecidableEq J] (A : Matrix n1 n2 S →ₗ[S] V) (U : J → V) (v : J → n1 → K)
    (ψ : n2 → K) (c c' : J → R) (j0 : J) (hc : ∀ j, j ≠ j0 → c j = c' j)
    (hu : IsUnit (π (c j0 - c' j0))) (z z' : Matrix n1 n2 K)
    (hz : Opens R A z (∑ j, π (c j) • U j)) (hv : z *ᵥ ψ = ∑ j, κ (c j) • v j)
    (hz' : Opens R A z' (∑ j, π (c' j) • U j)) (hv' : z' *ᵥ ψ = ∑ j, κ (c' j) • v j) :
    Opens R A ((κ (c j0 - c' j0))⁻¹ • (z - z')) (U j0) ∧
      ((κ (c j0 - c' j0))⁻¹ • (z - z')) *ᵥ ψ = v j0 := by
  have h0 : κ (c j0 - c' j0) ≠ 0 := by
    intro h
    have : c j0 - c' j0 = 0 := by simpa only [map_eq_zero_iff _ (IsFractionRing.injective R K)] using h
    rw [this, map_zero] at hu; exact not_isUnit_zero hu
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  have hinv : ((κ (c j0 - c' j0))⁻¹, t) ∈ Red R K S :=
    ⟨c j0 - c' j0, 1, hu, by rw [map_one]; exact mul_inv_cancel₀ h0, by rw [map_one]; exact ht⟩
  obtain ⟨w, hw, hA⟩ := hz
  obtain ⟨w', hw', hA'⟩ := hz'
  constructor
  · refine ⟨t • (w - w'), fun i j => red_smul hinv ((Red R K S).sub_mem (hw i j) (hw' i j)), ?_⟩
    rw [map_smul, map_sub, hA, hA', ← sum_sub_distrib, sum_eq_single j0, ← sub_smul, ← map_sub,
      smul_smul, mul_comm, ht, one_smul]
    · intro j _ hj; rw [hc j hj, sub_self]
    · simp
  · rw [smul_mulVec, sub_mulVec, hv, hv', ← sum_sub_distrib, sum_eq_single j0, ← sub_smul,
      ← map_sub, smul_smul, inv_mul_cancel₀ h0, one_smul]
    · intro j _ hj; rw [hc j hj, sub_self]
    · simp

/-- Two different openings zb/cb and zb'/cb' of one commitment, with cb and cb' units modulo q:
the cross-multiplied difference is a kernel vector, that is, a nonzero opening of 0. -/
theorem cross_kernel (A : Matrix n1 n2 S →ₗ[S] V) (U : V) (cb cb' : R) (h : cb ≠ 0) (h' : cb' ≠ 0)
    (zb zb' : Matrix n1 n2 K) (hW : Opens R A ((κ cb)⁻¹ • zb) U) (hW' : Opens R A ((κ cb')⁻¹ • zb') U)
    (hne : (κ cb)⁻¹ • zb ≠ (κ cb')⁻¹ • zb') :
    κ cb' • zb - κ cb • zb' ≠ 0 ∧ Opens R A (κ cb' • zb - κ cb • zb') 0 := by
  have k : κ cb ≠ 0 := by simpa using h
  have k' : κ cb' ≠ 0 := by simpa using h'
  have e : κ cb' • zb - κ cb • zb' = κ (cb * cb') • ((κ cb)⁻¹ • zb - (κ cb')⁻¹ • zb') := by
    rw [smul_sub, smul_smul, smul_smul, map_mul]
    congr 2 <;> field_simp
  rw [e]
  refine ⟨smul_ne_zero (by rw [map_mul]; exact mul_ne_zero k k') (sub_ne_zero.2 hne), ?_⟩
  obtain ⟨w, hw, hA⟩ := hW
  obtain ⟨w', hw', hA'⟩ := hW'
  exact ⟨π (cb * cb') • (w - w'), fun i j => red_smul ((Red R K S).algebraMap_mem _)
    ((Red R K S).sub_mem (hw i j) (hw' i j)), by rw [map_smul, map_sub, hA, hA', sub_self, smul_zero]⟩

/-- Every matrix over K has a nonzero multiple that is integral. -/
theorem clearing_exists (y : Matrix n1 n2 K) : ∃ d : R, d ≠ 0 ∧ ∃ x : Matrix n1 n2 R, κ d • y = x.map κ := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun p : n1 × n2 => y p.1 p.2)
  choose x hx using hd
  refine ⟨d, nonZeroDivisors.ne_zero d.2, fun i j => x (i, j), ?_⟩
  ext i j
  show κ d * y i j = κ (x (i, j))
  simpa [Algebra.smul_def] using (hx (i, j)).symm

/-- Let y be a kernel vector and S = R/q. An integral multiple x = d y with d ≠ 0, whose coefficients in
a Z-basis of R are below q in size, is nonzero modulo q and lies in the kernel of A. -/
theorem short_multiple_solves {ι : Type*} (b : Module.Basis ι ℤ R) (q : ℕ)
    (hS : ∀ r, π r = 0 → (q : R) ∣ r) (A : Matrix n1 n2 S →ₗ[S] V) (y : Matrix n1 n2 K) (hy : y ≠ 0)
    (h0 : Opens R A y 0) (d : R) (hd : d ≠ 0) (x : Matrix n1 n2 R) (hx : κ d • y = x.map κ)
    (short : ∀ i j e, |b.repr (x i j) e| < q) : x.map π ≠ 0 ∧ A (x.map π) = 0 := by
  constructor
  · intro h
    have hx0 : x = 0 := by
      ext i j
      obtain ⟨r, hr⟩ := hS (x i j) (by simpa using congrFun (congrFun h i) j)
      refine b.ext_elem fun e => ?_
      have h1 : b.repr (x i j) e = q * b.repr r e := by
        rw [hr, ← nsmul_eq_mul, map_nsmul]; simp
      have h2 := Int.eq_zero_of_abs_lt_dvd ⟨_, h1⟩ (short i j e)
      simpa using h2
    have : κ d ≠ 0 := by simpa using hd
    rw [hx0, Matrix.map_zero _ (map_zero _), smul_eq_zero] at hx
    tauto
  · obtain ⟨w, hw, hA⟩ := h0
    have : x.map π = π d • w := by
      ext i j
      have h1 : (κ d * y i j, π d * w i j) ∈ Red R K S :=
        red_smul ((Red R K S).algebraMap_mem d) (hw i j)
      have h2 : κ d * y i j = κ (x i j) := by simpa using congrFun (congrFun hx i) j
      rw [h2] at h1
      exact red_unique ((Red R K S).algebraMap_mem (x i j)) h1
    rw [this, map_smul, hA, smul_zero]

/-- Recomposition of digit openings (any weights e_j in R, e.g. θ^j) and the switch identity. -/
theorem recompose_switch (A : Matrix n1 n2 S →ₗ[S] V) (e : J → R) (W : J → Matrix n1 n2 K) (U : J → V)
    (v : J → n1 → K) (ψs : n2 → K) (hW : ∀ j, Opens R A (W j) (U j)) (hv : ∀ j, W j *ᵥ ψs = v j)
    (ψ : n1 → K) (u : n2 → K) (hvis : ψ ⬝ᵥ (∑ j, κ (e j) • v j) = u ⬝ᵥ ψs) :
    Opens R A (∑ j, κ (e j) • W j) (∑ j, π (e j) • U j) ∧
      (∑ j, κ (e j) • W j) *ᵥ ψs = ∑ j, κ (e j) • v j ∧
      (ψ ᵥ* (∑ j, κ (e j) • W j) - u) ⬝ᵥ ψs = 0 := by
  have h2 : (∑ j, κ (e j) • W j) *ᵥ ψs = ∑ j, κ (e j) • v j := by
    simp only [sum_mulVec, smul_mulVec, hv]
  refine ⟨?_, h2, by rw [sub_dotProduct, ← dotProduct_mulVec, h2, hvis, sub_self]⟩
  choose w hw hA using hW
  refine ⟨∑ j, π (e j) • w j, fun i l => ?_, by simp only [map_sum, map_smul, hA]⟩
  have := (Red R K S).sum_mem (t := univ) (f := fun j => (κ (e j) * W j i l, π (e j) * w j i l))
    fun j _ => red_smul ((Red R K S).algebraMap_mem (e j)) (hw j i l)
  convert this using 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, Algebra.smul_def]

/-- Late-opening switch: an exact claim Wψ* = v (v, ψ* integral) reads mod a, and the check in S gives
δ.ψ* = 0 for δ = eᵀ(W mod a) - u'. -/
theorem late_opening_switch (W : Matrix n1 n2 K) (w : Matrix n1 n2 S) (hw : Reads R W w) (ψs : n2 → R)
    (v : n1 → R) (hv : W *ᵥ (κ ∘ ψs) = κ ∘ v) (e : n1 → S) (u' : n2 → S)
    (hvis : e ⬝ᵥ (π ∘ v) = u' ⬝ᵥ (π ∘ ψs)) : ∑ l, ψs l • (e ᵥ* w - u') l = 0 := by
  have h : w *ᵥ (π ∘ ψs) = π ∘ v := by
    ext i
    have := (Red R K S).sum_mem (t := univ) (f := fun l => (W i l * κ (ψs l), w i l * π (ψs l)))
      fun l _ => red_smul (hw i l) ((Red R K S).algebraMap_mem (ψs l))
    have h3 : (∑ l, (W i l * κ (ψs l), w i l * π (ψs l))) = (κ (v i), (w *ᵥ (π ∘ ψs)) i) := by
      have := congrFun hv i
      ext
      · simpa [Prod.fst_sum, mulVec, dotProduct] using this
      · simp [Prod.snd_sum, mulVec, dotProduct]
    rw [h3] at this
    exact red_unique this ((Red R K S).algebraMap_mem (v i))
  have : (e ᵥ* w - u') ⬝ᵥ (π ∘ ψs) = 0 := by
    rw [sub_dotProduct, ← dotProduct_mulVec, h, hvis, sub_self]
  rw [← this]; simp [dotProduct, Algebra.smul_def, mul_comm]

omit [IsDomain R] in
/-- ann(δ) is a proper ideal containing a. -/
theorem ann_proper (a : Ideal R) (ha : ∀ r ∈ a, π r = 0) (δ : S) (hδ : δ ≠ 0) :
    Ideal.torsionOf R S δ ≠ ⊤ ∧ a ≤ Ideal.torsionOf R S δ := by
  refine ⟨fun h => hδ ((Ideal.torsionOf_eq_top_iff R δ).mp h), fun r hr => ?_⟩
  simp [Ideal.mem_torsionOf_iff, Algebra.smul_def, ha r hr]
end ForkAlgebra

namespace ForkAlgebra
/-- One-class step: M any R-module, ψ ← χⁿ independent (coordinate distributions may differ), y0 fixed.
Pr[y0 + Σ ψ_i δ_i = 0] ≤ the largest class mass of ψ_l modulo ann(δ_l). -/
theorem class_step {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Countable R]
    [MeasurableSpace R] [MeasurableSingletonClass R] {n : ℕ} (χ : Fin n → Measure R)
    [∀ i, IsProbabilityMeasure (χ i)] (δ : Fin n → M) (y0 : M) (l : Fin n) (ε : ENNReal)
    (hε : ∀ c : R, χ l {x | x - c ∈ Ideal.torsionOf R M (δ l)} ≤ ε) :
    Measure.pi χ {ψ | y0 + ∑ i, ψ i • δ i = 0} ≤ ε := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := l.pos; omega⟩
  have hp := (measurePreserving_piFinSuccAbove χ l).symm
  rw [← hp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    Measure.prod_apply_symm (Set.to_countable _).measurableSet]
  refine (lintegral_mono (g := fun _ => ε) fun y => ?_).trans (by simp)
  have key : ∀ x : R, (∑ i, (MeasurableEquiv.piFinSuccAbove (fun _ => R) l).symm (x, y) i • δ i)
      = x • δ l + ∑ i, y i • δ (l.succAbove i) := by
    intro x
    change ∑ i, (Fin.insertNth (α := fun _ => R) l x y) i • δ i = _
    simp [Fin.sum_univ_succAbove _ l]
  by_cases h : ∃ c : R, y0 + (c • δ l + ∑ i, y i • δ (l.succAbove i)) = 0
  · obtain ⟨c, hc⟩ := h
    refine le_trans (measure_mono fun x hx => ?_) (hε c)
    have hx' := (congrArg (y0 + ·) (key x)).symm.trans hx
    rw [← hc] at hx'
    change x - c ∈ Ideal.torsionOf R M (δ l)
    rw [Ideal.mem_torsionOf_iff, sub_smul, sub_eq_zero]
    simpa using hx'
  · refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := χ l)
    refine Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, ?_⟩
    exact (congrArg (y0 + ·) (key x)).symm.trans hx

/-- Lemma 5(iii): δ ≠ 0 in Sⁿ, S an R/a-algebra; if every class of every proper ideal over a has
mass ≤ ε, then Pr[δ.ψ* = 0] ≤ ε. -/
theorem late_opening_error {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Countable R]
    [MeasurableSpace R] [MeasurableSingletonClass R] {n : ℕ} (χ : Measure R) [IsProbabilityMeasure χ]
    (a : Ideal R) (ha : ∀ r ∈ a, algebraMap R S r = 0) (ε : ENNReal)
    (hG : ∀ I : Ideal R, I ≠ ⊤ → a ≤ I → ∀ c, χ {x | x - c ∈ I} ≤ ε) (δ : Fin n → S) (hδ : δ ≠ 0) :
    Measure.pi (fun _ : Fin n => χ) {ψ | ∑ i, ψ i • δ i = 0} ≤ ε := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hδ
  have := class_step (fun _ => χ) δ 0 l ε (hG _ (ann_proper a ha _ hl).1 (ann_proper a ha _ hl).2)
  simpa using this

/-- Soundness of one late-opening check: W fixed before ψ*, read mod a as w, carried claim eᵀw = u' false. The set of ψ*
for which SOME integral v has Wψ* = v in K and passes eᵀv = u'ψ* in S has mass ≤ ε. -/
theorem merge_soundness {R K S n1 : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [Algebra R S] [Countable R] [Fintype n1]
    [MeasurableSpace R] [MeasurableSingletonClass R] {n : ℕ} (χ : Measure R) [IsProbabilityMeasure χ]
    (a : Ideal R) (ha : ∀ r ∈ a, algebraMap R S r = 0) (ε : ENNReal)
    (hG : ∀ I : Ideal R, I ≠ ⊤ → a ≤ I → ∀ c, χ {x | x - c ∈ I} ≤ ε)
    (W : Matrix n1 (Fin n) K) (w : Matrix n1 (Fin n) S) (hw : Reads R W w) (e : n1 → S)
    (u' : Fin n → S) (hfalse : e ᵥ* w ≠ u') :
    Measure.pi (fun _ : Fin n => χ) {ψ | ∃ v : n1 → R, W *ᵥ (algebraMap R K ∘ ψ) = algebraMap R K ∘ v ∧
      e ⬝ᵥ (algebraMap R S ∘ v) = u' ⬝ᵥ (algebraMap R S ∘ ψ)} ≤ ε := by
  refine le_trans (measure_mono ?_) (late_opening_error χ a ha ε hG _ (sub_ne_zero.mpr hfalse))
  rintro ψ ⟨v, h1, h2⟩
  exact late_opening_switch W w hw ψ v h1 e u' h2

/-- Error bound: δ ≠ 0 in Kⁿ; Pr[δ.ψ* = 0] ≤ largest point mass of χ. -/
theorem point_mass_error {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Countable R] [MeasurableSpace R] [MeasurableSingletonClass R] {n : ℕ} (χ : Measure R)
    [IsProbabilityMeasure χ] (ε : ENNReal) (hε : ∀ c, χ {c} ≤ ε) (δ : Fin n → K) (hδ : δ ≠ 0) :
    Measure.pi (fun _ : Fin n => χ) {ψ | δ ⬝ᵥ (algebraMap R K ∘ ψ) = 0} ≤ ε := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hδ
  have := class_step (fun _ => χ) δ 0 l ε (fun c => by
    convert hε c using 2
    ext x
    simp only [Pi.zero_apply] at hl
    simp [Ideal.mem_torsionOf_iff, hl, sub_eq_zero])
  simpa [dotProduct, Algebra.smul_def, mul_comm] using this
end ForkAlgebra
#print axioms ForkAlgebra.red_unique
#print axioms ForkAlgebra.red_exists
#print axioms ForkAlgebra.den_coprime
#print axioms ForkAlgebra.fold_column_diff
#print axioms ForkAlgebra.cross_kernel
#print axioms ForkAlgebra.clearing_exists
#print axioms ForkAlgebra.short_multiple_solves
#print axioms ForkAlgebra.recompose_switch
#print axioms ForkAlgebra.late_opening_switch
#print axioms ForkAlgebra.late_opening_error
#print axioms ForkAlgebra.point_mass_error
#print axioms ForkAlgebra.merge_soundness
