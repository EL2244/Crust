import Mathlib
import BinaryMultipliers
import SeededPolynomialPin.ThreePointLemma
import SeededPolynomialPin.PinExtensions
import SeededPolynomialPin.MomentSeedCount
import SeededPolynomialPin.RigidSetCount
import SeededPolynomialPin.SeededPolynomialPin
import JohnsonListCount
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

set_option linter.deprecated false
set_option linter.style.haveILetI false
open Polynomial Finset
namespace RowLeaf

/-! ### Soundness, coin 3 -/
section CoinThreeSoundness
variable {F : Type*} [Field F] {G J : Type*} [Fintype G] [Fintype J]

/-- the formula for P on fractions, at a point y of any extension E of F:
Σ kb A(τy) B(1/y) + y Γ(τy) + Σ Ω_j(y) f_j(1/y); a side over νa, 1/y side over νb. -/
noncomputable def form {E : Type*} [Field E] [Algebra F E] (kb : G → F) (A Bq : G → F[X]) (Γ : F[X])
    (Ω n : J → F[X]) (νa νb : F[X]) (τ : F) (y : E) : E :=
  ∑ g, algebraMap F E (kb g) * (aeval (algebraMap F E τ * y) (A g) / aeval (algebraMap F E τ * y) νa)
      * (aeval y⁻¹ (Bq g) / aeval y⁻¹ νb)
    + y * (aeval (algebraMap F E τ * y) Γ / aeval (algebraMap F E τ * y) νa)
    + ∑ j, aeval y (Ω j) * (aeval y⁻¹ (n j) / aeval y⁻¹ νb)

/-- a sent Laurent polynomial P = Y^-(m-1) P', m0 = m-1; ct P = P'.coeff m0. -/
noncomputable def sent {E : Type*} [Field E] [Algebra F E] (m0 : ℕ) (P : F[X]) (y : E) : E :=
  aeval y P / y ^ m0

noncomputable def sc (τ : F) (p : F[X]) : F[X] := p.comp (C τ * X)

/-- (P - P*) ν(τY) Y^R ν(1/Y) Y^(m+r). -/
noncomputable def clr (kb : G → F) (A Bq : G → F[X]) (Γ : F[X]) (Ω n : J → F[X]) (νa νb : F[X])
    (τ : F) (m0 r R : ℕ) (P : F[X]) : F[X] :=
  P * X ^ (r + 1) * sc τ νa * reflect R νb -
   (∑ g, C (kb g) * sc τ (A g) * reflect (R + (m0 + 1) + r) (Bq g)
    + X ^ (m0 + 1 + r + 1) * sc τ Γ * reflect R νb
    + ∑ j, Ω j * sc τ νa * reflect (R + (m0 + 1) + r) (n j))

variable {E : Type*} [Field E] [Algebra F E]

lemma aeval_sc (τ : F) (p : F[X]) (y : E) : aeval y (sc τ p) = aeval (algebraMap F E τ * y) p := by
  simp [sc, aeval_comp]

lemma aeval_reflect {y : E} (hy : y ≠ 0) {N : ℕ} {p : F[X]} (h : p.natDegree ≤ N) :
    aeval y (reflect N p) = y ^ N * aeval y⁻¹ p := by
  letI := invertibleOfNonzero (inv_ne_zero hy)
  have := eval₂_reflect_mul_pow (algebraMap F E) y⁻¹ N p h
  rw [invOf_eq_inv, inv_inv] at this
  rw [aeval_def, aeval_def, ← this, inv_pow]; field_simp

lemma sc_deg (τ : F) (p : F[X]) : (sc τ p).natDegree ≤ p.natDegree := by
  refine natDegree_comp_le.trans ?_
  have : (C τ * X : F[X]).natDegree ≤ 1 := by compute_degree
  nlinarith

lemma refl_deg {N : ℕ} {p : F[X]} (h : p.natDegree ≤ N) : (reflect N p).natDegree ≤ N :=
  natDegree_reflect_le.trans (by omega)

variable {kb : G → F} {A Bq : G → F[X]} {Γ : F[X]} {Ω n : J → F[X]} {νa νb : F[X]} {τ : F}
  {m0 r R : ℕ} {P : F[X]}

lemma aeval_clr (hB : ∀ g, (Bq g).natDegree ≤ R + (m0 + 1) + r)
    (hn : ∀ j, (n j).natDegree ≤ R + (m0 + 1) + r) (hν : νb.natDegree ≤ R) {y : E} (hy : y ≠ 0)
    (ha : aeval (algebraMap F E τ * y) νa ≠ 0) (hb : aeval y⁻¹ νb ≠ 0) :
    aeval y (clr kb A Bq Γ Ω n νa νb τ m0 r R P) = (sent m0 P y - form kb A Bq Γ Ω n νa νb τ y) *
      (aeval (algebraMap F E τ * y) νa * aeval y⁻¹ νb * y ^ (R + (m0 + 1) + r)) := by
  simp only [clr, sent, form, map_sub, map_add, map_mul, map_sum, map_pow, aeval_X, aeval_C, aeval_sc,
    aeval_reflect hy hν, aeval_reflect hy (hB _), aeval_reflect hy (hn _), sub_mul, add_mul, sum_mul]
  generalize aeval y⁻¹ νb = u at hb ⊢
  congr 1
  · field_simp; ring
  congr 1; congr 1
  · refine sum_congr rfl fun g _ => ?_; field_simp
  · field_simp; ring
  · refine sum_congr rfl fun g _ => ?_; field_simp

lemma clr_deg (hA : ∀ g, (A g).natDegree ≤ R + (m0 + 1) + r) (hΓ : Γ.natDegree ≤ R + (m0 + 1) + r)
    (hB : ∀ g, (Bq g).natDegree ≤ R + (m0 + 1) + r)
    (hn : ∀ j, (n j).natDegree ≤ R + (m0 + 1) + r) (hνa : νa.natDegree ≤ R) (hν : νb.natDegree ≤ R)
    (hΩ : ∀ j, (Ω j).natDegree ≤ m0 + 1) (hP : P.natDegree ≤ 2 * m0 + 1) :
    (clr kb A Bq Γ Ω n νa νb τ m0 r R P).natDegree ≤ 2 * (R + (m0 + 1) + r) + 1 := by
  have m3 : ∀ a b c : F[X], (a * b * c).natDegree ≤ a.natDegree + b.natDegree + c.natDegree :=
    fun a b c => natDegree_mul_le.trans (by have := natDegree_mul_le (p := a) (q := b); omega)
  have h1 := sc_deg τ νa
  have h2 := refl_deg hν
  refine (natDegree_sub_le _ _).trans (max_le ((m3 _ _ _).trans ?_) (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ?_ ((m3 _ _ _).trans ?_)) ?_))
  · have := natDegree_mul_le (p := P) (q := X ^ (r + 1)); rw [natDegree_X_pow] at this; omega
  · refine natDegree_sum_le_of_forall_le _ _ fun g _ => (m3 _ _ _).trans ?_
    have := sc_deg τ (A g); have := refl_deg (hB g); have := hA g
    rw [natDegree_C]; omega
  · have := sc_deg τ Γ
    rw [natDegree_X_pow]; omega
  · refine natDegree_sum_le_of_forall_le _ _ fun g _ => (m3 _ _ _).trans ?_
    have := refl_deg (hn g); have := hΩ g
    omega

lemma sc_ne (hτ : τ ≠ 0) {p : F[X]} (hp : p ≠ 0) : sc τ p ≠ 0 := by
  intro h
  apply hp; ext i
  have := congrArg (fun q => q.coeff i) h
  simpa [sc, comp_C_mul_X_coeff, hτ] using this

lemma refl_ne {N : ℕ} {p : F[X]} (hp : p ≠ 0) : reflect N p ≠ 0 := by simpa using hp

/-- y is an indeterminate. -/
def Ind (F : Type*) [Field F] [Algebra F E] (y : E) : Prop := ∀ p : F[X], aeval y p = 0 → p = 0

lemma ind_X : Ind F (RatFunc.X : RatFunc F) := fun p h => by
  rw [RatFunc.aeval_X_left_eq_algebraMap] at h
  exact RatFunc.algebraMap_injective F (by simpa using h)

lemma Ind.ne {y : E} (h : Ind F y) : y ≠ 0 := fun h0 => X_ne_zero (h X (by simpa using h0))
lemma Ind.inv {y : E} (h : Ind F y) : Ind F y⁻¹ := fun p hp => by
  by_contra h0
  exact refl_ne h0 (h _ (by rw [aeval_reflect h.ne le_rfl, hp, mul_zero]))
lemma Ind.sc {y : E} (h : Ind F y) (hτ : τ ≠ 0) : Ind F (algebraMap F E τ * y) := fun p hp => by
  by_contra h0
  exact sc_ne hτ h0 (h _ (by rw [aeval_sc, hp]))

/-- P = P* at an indeterminate iff the cleared polynomial vanishes. -/
lemma clr_zero_iff (hB : ∀ g, (Bq g).natDegree ≤ R + (m0 + 1) + r)
    (hn : ∀ j, (n j).natDegree ≤ R + (m0 + 1) + r) (hν : νb.natDegree ≤ R) {y : E} (hy : Ind F y)
    (hτ : τ ≠ 0) (ha : νa ≠ 0) (hb : νb ≠ 0) :
    clr kb A Bq Γ Ω n νa νb τ m0 r R P = 0 ↔ sent m0 P y = form kb A Bq Γ Ω n νa νb τ y := by
  have h1 : aeval (algebraMap F E τ * y) νa ≠ 0 := fun h => ha (hy.sc hτ _ h)
  have h2 : aeval y⁻¹ νb ≠ 0 := fun h => hb (hy.inv _ h)
  have := aeval_clr (kb := kb) (A := A) (Γ := Γ) (Ω := Ω) (P := P) hB hn hν hy.ne h1 h2
  constructor
  · intro h
    rw [h, map_zero] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right
      (mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero _ hy.ne)))
  · intro h; apply hy; rw [this, h, sub_self, zero_mul]

/-- points of F where a nonzero polynomial over an extension vanishes. -/
lemma roots_le (S : Finset F) {p : E[X]} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d)
    (h : ∀ x ∈ S, p.eval (algebraMap F E x) = 0) : #S ≤ d := by
  classical
  rw [← card_image_of_injective S (algebraMap F E).injective]
  refine (card_le_degree_of_subset_roots fun x hx => ?_).trans hd
  obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
  exact (mem_roots hp).2 (h x hx')

/-- **Coin 3.** If the sent P differs from P* in F(Y), at most 4R+2m+2r+2 coins ξ have ξ = 0,
ν(t1) = 0, ν(t2) = 0 or P(ξ) = P*(ξ). -/
theorem coin3 {ν : F[X]} (hA : ∀ g, (A g).natDegree ≤ R + (m0 + 1) + r)
    (hΓ : Γ.natDegree ≤ R + (m0 + 1) + r) (hB : ∀ g, (Bq g).natDegree ≤ R + (m0 + 1) + r)
    (hn : ∀ j, (n j).natDegree ≤ R + (m0 + 1) + r) (hν0 : ν ≠ 0) (hν : ν.natDegree ≤ R)
    (hΩ : ∀ j, (Ω j).natDegree ≤ m0 + 1) (hP : P.natDegree ≤ 2 * m0 + 1) (hτ : τ ≠ 0)
    (hne : sent m0 P (RatFunc.X : RatFunc F) ≠ form kb A Bq Γ Ω n ν ν τ RatFunc.X)
    (S : Finset F) (hS : ∀ ξ ∈ S, ξ = 0 ∨ ν.eval (τ * ξ) = 0 ∨ ν.eval ξ⁻¹ = 0 ∨
      sent m0 P ξ = form kb A Bq Γ Ω n ν ν τ ξ) :
    #S ≤ 4 * R + 2 * (m0 + 1) + 2 * r + 2 := by
  have h0 := mt (clr_zero_iff hB hn hν ind_X hτ hν0 hν0).1 hne
  have hd := clr_deg (kb := kb) (τ := τ) hA hΓ hB hn hν hν hΩ hP
  set Gp := clr kb A Bq Γ Ω n ν ν τ m0 r R P with hG
  apply roots_le (E := F) S (p := X * (sc τ ν * (reflect R ν * Gp)))
    (mul_ne_zero X_ne_zero (mul_ne_zero (sc_ne hτ hν0) (mul_ne_zero (refl_ne hν0) h0)))
  · have := natDegree_mul_le (p := reflect R ν) (q := Gp)
    have := natDegree_mul_le (p := sc τ ν) (q := reflect R ν * Gp)
    have := natDegree_mul_le (p := X) (q := sc τ ν * (reflect R ν * Gp))
    have := sc_deg τ ν; have := refl_deg hν
    rw [natDegree_X] at *; omega
  · intro ξ hξ
    change aeval ξ _ = 0
    by_cases h1 : ξ = 0; · simp [h1]
    by_cases h2 : aeval (algebraMap F F τ * ξ) ν = 0; · simp only [map_mul, aeval_sc, h2]; simp
    by_cases h3 : aeval ξ⁻¹ ν = 0; · simp only [map_mul, aeval_reflect h1 hν, h3]; simp
    have h4 := (((hS ξ hξ).resolve_left h1).resolve_left h2).resolve_left h3
    simp only [map_mul, hG, aeval_clr hB hn hν h1 h2 h3, h4]; simp

/-! ### Soundness, coin 2: the two expansions -/
lemma form_congr {A' : G → F[X]} {Γ' νa' : F[X]} {y : E} (hy : Ind F y) (hτ : τ ≠ 0) (ha : νa ≠ 0)
    (ha' : νa' ≠ 0) (hA : ∀ g, A g * νa' = A' g * νa) (hΓ : Γ * νa' = Γ' * νa) :
    form kb A Bq Γ Ω n νa νb τ y = form kb A' Bq Γ' Ω n νa' νb τ y := by
  have key : ∀ p p' : F[X], p * νa' = p' * νa →
      aeval (algebraMap F E τ * y) p / aeval (algebraMap F E τ * y) νa
       = aeval (algebraMap F E τ * y) p' / aeval (algebraMap F E τ * y) νa' := fun p p' h => by
    rw [div_eq_div_iff (fun h => ha (hy.sc hτ _ h)) (fun h => ha' (hy.sc hτ _ h)), ← map_mul, h, map_mul]
  simp only [form, key _ _ (hA _), key _ _ hΓ]

/-- (i): the leading coefficient at the pole Y = α/τ. -/
lemma pole (h : clr kb A Bq Γ Ω n νa νb τ m0 r R P = 0) (hτ : τ ≠ 0) {α : E} (hα : aeval α νa = 0) :
    ∑ g, algebraMap F E (kb g) * aeval α (A g) *
        aeval (α / algebraMap F E τ) (reflect (R + (m0 + 1) + r) (Bq g))
      + (α / algebraMap F E τ) ^ (m0 + 1 + r + 1) * aeval α Γ *
        aeval (α / algebraMap F E τ) (reflect R νb) = 0 := by
  have h1 : algebraMap F E τ * (α / algebraMap F E τ) = α := by
    have : algebraMap F E τ ≠ 0 := by simpa using hτ
    field_simp
  have := congrArg (aeval (α / algebraMap F E τ)) h
  simp only [clr, map_sub, map_add, map_mul, map_sum, map_pow, aeval_X, aeval_C, aeval_sc, h1, hα,
    mul_zero, zero_mul, sum_const_zero, add_zero, zero_sub, map_zero, neg_eq_zero] at this
  exact this

lemma ct_pair (M : ℕ) (p : F[X]) (σ : PowerSeries F) :
    PowerSeries.coeff M ((reflect M p : F[X]) * σ : PowerSeries F)
      = ∑ i ∈ range (M + 1), p.coeff i * PowerSeries.coeff i σ := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [Polynomial.coeff_coe, coeff_reflect, revAt_le (by omega), mul_comm]
  congr 2; omega

/-- (ii): a side Laurent (denominator T^r), 1/Y side read in F((1/Y)): σ = T^r · series. -/
lemma ct_formula (E : Type*) [Field E] [Algebra F E] [Algebra (PowerSeries F) E]
    [IsScalarTower F (PowerSeries F) E] [IsFractionRing (PowerSeries F) E] {ν : F[X]} (hB : ∀ g, (Bq g).natDegree ≤ R + (m0 + 1) + r)
    (hn : ∀ j, (n j).natDegree ≤ R + (m0 + 1) + r) (hν : ν.natDegree ≤ R) (hν0 : ν ≠ 0) (hτ : τ ≠ 0)
    (hA : ∀ g, (A g).natDegree ≤ m0 + 2 * r) (hΓ : Γ.natDegree ≤ m0 + 2 * r)
    (hΩ : ∀ j, (Ω j).natDegree ≤ m0 + 1) (hP : P.natDegree ≤ 2 * m0 + 1)
    (σB : G → PowerSeries F) (σ : J → PowerSeries F)
    (hσB : ∀ g, σB g * ν = (X ^ r * Bq g : F[X])) (hσ : ∀ j, σ j * ν = (X ^ r * n j : F[X]))
    (h : clr kb A Bq Γ Ω n (X ^ r) ν τ m0 r R P = 0) :
    τ ^ r * P.coeff m0 =
      ∑ g, kb g * ∑ i ∈ range (m0 + 1 + 2 * r), τ ^ i * ((A g).coeff i * PowerSeries.coeff i (σB g))
      + (X * sc τ Γ).coeff r
      + τ ^ r * ∑ j, ∑ i ∈ range (m0 + 2), (Ω j).coeff i * PowerSeries.coeff (r + i) (σ j) := by
  let ι := algebraMap (PowerSeries F) E
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let s : E := ι PowerSeries.X
  have hs : ∀ p : F[X], ι (p : PowerSeries F) = aeval s p := fun p => by
    rw [aeval_algebraMap_apply, ← eval₂_C_X_eq_coe]; rfl
  have hi : Ind F s := fun p hp => by
    rw [← hs, ← map_zero ι] at hp
    exact Polynomial.coe_eq_zero_iff.1 (hι hp)
  have e1 := (clr_zero_iff hB hn hν hi.inv hτ (pow_ne_zero _ X_ne_zero) hν0).1 h
  have hv : aeval s ν ≠ 0 := fun h => hν0 (hi _ h)
  have hs0 := hi.ne
  have hq : ∀ (σ : PowerSeries F) (p : F[X]), σ * ν = (X ^ r * p : F[X]) →
      aeval s p / aeval s ν = ι σ / s ^ r := fun σ p h => by
    have := congrArg ι h
    rw [map_mul, hs, hs, map_mul, map_pow, aeval_X] at this
    rw [div_eq_div_iff hv (pow_ne_zero _ hs0), this, mul_comm]
  have hτ' : algebraMap F E τ ≠ 0 := by simpa using hτ
  set M := m0 + 1 + 2 * r with hM
  have hC : ∀ a : F, ι (PowerSeries.C a) = algebraMap F E a := fun a =>
    (IsScalarTower.algebraMap_apply F (PowerSeries F) E a).symm
  have d1 : ∀ g, (sc τ (A g)).natDegree ≤ M := fun g => by have := sc_deg τ (A g); have := hA g; omega
  have d2 : (X * sc τ Γ).natDegree ≤ M + r := by
    have := sc_deg τ Γ; have := natDegree_mul_le (p := X) (q := sc τ Γ); rw [natDegree_X] at this; omega
  have d3 : ∀ j, (X ^ r * Ω j).natDegree ≤ M := fun j => by
    have := hΩ j; have := natDegree_mul_le (p := X ^ r) (q := Ω j); rw [natDegree_X_pow] at this; omega
  have d4 : P.natDegree ≤ M + m0 := by omega
  have e2 : PowerSeries.C (τ ^ r) * (reflect (M + m0) P : F[X]) =
      ∑ g, PowerSeries.C (kb g) * ((reflect M (sc τ (A g)) : F[X]) * σB g)
      + (reflect (M + r) (X * sc τ Γ) : F[X])
      + PowerSeries.C (τ ^ r) * ∑ j, (reflect M (X ^ r * Ω j) : F[X]) * σ j := by
    apply hι
    simp only [sent, form, inv_inv, hq _ _ (hσB _), hq _ _ (hσ _), map_pow, aeval_X] at e1
    rw [div_eq_iff (pow_ne_zero _ (inv_ne_zero hs0))] at e1
    simp only [map_add, map_mul, map_sum, map_pow, hC, hs, aeval_reflect hs0 (d1 _), aeval_reflect hs0 d2,
      aeval_reflect hs0 (d3 _), aeval_reflect hs0 d4, aeval_sc, aeval_X, e1, add_mul, mul_add, sum_mul,
      mul_sum, mul_pow, inv_pow]
    congr 1; congr 1
    · refine sum_congr rfl fun g _ => ?_; field_simp; ring
    · field_simp; ring
    · refine sum_congr rfl fun g _ => ?_; field_simp; ring
  have e3 := congrArg (PowerSeries.coeff M) e2
  simp only [map_add, map_sum, PowerSeries.coeff_C_mul, ct_pair, Polynomial.coeff_coe, coeff_reflect,
    revAt_le (Nat.le_add_right M _), Nat.add_sub_cancel_left] at e3
  rw [e3]
  congr 2
  · refine sum_congr rfl fun g _ => ?_
    rw [sum_range_succ, coeff_eq_zero_of_natDegree_lt (by have := sc_deg τ (A g); have := hA g; omega),
      zero_mul, add_zero]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sc, comp_C_mul_X_coeff]; ring
  · refine sum_congr rfl fun j _ => ?_
    rw [show M + 1 = r + (m0 + 2 + r) by omega, sum_range_add, sum_range_add, sum_eq_zero, zero_add,
      sum_eq_zero (s := range r), add_zero]
    · simp only [add_comm r, coeff_X_pow_mul]
    · intro i _
      rw [add_comm r, coeff_X_pow_mul, coeff_eq_zero_of_natDegree_lt (by have := hΩ j; omega), zero_mul]
    · intro i hi
      rw [coeff_X_pow_mul', if_neg (by have := mem_range.1 hi; omega), zero_mul]

/-- dichotomy (i)/(ii): a common pole α ≠ 0 of largest order, or all fractions are Laurent. -/
lemma reduce {I : Type*} [Fintype I] [IsAlgClosed E] [Algebra.IsIntegral F E] (x : I → F[X])
    {ν : F[X]} (hν : ν ≠ 0) (hX : ¬ X ^ (r + 1) ∣ ν) :
    (∃ (ν1 : F[X]) (x1 : I → F[X]) (α : E), ν1 ≠ 0 ∧ α ≠ 0 ∧ aeval α ν1 = 0 ∧
      (∀ i, x i * ν1 = x1 i * ν) ∧ ∃ i, aeval α (x1 i) ≠ 0) ∨
    ∃ x1 : I → F[X], ∀ i, x i * X ^ r = x1 i * ν := by
  classical
  obtain ⟨g, hg, h1⟩ := Finset.extract_gcd (s := (univ : Finset (Option I))) (fun o => o.elim ν x)
    univ_nonempty
  set d := univ.gcd fun o : Option I => o.elim ν x
  have e0 : ν = d * g none := hg none (mem_univ _)
  have e1 : ∀ i, x i = d * g (some i) := fun i => hg (some i) (mem_univ _)
  have g0 : g none ≠ 0 := fun h => hν (by rw [e0, h, mul_zero])
  obtain ⟨ν2, h2, h3⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ g0 0
  simp only [map_zero, sub_zero] at h2 h3
  set e := rootMultiplicity 0 (g none)
  by_cases hd : ν2.degree = 0
  · right
    have he : e ≤ r := by
      by_contra hc
      exact hX (((pow_dvd_pow X (by omega)).trans (Dvd.intro _ h2.symm)).trans (Dvd.intro_left _ e0.symm))
    obtain ⟨u, hu⟩ := (isUnit_iff_degree_eq_zero.2 hd).exists_right_inv
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
    refine ⟨fun i => g (some i) * X ^ t * u, fun i => ?_⟩
    have : ν = d * (X ^ e * ν2) := by rw [← h2, ← e0]
    rw [this, e1 i]
    linear_combination (-(d * g (some i) * X ^ (e + t))) * hu
  · left
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero E ν2 hd
    have hα1 : aeval α (g none) = 0 := by rw [h2, map_mul, hα, mul_zero]
    refine ⟨g none, fun i => g (some i), α, g0, ?_, hα1, fun i => ?_, ?_⟩
    · rintro rfl
      apply h3
      rw [X_dvd_iff]
      rw [← coeff_zero_eq_aeval_zero'] at hα
      simpa using hα
    · linear_combination (g none) * e1 i - (g (some i)) * e0
    · by_contra hc
      push Not at hc
      have : minpoly F α ∣ univ.gcd g := Finset.dvd_gcd fun o _ => by
        cases o with
        | none => exact minpoly.dvd F α hα1
        | some i => exact minpoly.dvd F α (hc i)
      rw [h1] at this
      exact minpoly.not_isUnit F α (isUnit_of_dvd_one this)

lemma pow_roots (S : Finset F) {N : ℕ} (c0 : E) (v : Fin N → E) (c : Fin N) (hc : v c ≠ 0)
    (h : ∀ x ∈ S, c0 + ∑ c : Fin N, algebraMap F E x ^ (c.1 + 1) * v c = 0) : #S ≤ N := by
  apply roots_le S (p := C c0 + ∑ c : Fin N, monomial (c.1 + 1) (v c))
  · intro h0
    have := congrArg (fun q => q.coeff (c.1 + 1)) h0
    simp [coeff_monomial, Fin.val_inj] at this
    exact hc this
  · refine natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun c _ => ?_)
    exact (natDegree_monomial_le _).trans c.2
  · intro x hx
    simpa [eval_finset_sum, mul_comm] using h x hx

/-- T^r n/ν is a power series: the T-adic expansion exists. -/
lemma exists_series {ν : F[X]} (hν : ν ≠ 0) (hX : ¬ X ^ (r + 1) ∣ ν) (p : F[X]) :
    ∃ σ : PowerSeries F, σ * ν = (X ^ r * p : F[X]) := by
  obtain ⟨ν2, h2, h3⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hν 0
  simp only [map_zero, sub_zero] at h2 h3
  generalize rootMultiplicity 0 ν = e at h2
  have he : e ≤ r := by
    by_contra hc
    exact hX ((pow_dvd_pow X (by omega)).trans (Dvd.intro _ h2.symm))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
  have hu := PowerSeries.mul_inv_cancel (ν2 : PowerSeries F) (by simpa [X_dvd_iff] using h3)
  refine ⟨(X ^ t * p : F[X]) * (ν2 : PowerSeries F)⁻¹, ?_⟩
  rw [h2]; push_cast
  linear_combination (PowerSeries.X ^ (e + t) * p) * hu
end CoinThreeSoundness

/-! ### densities -/
section dens
open Classical in
/-- Pr[p] ≤ b/q. -/
def Dn {W : Type*} [Fintype W] (p : W → Prop) (q b : ℕ) : Prop :=
  #{ω | p ω} * q ≤ b * Fintype.card W
variable {W V : Type*} [Fintype W] [Fintype V]

lemma Dn.union {p p' s : W → Prop} {q a b : ℕ} (h : Dn p q a) (h' : Dn p' q b)
    (hs : ∀ ω, s ω → p ω ∨ p' ω) : Dn s q (a + b) := by
  classical
  unfold Dn at *
  rw [add_mul]
  refine le_trans ?_ (add_le_add h h')
  rw [← add_mul]
  gcongr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro ω; simpa using hs ω

lemma Dn.mono {p : W → Prop} {q a b : ℕ} (h : Dn p q a) (hab : a ≤ b) : Dn p q b :=
  le_trans h (by gcongr)

/-- fix the other coins. -/
lemma Dn.fix [Nonempty V] {p : W → Prop} {q b : ℕ} (get : W → V) (upd : W → V → W)
    (l1 : ∀ ω a, get (upd ω a) = a) (l2 : ∀ ω a, upd (upd ω a) (get ω) = ω)
    (h : ∀ ω, Dn (fun a => p (upd ω a)) q b) : Dn p q b := by
  classical
  have e : ∑ x : W × V, (if p x.1 then 1 else 0) = ∑ x : W × V, (if p (upd x.1 x.2) then 1 else 0) :=
    (Equiv.sum_comp (Function.Involutive.toPerm (fun x : W × V => (upd x.1 x.2, get x.1))
      (fun x => by simp [l1, l2])) (fun x => if p x.1 then 1 else 0)).symm
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type] at e
  simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum, sum_boole,
    Nat.cast_id] at e
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V))
  unfold Dn at h
  have := sum_le_sum (s := univ) fun ω _ => h ω
  simp only [← sum_mul, sum_const, card_univ, smul_eq_mul] at this
  rw [← mul_assoc]
  convert this using 1
  · congr 1
  · ring

lemma Dn.of_card {p : V → Prop} {b : ℕ} (h : ∀ S : Finset V, (∀ a ∈ S, p a) → #S ≤ b) :
    Dn p (Fintype.card V) b := by
  unfold Dn; gcongr; apply h; simp
end dens

/-! ### Soundness, coin 2 -/
section CoinTwoSoundness
variable {F : Type*} [Field F] {G J Ln Eq : Type*} [Fintype G] [Fintype J] [Fintype Ln] [Fintype Eq]
  [DecidableEq Ln] {nc nd np nθ : ℕ}

/-- weights L_l on lanes, Z on the mask row (index none). -/
noncomputable def wt (h : Ln → F) : Option Ln → F[X]
  | none => Lagrange.nodal univ h
  | some l => Lagrange.basis univ h l

/-- Σ_c u_c Σ_o wt_o(ζ) x_(o,c). -/
noncomputable def comb {M : Type*} [AddCommMonoid M] [Module F M] (h : Ln → F) (ζ : F) (u : Fin nc → F)
    (x : Option Ln → Fin nc → M) : M := ∑ c, ∑ o, (u c * (wt h o).eval ζ) • x o c

lemma wt_deg {h : Ln → F} (hh : Function.Injective h) (o : Option Ln) :
    (wt h o).natDegree ≤ Fintype.card Ln := by
  cases o with
  | none => simp [wt, Lagrange.natDegree_nodal]
  | some l => simp [wt, Lagrange.natDegree_basis hh.injOn (mem_univ l)]

lemma wt_eval {h : Ln → F} (hh : Function.Injective h) (l : Ln) (o : Option Ln) :
    (wt h o).eval (h l) = if o = some l then 1 else 0 := by
  cases o with
  | none => simp [wt, Lagrange.eval_nodal_at_node]
  | some l' =>
    by_cases e : l' = l
    · simp [wt, e, Lagrange.eval_basis_self hh.injOn (mem_univ l)]
    · simp [wt, e, Lagrange.eval_basis_of_ne e (mem_univ l)]

lemma comb_map {M N : Type*} [AddCommMonoid M] [Module F M] [AddCommMonoid N] [Module F N]
    (f : M →ₗ[F] N) (h : Ln → F) (ζ : F) (u : Fin nc → F) (x : Option Ln → Fin nc → M) :
    f (comb h ζ u x) = comb h ζ u fun o c => f (x o c) := by simp [comb]

lemma comb_mul {h : Ln → F} {ζ : F} {u : Fin nc → F} {x x' : Option Ln → Fin nc → F[X]} {a b : F[X]}
    (H : ∀ o c, x o c * a = x' o c * b) : comb h ζ u x * a = comb h ζ u x' * b := by
  simp only [comb, sum_mul, smul_mul_assoc, H]

lemma comb_deg {h : Ln → F} {ζ : F} {u : Fin nc → F} {x : Option Ln → Fin nc → F[X]} {d : ℕ}
    (H : ∀ o c, (x o c).natDegree ≤ d) : (comb h ζ u x).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_sum_le_of_forall_le _ _ fun o _ =>
    (natDegree_smul_le _ _).trans (H o c)

/-- the same combination as a polynomial in ζ. -/
noncomputable def combP (h : Ln → F) (u : Fin nc → F) (x : Option Ln → Fin nc → F) : F[X] :=
  ∑ c, ∑ o, (u c * x o c) • wt h o

lemma combP_eval (h : Ln → F) (ζ : F) (u : Fin nc → F) (x : Option Ln → Fin nc → F) :
    (combP h u x).eval ζ = comb h ζ u x := by
  simp [combP, comb, eval_finset_sum, mul_right_comm]

lemma combP_deg {h : Ln → F} (hh : Function.Injective h) (u : Fin nc → F) (x : Option Ln → Fin nc → F) :
    (combP h u x).natDegree ≤ Fintype.card Ln :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_sum_le_of_forall_le _ _ fun o _ =>
    (natDegree_smul_le _ _).trans (wt_deg hh o)

lemma comb_node {h : Ln → F} (hh : Function.Injective h) (l : Ln) (u : Fin nc → F)
    (x : Option Ln → Fin nc → F) : comb h (h l) u x = ∑ c, u c * x (some l) c := by
  simp [comb, wt_eval hh]

/-- coins (ζ, τ, κ, γ, θ). -/
structure Co (F : Type*) (nθ : ℕ) where
  (ζ τ κ γ : F)
  θ : Fin nθ → F
deriving Fintype

/-- everything fixed before coin 2. Components are n/ν; σ = T^r n/ν as a series, so the extracted
value of slot j is coeff (r+j) σ. m = m0+1. -/
structure Data (F : Type*) [Field F] (G J Ln Eq : Type*) [Fintype G] [Fintype J] [Fintype Ln]
    [Fintype Eq] [DecidableEq Ln] (nc nd np nθ : ℕ) where
  (m0 r R dθ dq : ℕ)
  h : Ln → F
  hh : Function.Injective h
  ν : F[X]
  na : Option Ln → Fin nc → F[X]
  nb : Option Ln → Fin nd → F[X]
  nf : J → F[X]
  σa : Option Ln → Fin nc → PowerSeries F
  σb : Option Ln → Fin nd → PowerSeries F
  σf : J → PowerSeries F
  hν0 : ν ≠ 0
  hν : ν.natDegree ≤ R
  hX : ¬ X ^ (r + 1) ∣ ν
  da : ∀ o c, (na o c).natDegree < ν.natDegree + (m0 + 1) + r
  db : ∀ o c, (nb o c).natDegree < ν.natDegree + (m0 + 1) + r
  df : ∀ j, (nf j).natDegree < ν.natDegree + (m0 + 1) + r
  hσa : ∀ o c, σa o c * ν = (X ^ r * na o c : F[X])
  hσb : ∀ o c, σb o c * ν = (X ^ r * nb o c : F[X])
  hσf : ∀ j, σf j * ν = (X ^ r * nf j : F[X])
  /-- gate g: pack, β_u, linear forms A_g, B_g, value of C_g(l,j) on the extracted values -/
  pk : G → Fin np
  β : G → F
  A : G → Fin nc → F
  B : G → Fin nd → F
  Cv : G → Ln → ℕ → F
  /-- the stored quotients, glue errors and their monomials -/
  Q : Fin np → ℕ → F[X]
  dQ : ∀ p j, (Q p j).natDegree ≤ dq
  err : Eq → F
  mon : Eq → (Fin nθ →₀ ℕ)
  hmon : Function.Injective mon
  hmon0 : ∀ e, mon e ≠ 0
  dmon : ∀ e, (mon e).sum (fun _ i => i) ≤ dθ
  /-- Om (degree < m, coin-dependent), pad weights (eps_a, Y^m eps_a, 1; fixed), pub -/
  Om : Co F nθ → J → F[X]
  dOm : ∀ ω j, (Om ω j).natDegree ≤ m0
  Pd : J → F[X]
  dPd : ∀ j, (Pd j).natDegree ≤ m0 + 1
  pub : Co F nθ → F
  hOm : ∀ ω, ∑ j, ∑ i ∈ range (m0 + 1), (Om ω j).coeff i * PowerSeries.coeff (r + i) (σf j) - pub ω
    = ∑ i ∈ range (m0 + 1), ω.τ ^ i *
        (∑ g, ω.κ ^ ((pk g).1 + 1) * β g * ∑ l, (wt h (some l)).eval ω.ζ * Cv g l i
          + ∑ p : Fin np, ω.κ ^ (p.1 + 1) * ((wt h none).eval ω.ζ * (Q p i).eval ω.ζ))
      + ∑ e, (∏ v, ω.θ v ^ mon e v) * err e

namespace Data
variable (d : Data F G J Ln Eq nc nd np nθ)

def kb (ω : Co F nθ) (g : G) : F := ω.κ ^ ((d.pk g).1 + 1) * d.β g
def gam (ω : Co F nθ) (c : Fin nc) : F := ω.γ ^ (c.1 + 1)

/-- P*(y). -/
noncomputable def Pstar (ω : Co F nθ) {E : Type*} [Field E] [Algebra F E] (y : E) : E :=
  form (d.kb ω) (fun g => comb d.h ω.ζ (d.A g) d.na) (fun g => comb d.h ω.ζ (d.B g) d.nb)
    (comb d.h ω.ζ (gam ω) d.na) (fun j => d.Om ω j + d.Pd j) d.nf d.ν d.ν ω.τ y

/-- error of gate g at (l,j) on the extracted values. -/
noncomputable def gerr (g : G) (l : Ln) (j : ℕ) : F :=
  (∑ c, d.A g c * PowerSeries.coeff (d.r + j) (d.σa (some l) c)) *
    (∑ c, d.B g c * PowerSeries.coeff (d.r + j) (d.σb (some l) c)) + d.Cv g l j

/-- coin 2 is bad: τ ≠ 0 and P* is a Laurent polynomial of the sent shape with ct = pub. -/
def Bad (ω : Co F nθ) : Prop := ω.τ ≠ 0 ∧ ∃ P : F[X], P.natDegree ≤ 2 * d.m0 + 1 ∧
  P.coeff d.m0 = d.pub ω ∧ sent d.m0 P (RatFunc.X : RatFunc F) = d.Pstar ω RatFunc.X

lemma dB (ω : Co F nθ) (u : Fin nd → F) : (comb d.h ω.ζ u d.nb).natDegree ≤ d.R + (d.m0 + 1) + d.r :=
  comb_deg fun o c => by have := d.db o c; have := d.hν; omega
lemma dA (ω : Co F nθ) (u : Fin nc → F) : (comb d.h ω.ζ u d.na).natDegree ≤ d.R + (d.m0 + 1) + d.r :=
  comb_deg fun o c => by have := d.da o c; have := d.hν; omega
lemma dn (j : J) : (d.nf j).natDegree ≤ d.R + (d.m0 + 1) + d.r := by
  have := d.df j; have := d.hν; omega
lemma dΩ (ω : Co F nθ) (j : J) : (d.Om ω j + d.Pd j).natDegree ≤ d.m0 + 1 :=
  natDegree_add_le_of_degree_le (by have := d.dOm ω j; omega) (d.dPd j)

lemma clr_of {ω : Co F nθ} (hτ : ω.τ ≠ 0) {P ν1 : F[X]} {x1 : Option Ln × Fin nc → F[X]} (h1 : ν1 ≠ 0)
    (hx : ∀ i : Option Ln × Fin nc, d.na i.1 i.2 * ν1 = x1 i * d.ν)
    (h : sent d.m0 P (RatFunc.X : RatFunc F) = d.Pstar ω RatFunc.X) :
    clr (d.kb ω) (fun g => comb d.h ω.ζ (d.A g) fun o c => x1 (o, c)) (fun g => comb d.h ω.ζ (d.B g) d.nb)
      (comb d.h ω.ζ (gam ω) fun o c => x1 (o, c)) (fun j => d.Om ω j + d.Pd j) d.nf ν1 d.ν ω.τ
      d.m0 d.r d.R P = 0 := by
  rw [clr_zero_iff (fun g => d.dB ω _) d.dn d.hν ind_X hτ h1 d.hν0, h, Pstar]
  exact form_congr ind_X hτ d.hν0 h1 (fun g => comb_mul fun o c => hx (o, c))
    (comb_mul fun o c => hx (o, c))

variable [Fintype F]

omit [Fintype F] in
/-- the pole parts at the lane points. -/
lemma pole_parts {E : Type*} [Field E] [Algebra F E] {ν1 : F[X]} {x1 : Option Ln × Fin nc → F[X]} {α : E}
    (h1 : ν1 ≠ 0) (hα : α ≠ 0) (hr : aeval α ν1 = 0)
    (hx : ∀ i : Option Ln × Fin nc, d.na i.1 i.2 * ν1 = x1 i * d.ν) {o0 : Option Ln} {c0 : Fin nc}
    (h0 : aeval α (x1 (o0, c0)) ≠ 0) :
    ∃ S0 : E[X], S0 ≠ 0 ∧ S0.natDegree ≤ Fintype.card Ln ∧ ∀ (ω : Co F nθ) (T : Finset F),
      (∀ a ∈ T, (ω.τ ≠ 0 ∧ ∃ P : F[X], sent d.m0 P (RatFunc.X : RatFunc F) = d.Pstar {ω with γ := a} RatFunc.X) ∧
        aeval (α⁻¹ * algebraMap F E ω.τ) d.ν ≠ 0 ∧ S0.eval (algebraMap F E ω.ζ) ≠ 0) → #T ≤ nc := by
  let S : Fin nc → E[X] := fun c => ∑ o, C (aeval α (x1 (o, c))) * (wt d.h o).map (algebraMap F E)
  have hS : ∀ c (ζ : F), (S c).eval (algebraMap F E ζ)
      = ∑ o, aeval α (x1 (o, c)) * algebraMap F E ((wt d.h o).eval ζ) := fun c ζ => by
    simp only [S, eval_finset_sum, eval_mul, eval_C, eval_map, eval₂_at_apply]
  have hS0 : S c0 ≠ 0 := by
    intro h
    have hl : ∀ l, aeval α (x1 (some l, c0)) = 0 := fun l => by
      have := hS c0 (d.h l)
      simpa [h, wt_eval d.hh, apply_ite (algebraMap F E)] using this.symm
    cases o0 with
    | some l => exact h0 (hl l)
    | none =>
      simp [S, Fintype.sum_option, hl, h0, wt, Lagrange.nodal_ne_zero] at h
  refine ⟨S c0, hS0, ?_, fun ω T hT => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun o _ => (natDegree_C_mul_le _ _).trans ?_
    simpa using wt_deg d.hh o
  · rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    obtain ⟨⟨hτ, -⟩, hv, hs⟩ := hT a ha
    set y := α / algebraMap F E ω.τ with hy
    have hy0 : y ≠ 0 := div_ne_zero hα (by simpa using hτ)
    refine pow_roots T (∑ g, algebraMap F E (d.kb ω g) * aeval α (comb d.h ω.ζ (d.A g) fun o c => x1 (o, c)) *
        aeval y (reflect (d.R + (d.m0 + 1) + d.r) (comb d.h ω.ζ (d.B g) d.nb)))
      (fun c => y ^ (d.m0 + 1 + d.r + 1) * (S c).eval (algebraMap F E ω.ζ) * aeval y (reflect d.R d.ν)) c0 ?_ ?_
    · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hy0) hs) ?_
      rw [aeval_reflect hy0 d.hν, hy, inv_div, div_eq_inv_mul _ α]
      exact mul_ne_zero (pow_ne_zero _ hy0) hv
    · intro x hx'
      obtain ⟨⟨-, P, hP⟩, -⟩ := hT x hx'
      have := pole (d.clr_of (ω := {ω with γ := x}) hτ h1 hx hP) hτ hr
      rw [← this]
      congr 1
      simp only [hS, comb, gam, map_sum, map_smul, Algebra.smul_def, map_mul, map_pow, mul_sum, sum_mul, hy,
        AlgHom.commutes]
      refine sum_congr rfl fun c _ => sum_congr rfl fun o _ => ?_
      ring

omit [Fintype F] in
lemma tau_roots {E : Type*} [Field E] [Algebra F E] {α : E} (hα : α ≠ 0) (T : Finset F)
    (hT : ∀ x ∈ T, aeval (α⁻¹ * algebraMap F E x) d.ν = 0) : #T ≤ d.R :=
  roots_le T (sc_ne (inv_ne_zero hα) (Polynomial.map_ne_zero (f := algebraMap F E) d.hν0))
    ((sc_deg _ _).trans (by simpa using d.hν)) fun x hx => by simpa [sc, eval_comp] using hT x hx

/-- some pole part is nonzero: the bad event of coin 2 has density at most (R + |Ln| + nc)/|F|. -/
lemma case_pole {E : Type*} [Field E] [Algebra F E] {ν1 : F[X]} {x1 : Option Ln × Fin nc → F[X]} {α : E}
    (h1 : ν1 ≠ 0) (hα : α ≠ 0) (hr : aeval α ν1 = 0)
    (hx : ∀ i : Option Ln × Fin nc, d.na i.1 i.2 * ν1 = x1 i * d.ν) {o0 : Option Ln} {c0 : Fin nc}
    (h0 : aeval α (x1 (o0, c0)) ≠ 0) :
    Dn d.Bad (Fintype.card F) (d.R + (Fintype.card Ln + nc)) := by
  obtain ⟨S0, s1, s2, s3⟩ := d.pole_parts h1 hα hr hx h0
  have D1 : Dn (fun ω : Co F nθ => aeval (α⁻¹ * algebraMap F E ω.τ) d.ν = 0) (Fintype.card F) d.R :=
    Dn.fix (·.τ) (fun ω a => {ω with τ := a}) (fun _ _ => rfl) (fun _ _ => rfl) fun ω =>
      Dn.of_card (d.tau_roots hα)
  have D2 : Dn (fun ω : Co F nθ => S0.eval (algebraMap F E ω.ζ) = 0) (Fintype.card F) (Fintype.card Ln) :=
    Dn.fix (·.ζ) (fun ω a => {ω with ζ := a}) (fun _ _ => rfl) (fun _ _ => rfl) fun ω =>
      Dn.of_card fun T hT => roots_le T s1 s2 hT
  have D3 : Dn (fun ω : Co F nθ => d.Bad ω ∧ aeval (α⁻¹ * algebraMap F E ω.τ) d.ν ≠ 0 ∧
      S0.eval (algebraMap F E ω.ζ) ≠ 0) (Fintype.card F) nc :=
    Dn.fix (·.γ) (fun ω a => {ω with γ := a}) (fun _ _ => rfl) (fun _ _ => rfl) fun ω =>
      Dn.of_card fun T hT => s3 ω T fun a ha => by
        obtain ⟨⟨hτ, P, -, -, hP⟩, h⟩ := hT a ha
        exact ⟨⟨hτ, P, hP⟩, h⟩
  exact D1.union (D2.union D3 fun _ => id) fun ω h => by tauto

noncomputable def ab (p : Fin np) (i : ℕ) : F[X] := ∑ g with d.pk g = p, d.β g •
  (combP d.h (d.A g) (fun o c => PowerSeries.coeff i (d.σa o c)) *
   combP d.h (d.B g) (fun o c => PowerSeries.coeff i (d.σb o c)))
noncomputable def cq (p : Fin np) (j : ℕ) : F[X] :=
  ∑ g with d.pk g = p, d.β g • ∑ l, d.Cv g l j • wt d.h (some l) + wt d.h none * d.Q p j
/-- τ^r Σ_j τ^j Ψ_pj(ζ) as a polynomial in τ. -/
noncomputable def Phi (p : Fin np) (ζ : F) : F[X] :=
  ∑ i ∈ range (d.m0 + 1 + 2 * d.r), monomial i ((d.ab p i).eval ζ)
    + ∑ j ∈ range (d.m0 + 1), monomial (d.r + j) ((d.cq p j).eval ζ)

omit [Fintype F] in
/-- τ^r (ct P* - pub) expanded. -/
lemma ct_eq0 {x1 : Option Ln × Fin nc → F[X]}
    (hx : ∀ i : Option Ln × Fin nc, d.na i.1 i.2 * X ^ d.r = x1 i * d.ν) {ω : Co F nθ} (hτ : ω.τ ≠ 0)
    {P : F[X]} (hP : P.natDegree ≤ 2 * d.m0 + 1)
    (h : sent d.m0 P (RatFunc.X : RatFunc F) = d.Pstar ω RatFunc.X) :
    ((X * sc ω.τ (comb d.h ω.ζ (gam ω) fun o c => x1 (o, c))).coeff d.r + ω.τ ^ d.r *
        ∑ j, ∑ i ∈ range (d.m0 + 2), (d.Pd j).coeff i * PowerSeries.coeff (d.r + i) (d.σf j))
      + ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.Phi p ω.ζ).eval ω.τ
      + ω.τ ^ d.r * ∑ e, (∏ v, ω.θ v ^ d.mon e v) * d.err e
      = ω.τ ^ d.r * (P.coeff d.m0 - d.pub ω) := by
  have dx : ∀ o c, (x1 (o, c)).natDegree ≤ d.m0 + 2 * d.r := fun o c => by
    by_cases h0 : x1 (o, c) = 0; · simp [h0]
    have h1 := natDegree_mul h0 d.hν0
    have h2 := natDegree_mul_le (p := d.na o c) (q := X ^ d.r)
    rw [hx (o, c), natDegree_X_pow] at h2
    have := d.da o c; omega
  have hσ : ∀ o c, d.σa o c = x1 (o, c) := fun o c => by
    apply mul_right_cancel₀ (Polynomial.coe_eq_zero_iff.not.2 d.hν0)
    rw [d.hσa, mul_comm, hx (o, c), Polynomial.coe_mul]
  have e := ct_formula (FractionRing (PowerSeries F)) (fun g => d.dB ω _) d.dn d.hν d.hν0 hτ
    (fun g => comb_deg dx) (comb_deg dx) (d.dΩ ω) hP (fun g => comb d.h ω.ζ (d.B g) d.σb) d.σf
    (fun g => by
      have := d.hσb
      ext i
      simp only [comb, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, this, map_sum, map_smul,
        Polynomial.coeff_coe, finset_sum_coeff, coeff_smul])
    d.hσf (d.clr_of hτ (pow_ne_zero _ X_ne_zero) hx h)
  have e1 : ∑ j, ∑ i ∈ range (d.m0 + 2), (d.Om ω j + d.Pd j).coeff i * PowerSeries.coeff (d.r + i) (d.σf j)
      = ∑ j, ∑ i ∈ range (d.m0 + 1), (d.Om ω j).coeff i * PowerSeries.coeff (d.r + i) (d.σf j)
      + ∑ j, ∑ i ∈ range (d.m0 + 2), (d.Pd j).coeff i * PowerSeries.coeff (d.r + i) (d.σf j) := by
    simp only [coeff_add, add_mul, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [sum_range_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (d.dOm ω j)), zero_mul, add_zero]
  have fib : ∀ v : G → F, ∑ p : Fin np, ω.κ ^ (p.1 + 1) * ∑ g with d.pk g = p, d.β g * v g
      = ∑ g, ω.κ ^ ((d.pk g).1 + 1) * d.β g * v g := fun v => by
    rw [← sum_fiberwise univ d.pk]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [(mem_filter.1 hg).2, mul_assoc]
  have e2 : ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.Phi p ω.ζ).eval ω.τ =
      ∑ i ∈ range (d.m0 + 1 + 2 * d.r), ω.τ ^ i * ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.ab p i).eval ω.ζ
      + ω.τ ^ d.r * ∑ i ∈ range (d.m0 + 1), ω.τ ^ i * ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.cq p i).eval ω.ζ := by
    simp only [Phi, eval_add, eval_finset_sum, eval_monomial, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> rw [sum_comm] <;> refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e3 : ∀ i, ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.ab p i).eval ω.ζ = ∑ g, d.kb ω g *
      ((comb d.h ω.ζ (d.A g) fun o c => x1 (o, c)).coeff i *
        PowerSeries.coeff i (comb d.h ω.ζ (d.B g) d.σb)) := fun i => by
    simp only [ab, eval_finset_sum, eval_smul, smul_eq_mul, fib, eval_mul, combP_eval, kb, comb_map,
      ← lcoeff_apply, hσ, Polynomial.coeff_coe]
  have e4 : ∀ i, ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.cq p i).eval ω.ζ =
      ∑ g, ω.κ ^ ((d.pk g).1 + 1) * d.β g * ∑ l, (wt d.h (some l)).eval ω.ζ * d.Cv g l i
        + ∑ p : Fin np, ω.κ ^ (p.1 + 1) * ((wt d.h none).eval ω.ζ * (d.Q p i).eval ω.ζ) := fun i => by
    simp only [cq, eval_add, eval_finset_sum, eval_smul, smul_eq_mul, eval_mul, mul_add, sum_add_distrib,
      fib, mul_comm (d.Cv _ _ _)]
  have e5 : ∑ g, d.kb ω g * ∑ i ∈ range (d.m0 + 1 + 2 * d.r), ω.τ ^ i *
      ((comb d.h ω.ζ (d.A g) fun o c => x1 (o, c)).coeff i *
        PowerSeries.coeff i (comb d.h ω.ζ (d.B g) d.σb))
      = ∑ i ∈ range (d.m0 + 1 + 2 * d.r), ω.τ ^ i * ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.ab p i).eval ω.ζ := by
    simp only [e3, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e1, e5] at e
  rw [e2]; simp only [e4]
  linear_combination - e - ω.τ ^ d.r * d.hOm ω

noncomputable def c0 (x1 : Option Ln × Fin nc → F[X]) (ω : Co F nθ) : F :=
  (X * sc ω.τ (comb d.h ω.ζ (gam ω) fun o c => x1 (o, c))).coeff d.r + ω.τ ^ d.r *
        ∑ j, ∑ i ∈ range (d.m0 + 2), (d.Pd j).coeff i * PowerSeries.coeff (d.r + i) (d.σf j)

omit [Fintype F] in
lemma ct_eq {x1 : Option Ln × Fin nc → F[X]}
    (hx : ∀ i : Option Ln × Fin nc, d.na i.1 i.2 * X ^ d.r = x1 i * d.ν) {ω : Co F nθ} (h : d.Bad ω) :
    d.c0 x1 ω + ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.Phi p ω.ζ).eval ω.τ
      + ω.τ ^ d.r * ∑ e, (∏ v, ω.θ v ^ d.mon e v) * d.err e = 0 := by
  obtain ⟨hτ, P, hP, hct, h⟩ := h
  have := d.ct_eq0 hx hτ hP h
  rwa [hct, sub_self, mul_zero] at this

omit [Fintype F] in
/-- **Completeness of the P message** (so Bad is the honest event): polynomial rows (ν = 1), honest quotients,
no glue error, pads with ct = 0: P* is a Laurent polynomial of the sent shape with ct = pub. -/
theorem complete (hν : d.ν = 1) (hr : d.r = 0) (hQ : ∀ p, ∀ j < d.m0 + 1, d.ab p j + d.cq p j = 0)
    (he : ∀ e, d.err e = 0)
    (hp : ∑ j, ∑ i ∈ range (d.m0 + 2), (d.Pd j).coeff i * PowerSeries.coeff i (d.σf j) = 0)
    (ω : Co F nθ) (hτ : ω.τ ≠ 0) : d.Bad ω := by
  have a1 : ∀ u, (comb d.h ω.ζ u d.na).natDegree ≤ d.m0 := fun u =>
    comb_deg fun o c => by have := d.da o c; simp [hν, hr] at this; omega
  have a2 : ∀ u, (comb d.h ω.ζ u d.nb).natDegree ≤ d.m0 := fun u =>
    comb_deg fun o c => by have := d.db o c; simp [hν, hr] at this; omega
  have a3 : ∀ j, (d.nf j).natDegree ≤ d.m0 := fun j => by have := d.df j; simp [hν, hr] at this; omega
  let P : F[X] := ∑ g, C (d.kb ω g) * (sc ω.τ (comb d.h ω.ζ (d.A g) d.na) *
      reflect d.m0 (comb d.h ω.ζ (d.B g) d.nb)) + X ^ (d.m0 + 1) * sc ω.τ (comb d.h ω.ζ (gam ω) d.na)
    + ∑ j, (d.Om ω j + d.Pd j) * reflect d.m0 (d.nf j)
  have hP : P.natDegree ≤ 2 * d.m0 + 1 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ (natDegree_mul_le.trans ?_)) ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun g _ => (natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans ?_)
      have := (sc_deg ω.τ _).trans (a1 (d.A g)); have := refl_deg (a2 (d.B g)); omega
    · have := (sc_deg ω.τ _).trans (a1 (gam ω)); rw [natDegree_X_pow]; omega
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_
      have := d.dΩ ω j; have := refl_deg (a3 j); omega
  have h : sent d.m0 P (RatFunc.X : RatFunc F) = d.Pstar ω RatFunc.X := by
    have hy := (ind_X (F := F)).ne
    generalize (RatFunc.X : RatFunc F) = y at hy
    rw [sent, div_eq_iff (pow_ne_zero _ hy)]
    simp only [P, Pstar, form, hν, map_one, div_one, map_add _ (_ + _ * _), map_add _ _ (X ^ _ * _), map_sum, map_mul, aeval_C,
      aeval_sc, aeval_reflect hy (a2 _), aeval_reflect hy (a3 _), map_pow, aeval_X]
    rw [add_mul, add_mul, sum_mul, sum_mul]
    congr 1; congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · ring
    · exact sum_congr rfl fun _ _ => by ring
  refine ⟨hτ, P, hP, ?_, h⟩
  have := d.ct_eq0 (x1 := fun i => d.na i.1 i.2) (fun i => by simp [hν, hr]) hτ hP h
  have hΦ : ∀ p, d.Phi p ω.ζ = 0 := fun p => by
    simp only [Phi, hr, mul_zero, add_zero, zero_add, ← sum_add_distrib, ← map_add, ← eval_add]
    exact sum_eq_zero fun j hj => by rw [hQ p j (mem_range.1 hj)]; simp
  simp only [hr, hΦ, he, zero_add, hp] at this
  exact sub_eq_zero.1 (by simpa using this.symm)

omit [Fintype F] in
lemma ab_deg (p : Fin np) (i : ℕ) : (d.ab p i).natDegree ≤ max (2 * Fintype.card Ln) (Fintype.card Ln + d.dq) := by
  refine le_trans ?_ (le_max_left _ _)
  refine natDegree_sum_le_of_forall_le _ _ fun g _ => (natDegree_smul_le _ _).trans
    (natDegree_mul_le.trans ?_)
  rw [two_mul]; exact add_le_add (combP_deg d.hh _ _) (combP_deg d.hh _ _)
omit [Fintype F] in
lemma cq_deg (p : Fin np) (i : ℕ) : (d.cq p i).natDegree ≤ max (2 * Fintype.card Ln) (Fintype.card Ln + d.dq) := by
  refine natDegree_add_le_of_degree_le ?_ ?_
  · refine natDegree_sum_le_of_forall_le _ _ fun g _ => (natDegree_smul_le _ _).trans
      (natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_smul_le _ _).trans ?_)
    have := wt_deg d.hh (some l); omega
  · exact (natDegree_mul_le.trans (add_le_add (wt_deg d.hh _) (d.dQ _ _))).trans (le_max_right _ _)
omit [Fintype F] in
/-- Ψ_pj(h_l) = Σ β_u (gate error). -/
lemma psi_node (p : Fin np) (l : Ln) (j : ℕ) : (d.ab p (d.r + j) + d.cq p j).eval (d.h l)
    = ∑ g with d.pk g = p, d.β g * d.gerr g l j := by
  simp [ab, cq, eval_finset_sum, combP_eval, comb_node d.hh, wt_eval d.hh, gerr, mul_add, sum_add_distrib]
omit [Fintype F] in
lemma Phi_roots {p : Fin np} {j : ℕ} (hj : j < d.m0 + 1) {ζ : F}
    (h0 : (d.ab p (d.r + j) + d.cq p j).eval ζ ≠ 0) (T : Finset F)
    (hT : ∀ x ∈ T, (d.Phi p ζ).eval x = 0) : #T ≤ d.m0 + 2 * d.r := by
  refine roots_le (E := F) T (p := d.Phi p ζ) (fun h => h0 ?_) ?_ hT
  · have := congrArg (fun q => q.coeff (d.r + j)) h
    have h2 : d.r + j < d.m0 + 1 + 2 * d.r := by omega
    simpa [Phi, coeff_monomial, hj, h2, Nat.lt_succ_iff.1 hj] using this
  · refine natDegree_add_le_of_degree_le ?_ ?_ <;>
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans ?_ <;>
    have := mem_range.1 hi <;> omega

lemma glue_sz {e : Eq} (he : d.err e ≠ 0) (c0 : F) {t : F} (ht : t ≠ 0) {p : (Fin nθ → F) → Prop}
    (hc : ∀ θ, p θ → c0 + t * ∑ e, (∏ v, θ v ^ d.mon e v) * d.err e = 0) :
    Dn p (Fintype.card F) d.dθ := by
    classical
    let q : MvPolynomial (Fin nθ) F :=
      MvPolynomial.C c0 + ∑ e, MvPolynomial.monomial (d.mon e) (t * d.err e)
    have hq : q ≠ 0 := fun h => by
      have := congrArg (fun q : MvPolynomial (Fin nθ) F => q.coeff (d.mon e)) h
      simp [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, d.hmon.eq_iff, MvPolynomial.coeff_C,
        (d.hmon0 e).symm, ht, he] at this
    have hd : q.totalDegree ≤ d.dθ := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact MvPolynomial.totalDegree_finsetSum_le fun e _ =>
        (MvPolynomial.totalDegree_monomial_le _ _).trans (d.dmon e)
    have sz := MvPolynomial.schwartz_zippel_totalDegree hq (univ : Finset F)
    have hF : (0 : ℚ≥0) < #(univ : Finset F) := by exact_mod_cast card_pos.2 univ_nonempty
    rw [div_le_div_iff₀ (pow_pos hF _) hF] at sz
    have sz' : #{f ∈ Fintype.piFinset fun _ : Fin nθ => (univ : Finset F) | MvPolynomial.eval f q = 0}
        * #(univ : Finset F) ≤ q.totalDegree * #(univ : Finset F) ^ nθ := by exact_mod_cast sz
    unfold Dn
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun θ hθ => ?_)) (sz'.trans ?_)
    · have := hc θ (mem_filter.1 hθ).2
      simp only [mem_filter, Fintype.mem_piFinset, mem_univ, implies_true, true_and, q, map_add, map_sum,
        MvPolynomial.eval_C, MvPolynomial.eval_monomial, Finsupp.prod_pow]
      rw [← this, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    · simp only [card_univ, Fintype.card_fun, Fintype.card_fin]; gcongr

/-- **Coin 2.** If the extracted values violate a pack of gates or a glue equation, P* is a Laurent
polynomial with ct = pub for at most an eps2 share of the coins. -/
theorem coin2 (hw : (∃ p l j, j < d.m0 + 1 ∧ ∑ g with d.pk g = p, d.β g * d.gerr g l j ≠ 0) ∨
      ∃ e, d.err e ≠ 0) :
    Dn d.Bad (Fintype.card F) (max (max (d.R + Fintype.card Ln + nc + 1)
      (max (2 * Fintype.card Ln) (Fintype.card Ln + d.dq) + (d.m0 + 1) + 2 * d.r + np)) d.dθ) := by
  classical
  rcases reduce (E := AlgebraicClosure F) (fun i : Option Ln × Fin nc => d.na i.1 i.2) d.hν0 d.hX with
    ⟨ν1, x1, α, h1, hα, hr, hx, ⟨o, c⟩, h0⟩ | ⟨x1, hx⟩
  · exact (d.case_pole h1 hα hr hx h0).mono (by omega)
  rcases hw with ⟨p, l, j, hj, hw⟩ | ⟨e, he⟩
  · have hΨ : d.ab p (d.r + j) + d.cq p j ≠ 0 := fun h => hw (by rw [← psi_node, h, eval_zero])
    have D1 : Dn (fun ω : Co F nθ => (d.ab p (d.r + j) + d.cq p j).eval ω.ζ = 0) (Fintype.card F)
        (max (2 * Fintype.card Ln) (Fintype.card Ln + d.dq)) :=
      Dn.fix (·.ζ) (fun ω a => {ω with ζ := a}) (fun _ _ => rfl) (fun _ _ => rfl) fun ω =>
        Dn.of_card fun T hT => roots_le (E := F) T hΨ
          (natDegree_add_le_of_degree_le (d.ab_deg _ _) (d.cq_deg _ _)) hT
    have D2 : Dn (fun ω : Co F nθ => (d.ab p (d.r + j) + d.cq p j).eval ω.ζ ≠ 0 ∧
        (d.Phi p ω.ζ).eval ω.τ = 0) (Fintype.card F) (d.m0 + 2 * d.r) := by
      refine Dn.fix (·.τ) (fun ω a => {ω with τ := a}) (fun _ _ => rfl) (fun _ _ => rfl) fun ω => ?_
      refine Dn.of_card fun T hT => ?_
      rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      exact d.Phi_roots hj (hT a ha).1 T fun x hx => (hT x hx).2
    have D3 : Dn (fun ω : Co F nθ => d.Bad ω ∧ (d.Phi p ω.ζ).eval ω.τ ≠ 0) (Fintype.card F) np := by
      refine Dn.fix (·.κ) (fun ω a => {ω with κ := a}) (fun _ _ => rfl) (fun _ _ => rfl) fun ω => ?_
      refine Dn.of_card fun T hT => ?_
      rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      refine pow_roots (E := F) T (d.c0 x1 ω + ω.τ ^ d.r * ∑ e, (∏ v, ω.θ v ^ d.mon e v) * d.err e) (fun p => (d.Phi p ω.ζ).eval ω.τ) p (hT a ha).2 fun x hx' =>
        (add_right_comm _ _ _).trans (d.ct_eq hx (hT x hx').1)
    exact (D1.union (D2.union D3 fun _ => id) fun ω h => by tauto).mono (by omega)
  · refine Dn.mono ?_ (le_max_right _ _)
    refine Dn.fix (·.θ) (fun ω a => {ω with θ := a}) (fun _ _ => rfl) (fun _ _ => rfl) fun ω => ?_
    by_cases hτ : ω.τ = 0
    · simp [Dn, Bad, hτ]
    exact d.glue_sz he (d.c0 x1 ω + ∑ p : Fin np, ω.κ ^ (p.1 + 1) * (d.Phi p ω.ζ).eval ω.τ)
      (pow_ne_zero _ hτ) fun θ h => d.ct_eq hx h

/-- **Coin 3 on the protocol's P*.** -/
theorem coin3_protocol {ω : Co F nθ} (hτ : ω.τ ≠ 0) (hb : ¬ d.Bad ω) (P : F[X]) (hP : P.natDegree ≤ 2 * d.m0 + 1)
    (hct : P.coeff d.m0 = d.pub ω) :
    Dn (fun ξ : F => ξ = 0 ∨ d.ν.eval (ω.τ * ξ) = 0 ∨ d.ν.eval ξ⁻¹ = 0 ∨ sent d.m0 P ξ = d.Pstar ω ξ)
      (Fintype.card F) (4 * d.R + 2 * (d.m0 + 1) + 2 * d.r + 2) :=
  Dn.of_card fun S hS => coin3 (fun _ => d.dA ω _) (d.dA ω _) (fun _ => d.dB ω _) d.dn d.hν0 d.hν
    (d.dΩ ω) hP hτ (fun h => hb ⟨hτ, P, hP, hct, h⟩) S hS
end Data
end CoinTwoSoundness

/-! ### Soundness assembled, given the pin -/
section AssembledSoundness
open scoped RatFunc
variable {k B F : Type*} [Field k] [Field B] [Algebra k B] [Field F] [Algebra k F]
  [FiniteDimensional k B] [FiniteDimensional k F] [Fintype F]
  {I U G Ln Eq : Type*} [Fintype I] [Fintype U] [DecidableEq U] [Fintype G] [Fintype Ln] [Fintype Eq]
  [DecidableEq Ln] {μ nc nd np nθ : ℕ}
local notation "↟" f:max => algebraMap (Polynomial _) (RatFunc _) f

/-- T-adic coefficient of ψ = n/ν is the coefficient r+j of σ = T^r n/ν. -/
lemma laurent_coeff {ψ : RatFunc k} {ν n : k[X]} (hν : ν ≠ 0) (h : ψ * ↟ν = ↟n) {r : ℕ}
    {σ : PowerSeries k} (hσ : σ * ν = (X ^ r * n : k[X])) (j : ℕ) :
    (ψ : LaurentSeries k).coeff (j : ℤ) = PowerSeries.coeff (r + j) σ := by
  have h1 := congrArg (algebraMap (RatFunc k) (LaurentSeries k)) h
  have h2 := congrArg (HahnSeries.ofPowerSeries ℤ k) hσ
  have h3 : ∀ p : k[X], algebraMap (RatFunc k) (LaurentSeries k) (↟p)
      = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := fun p => (RatFunc.coe_coe p).symm
  rw [map_mul, h3, h3] at h1
  rw [Polynomial.coe_mul, map_mul, map_mul, ← h1, ← mul_assoc, Polynomial.coe_pow, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X_pow] at h2
  have h4 := mul_right_cancel₀ (by
    rw [← h3]; exact (_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero hν)) h2
  rw [← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ), h4, add_comm, Nat.cast_add,
    HahnSeries.coeff_single_mul_add, one_mul]

/-- layout, relation and weights of the protocol (m = m0+1, k = μ m). Tables w : row, component, slot. -/
structure IOP (k B F : Type*) [Field k] [Field B] [Algebra k B] [Field F] [Algebra k F]
    (I U G Ln Eq : Type*) [Fintype I] [Fintype U] [DecidableEq U] [Fintype G] [Fintype Ln] [Fintype Eq]
    [DecidableEq Ln] (μ nc nd np nθ : ℕ) where
  hμ : 0 < μ
  (m0 dθ dq : ℕ)
  e : Module.Basis U k B
  es : U → B
  tr : B →ₗ[k] k
  hd : ∀ u u', tr (es u * e u') = if u' = u then 1 else 0
  h : Ln → F
  hh : Function.Injective h
  lane : Ln → I
  (N1 N2 M1 M2 M3 M3' : I)
  /-- cx: the components under the γ term (A_g reads only these); cy: the components B_g reads -/
  cx : Fin nc → Fin μ × U
  cy : Fin nd → Fin μ × U
  pk : G → Fin np
  β : G → F
  hβ : ∀ p (v : G → k), ∑ g with pk g = p, β g * algebraMap k F (v g) = 0 → ∀ g, pk g = p → v g = 0
  A : G → Fin nc → k
  B' : G → Fin nd → k
  Cf : G → Ln → ℕ → (I → Fin μ × U → ℕ → k) → k
  Q : Fin np → ℕ → (I → Fin μ × U → ℕ → k) → F[X]
  dQ : ∀ p j w, (Q p j w).natDegree ≤ dq
  err : Eq → (I → Fin μ × U → ℕ → k) → k
  mon : Eq → (Fin nθ →₀ ℕ)
  hmon : Function.Injective mon
  hmon0 : ∀ e, mon e ≠ 0
  dmon : ∀ e, (mon e).sum (fun _ i => i) ≤ dθ
  Om : Co F nθ → I → Fin μ × U → F[X]
  dOm : ∀ ω i c, (Om ω i c).natDegree ≤ m0
  Pd : I → Fin μ × U → F[X]
  dPd : ∀ i c, (Pd i c).natDegree ≤ m0 + 1
  pub : Co F nθ → F
  hOm : ∀ ω w, ∑ i, ∑ c, ∑ j ∈ range (m0 + 1), (Om ω i c).coeff j * algebraMap k F (w i c j) - pub ω
    = ∑ j ∈ range (m0 + 1), ω.τ ^ j *
        (∑ g, ω.κ ^ ((pk g).1 + 1) * β g * ∑ l, (wt h (some l)).eval ω.ζ * algebraMap k F (Cf g l j w)
          + ∑ p : Fin np, ω.κ ^ (p.1 + 1) * ((wt h none).eval ω.ζ * (Q p j w).eval ω.ζ))
      + ∑ e, (∏ v, ω.θ v ^ mon e v) * algebraMap k F (err e w)

namespace IOP
variable (π : IOP k B F I U G Ln Eq μ nc nd np nθ)

def Witness (w : I → Fin μ × U → ℕ → k) : Prop :=
  (∀ g l, ∀ j < π.m0 + 1, (∑ c, π.A g c * w (π.lane l) (π.cx c) j) *
    (∑ c, π.B' g c * w (π.lane l) (π.cy c) j) + π.Cf g l j w = 0) ∧ ∀ e, π.err e w = 0

/-- the extractor's table: T-adic coefficients of the components of φ_i. -/
noncomputable def ext (φ : I → RatFunc B) (i : I) (c : Fin μ × U) (j : ℕ) : k :=
  (compR μ (π.e.coord c.2) c.1 (φ i) : LaurentSeries k).coeff (j : ℤ)

/-- z_c(t). -/
noncomputable def rdc (t : F) (z : B[X]) (c : Fin μ × U) : F :=
  aeval t (comp μ (π.e.coord c.2) c.1 z)

def V0 (ω : Co F nθ) (P : F[X]) (ξ : F) (z1 z2 z3 : B[X]) : Prop :=
  sent π.m0 P ξ = ∑ g, ω.κ ^ ((π.pk g).1 + 1) * π.β g *
      (∑ c, algebraMap k F (π.A g c) * π.rdc (ω.τ * ξ) z1 (π.cx c)) *
      (∑ c, algebraMap k F (π.B' g c) * π.rdc ξ⁻¹ z2 (π.cy c))
    + ξ * ∑ c : Fin nc, ω.γ ^ (c.1 + 1) * π.rdc (ω.τ * ξ) z1 (π.cx c) + aeval ξ⁻¹ (comp μ π.tr (μ - 1) z3)

/-- the column check of z1 (N = N1, M = M1, t = t1) or z2 at x; br y = [y]_t. -/
def ChkA (Uc : I → B → B) (ζ t : F) (br : F → k[X]) (N M : I) (z : B[X]) (x : B) : Prop :=
  z.eval x = ∑ o, (io B μ (br ((wt π.h o).eval ζ))).eval x * Uc (o.elim N π.lane) x
    + (io B μ (minpoly k t)).eval x * Uc M x

def Chk3 (Uc : I → B → B) (ω : Co F nθ) (ξ : F) (br : F → k[X]) (z : B[X]) (x : B) : Prop :=
  z.eval x = ∑ i, (mulB μ π.es fun c => br ((π.Om ω i c + π.Pd i c).eval ξ)).eval x * Uc i x
    + (io B μ (minpoly k ξ⁻¹)).eval x * Uc π.M3 x + Uc π.M3' x

def IsBr (k : Type*) [Field k] [Algebra k F] (t : F) (br : F → k[X]) : Prop :=
  ∀ y, (br y).natDegree < Module.finrank k F ∧ aeval t (br y) = y

/-- **Soundness, rounds 2-4, given the pin** (D U_i = P_i on S, deg D ≤ r, deg P_i < k+r). If the extracted
table is no witness: off an eps2 share of coins 2 (a set fixed by the tuple P_i/D), for every sent P,
off an eps3 share of ξ, for all z1,z2,z3 passing V0, the three column checks hold together on fewer
than k + μ f + r' points of S. (P2, D2) is any other form of the same tuple.
Here r' bounds deg D, and r the orders at 0 and infinity; the page has r' = r. -/
theorem sound24 (r r' : ℕ) (Pn : I → B[X]) (D : B[X]) (hD0 : D ≠ 0) (hD : D.natDegree ≤ r')
    (hX0 : ¬ X ^ (r + 1) ∣ D)
    (hPn : ∀ i, (Pn i).natDegree < D.natDegree + (μ * (π.m0 + 1) + r))
    (hw : ¬ π.Witness (π.ext fun i => ↟(Pn i) / ↟D)) :
    ∃ Bad2 : Co F nθ → Prop, Dn Bad2 (Fintype.card F)
      (max (max (Module.finrank k B * r' + Fintype.card Ln + nc + 1)
        (max (2 * Fintype.card Ln) (Fintype.card Ln + π.dq) + (π.m0 + 1) + 2 * r + np)) π.dθ) ∧
    ∀ ω, ω.τ ≠ 0 → ¬ Bad2 ω → ∀ P : F[X], P.natDegree ≤ 2 * π.m0 + 1 → P.coeff π.m0 = π.pub ω →
    ∃ Bad3 : F → Prop, Dn Bad3 (Fintype.card F)
      (4 * (Module.finrank k B * r') + 2 * (π.m0 + 1) + 2 * r + 2) ∧
    ∀ ξ, ¬ Bad3 ξ → ∀ b1 b2, IsBr k (ω.τ * ξ) b1 → IsBr k ξ⁻¹ b2 → ∀ z1 z2 z3 : B[X],
      z1.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F →
      z2.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F →
      z3.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F → π.V0 ω P ξ z1 z2 z3 →
    ∀ (P2 : I → B[X]) (D2 : B[X]), D2 ≠ 0 → D2.natDegree ≤ r' → (∀ i, (P2 i).natDegree < μ * (π.m0 + 1) + r') →
      (∀ i, (↟(P2 i) / ↟D2 : RatFunc B) = ↟(Pn i) / ↟D) →
    ∀ (Uc : I → B → B) (S : Finset B), (∀ i, ∀ x ∈ S, D2.eval x * Uc i x = (P2 i).eval x) →
      (∀ x ∈ S, π.ChkA Uc ω.ζ (ω.τ * ξ) b1 π.N1 π.M1 z1 x ∧ π.ChkA Uc ω.ζ ξ⁻¹ b2 π.N2 π.M2 z2 x ∧
        π.Chk3 Uc ω ξ b2 z3 x) → #S < μ * (π.m0 + 1) + μ * Module.finrank k F + r' := by
  classical
  obtain ⟨ν, hν0, hν, ⟨D', hD'⟩, hX⟩ := norm_clear' (k := k) π.hμ hD0 hD hX0
  have hμ1 : μ - 1 < μ := by have := π.hμ; omega
  let a := algebraMap k F
  let n : Option (I × (Fin μ × U)) → k[X] := fun o => o.elim (comp μ π.tr (μ - 1) (D' * Pn π.M3'))
    fun x => comp μ (π.e.coord x.2.2) x.2.1 (D' * Pn x.1)
  have dn : ∀ o, ((n o).map a).natDegree < (ν.map a).natDegree + (π.m0 + 1) + r := fun o => by
    rw [natDegree_map, natDegree_map]
    cases o with
    | none => exact (comp_frac (F := F) hμ1 _ hν0 hD' (hPn _)).2.1
    | some x => exact (comp_frac (F := F) x.2.1.2 _ hν0 hD' (hPn _)).2.1
  choose σ hσ using fun o => exists_series hν0 hX (n o)
  have hσ' : ∀ o, PowerSeries.map a (σ o) * (ν.map a : F[X]) = (X ^ r * (n o).map a : F[X]) := fun o => by
    have := congrArg (PowerSeries.map a) (hσ o)
    rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at this
    simpa using this
  set w := π.ext fun i => ↟(Pn i) / ↟D with hwd
  have hws : ∀ i c j, PowerSeries.coeff (r + j) (PowerSeries.map a (σ (some (i, c)))) = a (w i c j) :=
    fun i c j => by
      rw [PowerSeries.coeff_map, hwd, ext,
        laurent_coeff hν0 (comp_frac (F := F) c.1.2 _ hν0 hD' (hPn _)).1 (hσ (some (i, c)))]
  let d : Data F G (Option (I × (Fin μ × U))) Ln Eq nc nd np nθ :=
    { m0 := π.m0, r := r, R := Module.finrank k B * r', dθ := π.dθ, dq := π.dq, h := π.h, hh := π.hh, ν := ν.map a
      na := fun o c => (n (some (o.elim π.N1 π.lane, π.cx c))).map a
      nb := fun o c => (n (some (o.elim π.N2 π.lane, π.cy c))).map a
      nf := fun o => (n o).map a
      σa := fun o c => PowerSeries.map a (σ (some (o.elim π.N1 π.lane, π.cx c)))
      σb := fun o c => PowerSeries.map a (σ (some (o.elim π.N2 π.lane, π.cy c)))
      σf := fun o => PowerSeries.map a (σ o)
      hν0 := Polynomial.map_ne_zero hν0, hν := by simpa using hν
      hX := fun h => hX ((map_dvd_map' a).1 (by simpa using h))
      da := fun _ _ => dn _, db := fun _ _ => dn _, df := dn
      hσa := fun _ _ => hσ' _, hσb := fun _ _ => hσ' _, hσf := hσ'
      pk := π.pk, β := π.β, A := fun g c => a (π.A g c), B := fun g c => a (π.B' g c)
      Cv := fun g l j => a (π.Cf g l j w), Q := fun p j => π.Q p j w, dQ := fun _ _ => π.dQ _ _ _
      err := fun e => a (π.err e w), mon := π.mon, hmon := π.hmon, hmon0 := π.hmon0, dmon := π.dmon
      Om := fun ω o => o.elim 0 fun x => π.Om ω x.1 x.2
      dOm := fun ω o => by cases o <;> simp [π.dOm]
      Pd := fun o => o.elim 1 fun x => π.Pd x.1 x.2
      dPd := fun o => by cases o <;> simp [π.dPd]
      pub := π.pub
      hOm := fun ω => by
        rw [← π.hOm ω w, Fintype.sum_option, Fintype.sum_prod_type]
        simp only [Option.elim, coeff_zero, zero_mul, sum_const_zero, zero_add, hws, a] }
  refine ⟨d.Bad, d.coin2 ?_, fun ω hτ hb P hP hct => ⟨_, d.coin3_protocol hτ hb P hP hct, ?_⟩⟩
  · by_contra hc
    push Not at hc
    refine hw ⟨fun g l j hj => π.hβ (π.pk g) (fun g => (∑ c, π.A g c * w (π.lane l) (π.cx c) j) *
      (∑ c, π.B' g c * w (π.lane l) (π.cy c) j) + π.Cf g l j w) ?_ g rfl, fun e => by simpa [d] using hc.2 e⟩
    have := hc.1 (π.pk g) l j hj
    simp only [Data.gerr, d, Option.elim, hws] at this
    simpa only [map_add, map_mul, map_sum] using this
  intro ξ h3 b1 b2 hb1 hb2 z1 z2 z3 d1 d2 d3 hV P2 D2 g0 g1 g2 g3 Uc S hpin hchk
  by_contra hS
  push Not at hS h3
  obtain ⟨hξ, hv1, hv2, hne⟩ := h3
  have ev : ∀ (t : F) (p : k[X]), (p.map a).eval t = aeval t p := fun t p => eval_map_algebraMap p t
  simp only [d, ev] at hv1 hv2
  have md := mult_degree (k := k) (μ := μ) π.es (Module.finrank k F)
  have keyA : ∀ (t : F) (br : F → k[X]) (N M : I) (z : B[X]), aeval t ν ≠ 0 → IsBr k t br →
      z.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F → (∀ x ∈ S, π.ChkA Uc ω.ζ t br N M z x) →
      ∀ {ne : ℕ} (cz : Fin ne → Fin μ × U) (u : Fin ne → F), ∑ c, u c * π.rdc t z (cz c) = aeval t (comb π.h ω.ζ u fun o c =>
        (n (some (o.elim N π.lane, cz c))).map a) / aeval t (ν.map a) := by
    intro t br N M z ht hbr hz hc ne cz u
    have e1 := interpolate_pin (univ : Finset (Option (Option Ln))) S (fun o => Uc (o.elim M (·.elim N π.lane)))
      (fun o => P2 (o.elim M (·.elim N π.lane)))
      (fun o => io B μ (o.elim (minpoly k t) fun o => br ((wt π.h o).eval ω.ζ))) D2 z _ _ r' g0 g1
      (fun _ _ => g2 _) (fun o _ => md.1 _ (by
        cases o with
        | none => exact minpoly.natDegree_le t
        | some o => exact (hbr _).1.le)) hz (fun _ _ => hpin _)
      (fun x hx => by rw [Fintype.sum_option, add_comm]; exact hc x hx) hS
    simp only [g3] at e1
    rw [Fintype.sum_option, add_comm] at e1
    have e2 : ∀ c, π.rdc t z (cz c) = ∑ o : Option Ln, (wt π.h o).eval ω.ζ *
        (aeval t (n (some (o.elim N π.lane, cz c))) / aeval t ν) := fun c => by
      have h1 := comp_eval_form univ t (fun o : Option Ln => ↟(Pn (o.elim N π.lane)) / ↟D) (↟(Pn M) / ↟D) _ _
        (fun o => (hbr ((wt π.h o).eval ω.ζ)).2) _ (minpoly.aeval k t) (cz c).1.2 (π.e.coord (cz c).2) _ _
        (fun o _ => (comp_frac (cz c).1.2 _ hν0 hD' (hPn _)).2.2 t ht)
        ((comp_frac (cz c).1.2 _ hν0 hD' (hPn _)).2.2 t ht)
      refine (hasVal_poly t _).unique ?_
      rw [← compR_poly (cz c).1.2, e1]; exact h1
    simp only [e2, comb, map_sum, map_smul, smul_eq_mul, a, aeval_map_algebraMap, mul_sum, sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have k1 := @keyA _ _ _ _ _ hv1 hb1 d1 fun x hx => (hchk x hx).1
  have k2 := @keyA _ _ _ _ _ hv2 hb2 d2 fun x hx => (hchk x hx).2.1
  have e1 := interpolate_pin (univ : Finset (Option (Option I))) S (fun o => Uc (o.elim π.M3' (·.elim π.M3 id)))
    (fun o => P2 (o.elim π.M3' (·.elim π.M3 id)))
    (fun o => o.elim 1 (·.elim (io B μ (minpoly k ξ⁻¹)) fun i =>
      mulB μ π.es fun c => b2 ((π.Om ω i c + π.Pd i c).eval ξ))) D2 z3 _ _ r' g0 g1
    (fun _ _ => g2 _) (fun o _ => by
      rcases o with _ | _ | i
      · simp
      · exact md.1 _ (minpoly.natDegree_le _)
      · exact md.2 _ fun c => (hb2 _).1) d3 (fun _ _ => hpin _)
    (fun x hx => by
      rw [Fintype.sum_option, Fintype.sum_option, add_comm, add_comm (_ * _)]
      simpa [Chk3] using (hchk x hx).2.2) hS
  simp only [g3] at e1
  rw [Fintype.sum_option, Fintype.sum_option, add_comm, add_comm (_ * _)] at e1
  simp only [Option.elim, id, map_one, one_mul] at e1
  have h1 := (comp_eval_dual π.hμ π.e π.es π.tr π.hd univ ξ⁻¹ (fun i => ↟(Pn i) / ↟D) (↟(Pn π.M3) / ↟D) _ _
    (fun i c => (hb2 ((π.Om ω i c + π.Pd i c).eval ξ)).2) _ (minpoly.aeval k _) _ _
    (fun i _ c => (comp_frac c.1.2 _ hν0 hD' (hPn _)).2.2 _ hv2)
    ((comp_frac hμ1 _ hν0 hD' (hPn _)).2.2 _ hv2)).add
    ((comp_frac hμ1 π.tr hν0 hD' (hPn π.M3')).2.2 _ hv2)
  rw [← compR_add hμ1, ← e1, compR_poly hμ1] at h1
  have k3 := (hasVal_poly _ _).unique h1
  apply hne
  refine hV.trans ?_
  simp only [k1, k2, k3, Data.Pstar, form]
  congr 1
  rw [Fintype.sum_option, Fintype.sum_prod_type (α₁ := I), add_comm]
  simp [d, n, a, aeval_map_algebraMap]

/-- numerator of the quotient Q_pj. -/
noncomputable def num (w : I → Fin μ × U → ℕ → k) (p : Fin np) (j : ℕ) : F[X] :=
  ∑ g with π.pk g = p, π.β g •
    (combP π.h (fun c => algebraMap k F (π.A g c))
        (fun o c => algebraMap k F (w (o.elim π.N1 π.lane) (π.cx c) j)) *
      combP π.h (fun c => algebraMap k F (π.B' g c))
        (fun o c => algebraMap k F (w (o.elim π.N2 π.lane) (π.cy c) j)))
  + ∑ g with π.pk g = p, π.β g • ∑ l, algebraMap k F (π.Cf g l j w) • wt π.h (some l)

/-- for a witness the numerator vanishes on the lanes (so honest_Q applies). -/
theorem num_node {w : I → Fin μ × U → ℕ → k} (hW : π.Witness w) (p : Fin np) {j : ℕ} (hj : j < π.m0 + 1)
    (l : Ln) : (π.num w p j).eval (π.h l) = 0 := by
  have : ∀ g, _ := fun g => congrArg (algebraMap k F) (hW.1 g l j hj)
  simp only [map_add, map_mul, map_sum, map_zero] at this
  simp [num, eval_finset_sum, combP_eval, comb_node π.hh, wt_eval π.hh, ← sum_add_distrib, ← mul_add, this,
    -algebraMap_smul]

noncomputable def zA (Pn : I → B[X]) (ζ t : F) (br : F → k[X]) (N M : I) : B[X] :=
  ∑ o, io B μ (br ((wt π.h o).eval ζ)) * Pn (o.elim N π.lane) + io B μ (minpoly k t) * Pn M
noncomputable def z3 (Pn : I → B[X]) (ω : Co F nθ) (ξ : F) (br : F → k[X]) : B[X] :=
  ∑ i, (mulB μ π.es fun c => br ((π.Om ω i c + π.Pd i c).eval ξ)) * Pn i
    + io B μ (minpoly k ξ⁻¹) * Pn π.M3 + Pn π.M3'

/-- **Completeness of V0** for honest rows: no glue error, honest quotients, ct(pads) = 0,
M3' ∈ ker rd. -/
theorem complete (Pn : I → B[X]) (hf : ∀ i, (Pn i).natDegree < μ * (π.m0 + 1))
    (he : ∀ e, π.err e (π.ext fun i => ↟(Pn i)) = 0)
    (hQ : ∀ p, ∀ j < π.m0 + 1, π.num (π.ext fun i => ↟(Pn i)) p j
      + wt π.h none * π.Q p j (π.ext fun i => ↟(Pn i)) = 0)
    (hp : ∑ i, ∑ c, ∑ j ∈ range (π.m0 + 2),
      (π.Pd i c).coeff j * algebraMap k F (π.ext (fun i => ↟(Pn i)) i c j) = 0)
    (hM : comp μ π.tr (μ - 1) (Pn π.M3') = 0) (ω : Co F nθ) (hτ : ω.τ ≠ 0) :
    ∃ P : F[X], P.natDegree ≤ 2 * π.m0 + 1 ∧ P.coeff π.m0 = π.pub ω ∧
      ∀ ξ ≠ 0, ∀ b1 b2, IsBr k (ω.τ * ξ) b1 → IsBr k ξ⁻¹ b2 →
        π.V0 ω P ξ (π.zA Pn ω.ζ (ω.τ * ξ) b1 π.N1 π.M1) (π.zA Pn ω.ζ ξ⁻¹ b2 π.N2 π.M2) (π.z3 Pn ω ξ b2) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 0 := ⟨_, rfl⟩
  obtain ⟨ν, hν1⟩ : ∃ ν : k[X], ν = 1 := ⟨_, rfl⟩
  obtain ⟨D, hD1⟩ : ∃ D : B[X], D = 1 := ⟨_, rfl⟩
  obtain ⟨D', hD2⟩ : ∃ D : B[X], D = 1 := ⟨_, rfl⟩
  have hPn : ∀ i, (Pn i).natDegree < D.natDegree + (μ * (π.m0 + 1) + r) := by simpa [hr, hD1] using hf
  have hν0 : ν ≠ 0 := by simp [hν1]
  have hν : ν.natDegree ≤ Module.finrank k B * r := by simp [hν1]
  have hX : ¬ X ^ (r + 1) ∣ ν := by simp [hν1, hr, X_dvd_iff]
  have hD' : io B μ ν = D * D' := by simp [hν1, hD1, hD2]
  have hwD : (fun i => (↟(Pn i) / ↟D : RatFunc B)) = fun i => ↟(Pn i) := by simp [hD1]
  rw [← hwD] at he hQ hp
  have hμ1 : μ - 1 < μ := by have := π.hμ; omega
  let a := algebraMap k F
  let n : Option (I × (Fin μ × U)) → k[X] := fun o => o.elim (comp μ π.tr (μ - 1) (D' * Pn π.M3'))
    fun x => comp μ (π.e.coord x.2.2) x.2.1 (D' * Pn x.1)
  have dn : ∀ o, ((n o).map a).natDegree < (ν.map a).natDegree + (π.m0 + 1) + r := fun o => by
    rw [natDegree_map, natDegree_map]
    cases o with
    | none => exact (comp_frac (F := F) hμ1 _ hν0 hD' (hPn _)).2.1
    | some x => exact (comp_frac (F := F) x.2.1.2 _ hν0 hD' (hPn _)).2.1
  choose σ hσ using fun o => exists_series hν0 hX (n o)
  have hσ' : ∀ o, PowerSeries.map a (σ o) * (ν.map a : F[X]) = (X ^ r * (n o).map a : F[X]) := fun o => by
    have := congrArg (PowerSeries.map a) (hσ o)
    rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at this
    simpa using this
  set w := π.ext fun i => ↟(Pn i) / ↟D with hwd
  have hws : ∀ i c j, PowerSeries.coeff (r + j) (PowerSeries.map a (σ (some (i, c)))) = a (w i c j) :=
    fun i c j => by
      rw [PowerSeries.coeff_map, hwd, ext,
        laurent_coeff hν0 (comp_frac (F := F) c.1.2 _ hν0 hD' (hPn _)).1 (hσ (some (i, c)))]
  let d : Data F G (Option (I × (Fin μ × U))) Ln Eq nc nd np nθ :=
    { m0 := π.m0, r := r, R := Module.finrank k B * r, dθ := π.dθ, dq := π.dq, h := π.h, hh := π.hh, ν := ν.map a
      na := fun o c => (n (some (o.elim π.N1 π.lane, π.cx c))).map a
      nb := fun o c => (n (some (o.elim π.N2 π.lane, π.cy c))).map a
      nf := fun o => (n o).map a
      σa := fun o c => PowerSeries.map a (σ (some (o.elim π.N1 π.lane, π.cx c)))
      σb := fun o c => PowerSeries.map a (σ (some (o.elim π.N2 π.lane, π.cy c)))
      σf := fun o => PowerSeries.map a (σ o)
      hν0 := Polynomial.map_ne_zero hν0, hν := by simpa using hν
      hX := fun h => hX ((map_dvd_map' a).1 (by simpa using h))
      da := fun _ _ => dn _, db := fun _ _ => dn _, df := dn
      hσa := fun _ _ => hσ' _, hσb := fun _ _ => hσ' _, hσf := hσ'
      pk := π.pk, β := π.β, A := fun g c => a (π.A g c), B := fun g c => a (π.B' g c)
      Cv := fun g l j => a (π.Cf g l j w), Q := fun p j => π.Q p j w, dQ := fun _ _ => π.dQ _ _ _
      err := fun e => a (π.err e w), mon := π.mon, hmon := π.hmon, hmon0 := π.hmon0, dmon := π.dmon
      Om := fun ω o => o.elim 0 fun x => π.Om ω x.1 x.2
      dOm := fun ω o => by cases o <;> simp [π.dOm]
      Pd := fun o => o.elim 1 fun x => π.Pd x.1 x.2
      dPd := fun o => by cases o <;> simp [π.dPd]
      pub := π.pub
      hOm := fun ω => by
        rw [← π.hOm ω w, Fintype.sum_option, Fintype.sum_prod_type]
        simp only [Option.elim, coeff_zero, zero_mul, sum_const_zero, zero_add, hws, a] }
  have hws0 : ∀ i c j, PowerSeries.coeff j (PowerSeries.map a (σ (some (i, c)))) = a (w i c j) := by
    simpa only [hr, zero_add] using hws
  have hσ0 : σ none = 0 := by simpa [hν1, n, hD2, hM] using hσ none
  obtain ⟨-, P, hP, hct, h⟩ := d.complete (by simp [d, hν1]) hr (fun p j hj => by
      have := hQ p j hj
      simp only [Data.ab, Data.cq, d, hws0]
      rw [← add_assoc]; exact this) (fun e => by simp [d, he])
    (by
      rw [← hp, Fintype.sum_option, Fintype.sum_prod_type]
      simp only [d, hσ0, hws0, Option.elim, map_zero, mul_zero, sum_const_zero, zero_add, a]) ω hτ
  refine ⟨P, hP, hct, fun ξ hξ b1 b2 hb1 hb2 => ?_⟩
  have hv : ∀ t : F, aeval t ν ≠ 0 := by simp [hν1]
  have hv' : ∀ t : F, aeval t d.ν ≠ 0 := by simp [d, hν1]
  have hv2 := hv ξ⁻¹
  have h0 := (clr_zero_iff (fun g => d.dB ω _) d.dn d.hν ind_X hτ d.hν0 d.hν0).2 h
  have h5 := congrArg (aeval ξ) h0
  rw [aeval_clr (fun g => d.dB ω _) d.dn d.hν hξ (hv' _) (hv' _), map_zero] at h5
  have h6 : sent d.m0 P ξ = d.Pstar ω ξ := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right
    (mul_ne_zero (mul_ne_zero (hv' _) (hv' _)) (pow_ne_zero _ hξ)))
  have keyA : ∀ (t : F) (br : F → k[X]) (N M : I) (z : B[X]), z = π.zA Pn ω.ζ t br N M → IsBr k t br →
      ∀ {ne : ℕ} (cz : Fin ne → Fin μ × U) (u : Fin ne → F), ∑ c, u c * π.rdc t z (cz c) = aeval t (comb π.h ω.ζ u fun o c =>
        (n (some (o.elim N π.lane, cz c))).map a) / aeval t (ν.map a) := by
    intro t br N M z hz hbr ne cz u
    have ht := hv t
    have e1 : (↟z : RatFunc B) = ∑ o : Option Ln, ↟(io B μ (br ((wt π.h o).eval ω.ζ))) *
        (↟(Pn (o.elim N π.lane)) / ↟D) + ↟(io B μ (minpoly k t)) * (↟(Pn M) / ↟D) := by
      simp only [hz, zA, hD1, map_add, map_sum, map_mul, map_one, div_one]
    have e2 : ∀ c, π.rdc t z (cz c) = ∑ o : Option Ln, (wt π.h o).eval ω.ζ *
        (aeval t (n (some (o.elim N π.lane, cz c))) / aeval t ν) := fun c => by
      have h1 := comp_eval_form univ t (fun o : Option Ln => ↟(Pn (o.elim N π.lane)) / ↟D) (↟(Pn M) / ↟D) _ _
        (fun o => (hbr ((wt π.h o).eval ω.ζ)).2) _ (minpoly.aeval k t) (cz c).1.2 (π.e.coord (cz c).2) _ _
        (fun o _ => (comp_frac (cz c).1.2 _ hν0 hD' (hPn _)).2.2 t ht)
        ((comp_frac (cz c).1.2 _ hν0 hD' (hPn _)).2.2 t ht)
      refine (hasVal_poly t _).unique ?_
      rw [← compR_poly (cz c).1.2, e1]; exact h1
    simp only [e2, comb, map_sum, map_smul, smul_eq_mul, a, aeval_map_algebraMap, mul_sum, sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have k1 := @keyA _ _ π.N1 π.M1 _ rfl hb1
  have k2 := @keyA _ _ π.N2 π.M2 _ rfl hb2
  have e1 : (↟(π.z3 Pn ω ξ b2) : RatFunc B) = ∑ i, ↟(mulB μ π.es fun c => b2 ((π.Om ω i c + π.Pd i c).eval ξ)) *
      (↟(Pn i) / ↟D) + ↟(io B μ (minpoly k ξ⁻¹)) * (↟(Pn π.M3) / ↟D) + ↟(Pn π.M3') / ↟D := by
    simp only [z3, hD1, map_add, map_sum, map_mul, map_one, div_one]
  have h1 := (comp_eval_dual π.hμ π.e π.es π.tr π.hd univ ξ⁻¹ (fun i => ↟(Pn i) / ↟D) (↟(Pn π.M3) / ↟D) _ _
    (fun i c => (hb2 ((π.Om ω i c + π.Pd i c).eval ξ)).2) _ (minpoly.aeval k _) _ _
    (fun i _ c => (comp_frac c.1.2 _ hν0 hD' (hPn _)).2.2 _ hv2)
    ((comp_frac hμ1 _ hν0 hD' (hPn _)).2.2 _ hv2)).add
    ((comp_frac hμ1 π.tr hν0 hD' (hPn π.M3')).2.2 _ hv2)
  rw [← compR_add hμ1, ← e1, compR_poly hμ1] at h1
  have k3 := (hasVal_poly _ _).unique h1
  refine h6.trans (_root_.Eq.symm ?_)
  simp only [k1, k2, k3, Data.Pstar, form]
  congr 1
  rw [Fintype.sum_option, Fintype.sum_prod_type (α₁ := I), add_comm]
  simp [d, n, a, aeval_map_algebraMap]
/-- the honest z1, z2, z3 have the degrees that the verifier asks for, and pass the checks at every column. -/
theorem complete_columns (Pn : I → B[X]) (hf : ∀ i, (Pn i).natDegree < μ * (π.m0 + 1)) (ω : Co F nθ) (t ξ : F)
    {b b2 : F → k[X]} (hb : IsBr k t b) (hb2 : IsBr k ξ⁻¹ b2) (N M : I) :
    (π.zA Pn ω.ζ t b N M).natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F ∧
    (π.z3 Pn ω ξ b2).natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F ∧
    ∀ x, π.ChkA (fun i _ => (Pn i).eval x) ω.ζ t b N M (π.zA Pn ω.ζ t b N M) x ∧
      π.Chk3 (fun i _ => (Pn i).eval x) ω ξ b2 (π.z3 Pn ω ξ b2) x := by
  obtain ⟨m1, m2⟩ := mult_degree (k := k) (μ := μ) π.es (Module.finrank k F)
  have h0 := hf N
  have d : ∀ (a : B[X]) i, a.natDegree ≤ μ * Module.finrank k F →
      (a * Pn i).natDegree ≤ μ * (π.m0 + 1) + μ * Module.finrank k F - 1 := fun a i h => by
    have := natDegree_mul_le (p := a) (q := Pn i); have := hf i; omega
  refine ⟨lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
      (natDegree_sum_le_of_forall_le _ _ fun o _ => d _ _ (m1 _ (hb _).1.le))
      (d _ _ (m1 _ (minpoly.natDegree_le _))))) (by omega),
    lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_sum_le_of_forall_le _ _ fun o _ => d _ _ (m2 _ fun c => (hb2 _).1))
      (d _ _ (m1 _ (minpoly.natDegree_le _))))) (by have := hf π.M3'; omega))) (by omega), fun x => ⟨?_, ?_⟩⟩
  · simp [ChkA, zA, eval_finset_sum]
  · simp [Chk3, z3, eval_finset_sum]

omit [Fintype F] in
lemma isBr_exists {t : F} (ht : (minpoly k t).natDegree = Module.finrank k F) : ∃ br, IsBr k t br := by
  choose br h using bracket ht
  exact ⟨br, h⟩

end IOP

open Classical in
/-- if [F:k] = 2^(m+1), at most |k|^(2^m) elements lack full degree (2^64 of 2^128). -/
lemma low_degree_count [Fintype k] (m : ℕ) (hK : Module.finrank k F = 2 ^ (m+1)) :
    #{ζ : F | (minpoly k ζ).natDegree ≠ Module.finrank k F} ≤ Fintype.card k ^ 2 ^ m := by
  have hq : 1 < Fintype.card k ^ 2 ^ m := Nat.one_lt_pow (by positivity) Fintype.one_lt_card
  have hne := FiniteField.X_pow_card_sub_X_ne_zero F hq
  rw [← FiniteField.X_pow_card_sub_X_natDegree_eq F hq]
  refine card_le_degree_of_subset_roots fun ζ hz => ?_
  have hz := (mem_filter.mp hz).2
  have hi : IsIntegral k ζ := Algebra.IsIntegral.isIntegral ζ
  have hd := minpoly.degree_dvd hi
  rw [hK] at hd hz
  obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hj' : j ≤ m := by
    by_contra hh; exact hz (by rw [e, show j = m + 1 by omega])
  let L := IntermediateField.adjoin k {ζ}
  have : Fintype L := Fintype.ofFinite L
  have hL : Fintype.card L = Fintype.card k ^ 2 ^ j := by
    rw [Module.card_eq_pow_finrank (K := k) (V := L), IntermediateField.adjoin.finrank hi, e]
  have h1 := FiniteField.pow_card_pow (2 ^ (m - j)) (IntermediateField.AdjoinSimple.gen k ζ : L)
  rw [hL, ← pow_mul, ← pow_add, show j + (m - j) = m by omega] at h1
  have h2 := congrArg (fun x : L => (x : F)) h1
  rw [mem_roots hne]
  simp only [IsRoot, eval_sub, eval_pow, eval_X]
  simpa [sub_eq_zero] using h2

/-- ξ is a valid third challenge after τ. -/
def Valid (k : Type*) [Field k] [Algebra k F] (τ ξ : F) : Prop :=
  ξ ≠ 0 ∧ (minpoly k (τ * ξ)).natDegree = Module.finrank k F ∧ (minpoly k ξ⁻¹).natDegree = Module.finrank k F

open Classical in
/-- for τ ≠ 0, all but 2 |k|^(2^m) + 1 values of ξ are valid. -/
theorem invalid_count [Fintype k] (m : ℕ) (hK : Module.finrank k F = 2 ^ (m+1)) {τ : F} (hτ : τ ≠ 0) :
    #{ξ : F | ¬ Valid k τ ξ} ≤ 2 * Fintype.card k ^ 2 ^ m + 1 := by
  have h := low_degree_count m hK
  have h1 : #{ξ : F | (minpoly k (τ * ξ)).natDegree ≠ Module.finrank k F} ≤ _ :=
    (card_le_card_of_injOn (τ * ·) (fun ξ hξ => by simpa using hξ) (mul_right_injective₀ hτ).injOn).trans h
  have h2 : #{ξ : F | (minpoly k ξ⁻¹).natDegree ≠ Module.finrank k F} ≤ _ :=
    (card_le_card_of_injOn (·⁻¹) (fun ξ hξ => by simpa using hξ) inv_injective.injOn).trans h
  refine (card_le_card (t := ({0} : Finset F) ∪ ((univ.filter fun ξ : F => (minpoly k (τ * ξ)).natDegree ≠ Module.finrank k F) ∪
    (univ.filter fun ξ : F => (minpoly k ξ⁻¹).natDegree ≠ Module.finrank k F))) fun ξ hξ => ?_).trans
    ((card_union_le _ _).trans ?_)
  · have := (mem_filter.1 hξ).2
    simp only [Valid, mem_union, mem_singleton, mem_filter, mem_univ, true_and] at this ⊢
    tauto
  · have := card_union_le (univ.filter fun ξ : F => (minpoly k (τ * ξ)).natDegree ≠ Module.finrank k F)
      (univ.filter fun ξ : F => (minpoly k ξ⁻¹).natDegree ≠ Module.finrank k F)
    rw [card_singleton]; omega
end AssembledSoundness

section SupportLemmas
variable {k B F : Type*} [Field k] [Field B] [Algebra k B] [Field F] [Algebra k F]

/-- the honest quotient: a polynomial of degree ≤ 2 m1 vanishing on the lanes is Z·Q, deg Q ≤ m1. -/
theorem honest_Q {Ln : Type*} [Fintype Ln] [DecidableEq Ln] {h : Ln → F} (hh : Function.Injective h)
    (N : F[X]) (hN : N.natDegree ≤ 2 * Fintype.card Ln) (h0 : ∀ l, N.eval (h l) = 0) :
    ∃ Q : F[X], Q.natDegree ≤ Fintype.card Ln ∧ N + wt h none * Q = 0 := by
  have : wt h none ∣ N := by
    simp only [wt, Lagrange.nodal]
    exact Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hh).set_pairwise _)
      fun l _ => dvd_iff_isRoot.2 (h0 l)
  obtain ⟨Q, rfl⟩ := this
  refine ⟨-Q, ?_, by ring⟩
  by_cases hQ : Q = 0; · simp [hQ]
  rw [natDegree_mul (by simp [wt, Lagrange.nodal_ne_zero]) hQ] at hN
  simp [wt, Lagrange.natDegree_nodal] at hN ⊢; omega

/-- F-valued affine forms in the slots j < m. -/
def Aff {I Cc : Type*} [Fintype I] [Fintype Cc] (m0 : ℕ) (f : (I → Cc → ℕ → k) → F) : Prop :=
  ∃ (Om : I → Cc → F[X]) (pub : F), (∀ i c, (Om i c).natDegree ≤ m0) ∧ ∀ w,
    ∑ i, ∑ c, ∑ j ∈ range (m0 + 1), (Om i c).coeff j * algebraMap k F (w i c j) - pub = f w

section
variable {I Cc : Type*} [Fintype I] [Fintype Cc] {m0 : ℕ}
lemma Aff.const (a : F) : Aff m0 fun _ : I → Cc → ℕ → k => a := ⟨0, -a, by simp, by simp⟩
lemma Aff.slot (i : I) (c : Cc) {j : ℕ} (hj : j ≤ m0) :
    Aff m0 fun w : I → Cc → ℕ → k => algebraMap k F (w i c j) := by
  classical
  refine ⟨fun i' c' => if i' = i ∧ c' = c then X ^ j else 0, 0, fun _ _ => by dsimp only; split_ifs <;> simp [hj],
    fun w => ?_⟩
  rw [sum_eq_single i, sum_eq_single c] <;> simp +contextual [coeff_X_pow, Nat.lt_succ_iff, hj]
lemma Aff.add {f g : (I → Cc → ℕ → k) → F} (hf : Aff m0 f) (hg : Aff m0 g) :
    Aff m0 fun w => f w + g w := by
  obtain ⟨O, p, h1, h2⟩ := hf
  obtain ⟨O', p', h1', h2'⟩ := hg
  refine ⟨O + O', p + p', fun i c => natDegree_add_le_of_degree_le (h1 i c) (h1' i c), fun w => ?_⟩
  simp only [← h2, ← h2', Pi.add_apply, coeff_add, add_mul, sum_add_distrib]; ring
lemma Aff.mul (a : F) {f : (I → Cc → ℕ → k) → F} (hf : Aff m0 f) : Aff m0 fun w => a * f w := by
  obtain ⟨O, p, h1, h2⟩ := hf
  refine ⟨a • O, a * p, fun i c => (natDegree_smul_le _ _).trans (h1 i c), fun w => ?_⟩
  simp only [← h2, Pi.smul_apply, coeff_smul, smul_eq_mul, mul_sub, mul_sum, mul_assoc]
lemma Aff.sum {T : Type*} (s : Finset T) {f : T → (I → Cc → ℕ → k) → F} (hf : ∀ t ∈ s, Aff m0 (f t)) :
    Aff m0 fun w => ∑ t ∈ s, f t w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Aff.const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun t ht => hf t (mem_insert_of_mem ht))

/-- IOP.hOm is satisfiable: Om and pub exist whenever C_g(l,j), Q_pj(ζ) and err_e are affine in the slots. -/
theorem exists_Om {G Ln Eq : Type*} [Fintype G] [Fintype Ln] [Fintype Eq] [DecidableEq Ln] {np nθ : ℕ}
    (h : Ln → F) (pk : G → Fin np) (β : G → F) (Cf : G → Ln → ℕ → (I → Cc → ℕ → k) → k)
    (Q : Fin np → ℕ → (I → Cc → ℕ → k) → F[X]) (err : Eq → (I → Cc → ℕ → k) → k)
    (mon : Eq → (Fin nθ →₀ ℕ)) (hC : ∀ g l j, Aff m0 fun w => algebraMap k F (Cf g l j w))
    (hQ : ∀ p j ζ, Aff m0 fun w => (Q p j w).eval ζ) (he : ∀ e, Aff m0 fun w => algebraMap k F (err e w))
    (ω : Co F nθ) : Aff m0 fun w => ∑ j ∈ range (m0 + 1), ω.τ ^ j *
        (∑ g, ω.κ ^ ((pk g).1 + 1) * β g * ∑ l, (wt h (some l)).eval ω.ζ * algebraMap k F (Cf g l j w)
          + ∑ p : Fin np, ω.κ ^ (p.1 + 1) * ((wt h none).eval ω.ζ * (Q p j w).eval ω.ζ))
      + ∑ e, (∏ v, ω.θ v ^ mon e v) * algebraMap k F (err e w) :=
  (Aff.sum _ fun j _ => ((Aff.sum _ fun g _ => (Aff.sum _ fun l _ => (hC g l j).mul _).mul _).add
    (Aff.sum _ fun p _ => ((hQ p j _).mul _).mul _)).mul _).add (Aff.sum _ fun e _ => (he e).mul _)
end

/-- **eps4**. Strata of sizes n_j, one point each: all fall in a set of ≤ a points for at
most (a/t)^t of the ∏ n_j tuples; for equal strata this is the share (a/n)^t. -/
theorem eps4 (t a : ℕ) (n : Fin t → ℕ) (S : Finset (Σ j, Fin (n j))) (hS : #S ≤ a) :
    #{x : ∀ j, Fin (n j) | ∀ q, ⟨q, x q⟩ ∈ S} * t ^ t ≤ a ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have e1 : ({x : ∀ j, Fin (n j) | ∀ q, ⟨q, x q⟩ ∈ S} : Finset _)
      = Fintype.piFinset fun q => ({y | ⟨q, y⟩ ∈ S} : Finset (Fin (n q))) := by ext; simp
  have e2 : ∑ q, #({y | ⟨q, y⟩ ∈ S} : Finset (Fin (n q))) = #S := by
    simp only [card_filter]
    rw [← Fintype.sum_sigma (fun z : Σ j, Fin (n j) => if z ∈ S then 1 else 0)]; simp
  rw [e1, Fintype.card_piFinset]
  generalize (fun q => #({y | ⟨q, y⟩ ∈ S} : Finset (Fin (n q)))) = j at e2
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have := Real.geom_mean_le_arith_mean univ (fun _ => (1 : ℝ)) (fun s => (j s : ℝ))
    (fun _ _ => zero_le_one) (by simpa using ht) (fun _ _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at this
  have h2 := pow_le_pow_left₀ (by positivity) this t
  rw [Real.rpow_inv_natCast_pow (by positivity) ht.ne', div_pow, le_div_iff₀ (by positivity)] at h2
  have h3 : (∏ q, j q) * t ^ t ≤ (∑ q, j q) ^ t := by exact_mod_cast h2
  exact h3.trans (by rw [e2]; gcongr)

end SupportLemmas

section br
variable {k B F : Type*} [Field k] [Field B] [Algebra k B] [Field F] [Algebra k F]
  [FiniteDimensional k B] [FiniteDimensional k F] [Fintype F]
  {I U G Ln Eq ι : Type*} [Fintype I] [Fintype U] [DecidableEq U] [Fintype G] [Fintype Ln] [Fintype Eq]
  [DecidableEq Ln] [Fintype ι] [DecidableEq ι] {μ nc nd np nθ : ℕ}
namespace IOP
variable (π : IOP k B F I U G Ln Eq μ nc nd np nθ)

/-- numerators of eps2 and eps3, R = [B:k] r'; dq = q-1. -/
noncomputable def e2 (r r' : ℕ) : ℕ := max (max (Module.finrank k B * r' + Fintype.card Ln + nc + 1)
  (max (2 * Fintype.card Ln) (Fintype.card Ln + π.dq) + (π.m0 + 1) + 2 * r + np)) π.dθ
noncomputable def e3 (r r' : ℕ) : ℕ := 4 * (Module.finrank k B * r') + 2 * (π.m0 + 1) + 2 * r + 2

/-- doomed after coin 2: for every P, off eps3, any z's passing V0 pass the three column checks on fewer
than k + μ f + r' columns of S. Columns col q at points x q. -/
def Doomed (r r' : ℕ) (x : ι → B) (col : ι → I → B) (S : Finset ι) (ω : Co F nθ) : Prop :=
  ∀ P : F[X], P.natDegree ≤ 2 * π.m0 + 1 → P.coeff π.m0 = π.pub ω →
    ∃ Bad3 : F → Prop, Dn Bad3 (Fintype.card F) (π.e3 r r') ∧
    ∀ ξ, ¬ Bad3 ξ → ∀ b1 b2, IsBr k (ω.τ * ξ) b1 → IsBr k ξ⁻¹ b2 → ∀ z1 z2 z3 : B[X],
      z1.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F →
      z2.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F →
      z3.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F → π.V0 ω P ξ z1 z2 z3 →
    ∀ S' ⊆ S, (∀ q ∈ S', π.ChkA (fun i _ => col q i) ω.ζ (ω.τ * ξ) b1 π.N1 π.M1 z1 (x q) ∧
        π.ChkA (fun i _ => col q i) ω.ζ ξ⁻¹ b2 π.N2 π.M2 z2 (x q) ∧
        π.Chk3 (fun i _ => col q i) ω ξ b2 z3 (x q)) →
      #S' < μ * (π.m0 + 1) + μ * Module.finrank k F + r'

/-- **Soundness, rounds 2-4**: the bad set of coin 2 depends on the tuple φ only. -/
theorem sound24' (r : ℕ) {x : ι → B} (hx : Function.Injective x) (col : ι → I → B) (φ : I → RatFunc B)
    (hw : ¬ π.Witness (π.ext φ)) : ∃ Bad2 : Co F nθ → Prop, Dn Bad2 (Fintype.card F) (π.e2 r r) ∧
      ∀ ω, ω.τ ≠ 0 → ¬ Bad2 ω → ∀ S, FractionTupleList.Fits x col (μ * (π.m0 + 1)) r φ S → π.Doomed r r x col S ω := by
  classical
  have nd : ∀ p : B[X], p.degree < (μ * (π.m0 + 1) + r : ℕ) → p.natDegree < μ * (π.m0 + 1) + r :=
    fun p h => by
      by_cases h0 : p = 0
      · have := π.hμ; rw [h0, natDegree_zero]; positivity
      · exact (natDegree_lt_iff_degree_lt h0).2 h
  by_cases hex : ∃ S, FractionTupleList.Fits x col (μ * (π.m0 + 1)) r φ S
  swap
  · exact ⟨fun _ => False, by simp [Dn], fun _ _ _ S h => absurd ⟨S, h⟩ hex⟩
  obtain ⟨-, D, Pn, h0, h1, h2, h3, -⟩ := hex
  obtain rfl : φ = _ := funext h3
  obtain ⟨Bad2, b2, H⟩ := π.sound24 r r Pn D h0 h1 (not_X_pow_dvd h0 h1)
    (fun i => (nd _ (h2 i)).trans_le (Nat.le_add_left _ _)) hw
  refine ⟨Bad2, b2, fun ω hτ hb S ⟨D2, P2, g0, g1, g2, g3, g4⟩ P hP hct => ?_⟩
  obtain ⟨Bad3, b3, H3⟩ := H ω hτ hb P hP hct
  refine ⟨Bad3, b3, fun ξ h b1 b2 i1 i2 z1 z2 z3 d1 d2 d3 hV S' hS' hc => ?_⟩
  rw [← card_image_of_injective S' hx]
  refine H3 ξ h b1 b2 i1 i2 z1 z2 z3 d1 d2 d3 hV P2 D2 g0 g1 (fun i => nd _ (g2 i)) (fun i => (g3 i).symm)
    (fun i => Function.extend x (fun q => col q i) 0) _ (fun i y hy => ?_) fun y hy => ?_
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    rw [hx.extend_apply]; exact g4 q (hS' hq) i
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    simpa only [ChkA, Chk3, hx.extend_apply] using hc q hq

/-- on polynomial rows the extractor reads the committed symbols. -/
theorem ext_poly (f : I → B[X]) (i : I) (c : Fin μ × U) (j : ℕ) :
    π.ext (fun i => algebraMap B[X] (RatFunc B) (f i)) i c j
      = π.e.coord c.2 ((f i).coeff (μ * j + c.1)) := by
  rw [ext, laurent_coeff (ν := 1) (r := 0) (n := comp μ (π.e.coord c.2) c.1 (f i))
    (σ := comp μ (π.e.coord c.2) c.1 (f i)) one_ne_zero (by simp [compR_poly c.1.2]) (by simp)]
  simp [coeff_comp π.hμ]
end IOP
end br

/-- An IOP over F2 with no gate and one glue equation w = 0: the zero table is a witness, and the table of ones is not. -/
theorem instance_with_glue : ∃ π : IOP (ZMod 2) (ZMod 2) (ZMod 2) Unit Unit Empty Unit Unit 1 1 1 1 1,
    π.Witness (fun _ _ _ => 0) ∧ ¬ π.Witness (fun _ _ _ => 1) := by
  refine ⟨{ hμ := one_pos, m0 := 0, dθ := 1, dq := 0, e := Module.Basis.singleton _ _, es := 1, tr := LinearMap.id
            hd := by simp, h := 0, hh := Function.injective_of_subsingleton _, lane := id
            N1 := (), N2 := (), M1 := (), M2 := (), M3 := (), M3' := (), cx := fun _ => (0, ())
            cy := fun _ => (0, ())
            pk := 0, β := 1, hβ := fun p v h g _ => g.elim
            A := 1, B' := 1, Cf := 1, Q := 0, dQ := by simp, err := fun _ w => w () (0, ()) 0
            mon := fun _ => Finsupp.single 0 1
            hmon := Function.injective_of_subsingleton _, hmon0 := by simp, dmon := by simp
            Om := fun ω _ _ => C (ω.θ 0), dOm := by simp, Pd := 0, dPd := by simp
            pub := 0, hOm := fun ω w => by simp [Fintype.sum_prod_type] }, ?_, ?_⟩ <;>
  simp [IOP.Witness]

/-- An IOP with the fields and sizes of Section G: 376 rows over GF(2^16), m = 256, 156 lanes, 26 gates in two packs,
challenges in GF(2^128). Gate g says (component g)^2 + 1 = 0. The table of ones is a witness, and the zero table is not.
The quotients and the pad weights are zero, and rows with zero masks meet the hypotheses of complete. -/
theorem instance_at_parameters :
    ∃ π : IOP (ZMod 2) (GaloisField 2 16) (GaloisField 2 128) (Fin 376) (Fin 16) (Fin 26) (Fin 156) Empty 2 26 26 2 2,
      π.m0 + 1 = 256 ∧ π.dq = 179 ∧ π.e2 93 93 = 1671 ∧ π.e3 93 93 = 6652 ∧
      (π.A = (fun g i => if i = g then 1 else 0) ∧ π.B' = π.A ∧ π.cy = π.cx ∧ Function.Injective π.cx ∧ π.Cf = 1) ∧
      (Function.Injective π.lane ∧ Function.Surjective π.pk ∧ π.tr = Algebra.trace _ _ ∧ π.Q = 0 ∧ π.Pd = 0) ∧
      π.Witness (fun _ _ _ => 1) ∧ ¬ π.Witness (fun _ _ _ => 0) ∧
      ∃ Pn : Fin 376 → (GaloisField 2 16)[X], (∀ i ∈ [π.N1, π.N2, π.M1, π.M2, π.M3, π.M3'], Pn i = 0) ∧
        (∀ i, (Pn i).natDegree < 2 * (π.m0 + 1)) ∧
        (∀ p, ∀ j < π.m0 + 1, π.num (π.ext fun i => algebraMap _ _ (Pn i)) p j
          + wt π.h none * π.Q p j (π.ext fun i => algebraMap _ _ (Pn i)) = 0) ∧
        ∑ i, ∑ c, ∑ j ∈ range (π.m0 + 2),
          (π.Pd i c).coeff j * algebraMap _ _ (π.ext (fun i => algebraMap _ _ (Pn i)) i c j) = 0 ∧
        comp 2 π.tr (2 - 1) (Pn π.M3') = 0 := by
  have hB := GaloisField.finrank 2 (n := 16) (by norm_num)
  have hF := GaloisField.finrank 2 (n := 128) (by norm_num)
  let e := Module.finBasisOfFinrankEq (ZMod 2) _ hB
  let b := Module.finBasisOfFinrankEq (ZMod 2) _ hF
  let d := (Algebra.traceForm (ZMod 2) (GaloisField 2 16)).dualBasis (traceForm_nondegenerate _ _) e
  have hc : Fintype.card (Fin 156) ≤ Nat.card (GaloisField 2 128) := by
    rw [GaloisField.card 2 128 (by norm_num)]; norm_num
  letI := Fintype.ofFinite (GaloisField 2 128)
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 156) (β := GaloisField 2 128)
    (by rwa [Nat.card_eq_fintype_card] at hc)
  have li : LinearIndependent (ZMod 2) fun g : Fin 26 => b (Fin.castLE (by norm_num) g) :=
    b.linearIndependent.comp _ (Fin.castLE_injective _)
  let pk : Fin 26 → Fin 2 := fun g => ⟨g.1 / 16, by omega⟩
  let c : Fin 26 → Fin 2 × Fin 16 := fun g => (⟨g.1 % 2, by omega⟩, ⟨g.1 / 2, by omega⟩)
  have ci : Function.Injective c := by decide
  refine ⟨{ hμ := two_pos, m0 := 255, dθ := 1651, dq := 179, e := e, es := d
            tr := Algebra.trace _ _
            hd := fun u u' => by
              simp only [d, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
            h := h, hh := h.injective, lane := Fin.castLE (by norm_num)
            N1 := 348, N2 := 349, M1 := 350, M2 := 351, M3 := 365, M3' := 366, cx := c, cy := c
            pk := pk, β := fun g => b (Fin.castLE (by norm_num) g)
            hβ := fun p v hv g hg => (linearIndependent_iff'.1 li) _ v
              (by rw [← hv]; exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]) g (by simp [hg])
            A := fun g i => if i = g then 1 else 0, B' := fun g i => if i = g then 1 else 0
            Cf := 1, Q := 0, dQ := by simp, err := 0, mon := Empty.elim
            hmon := fun e => e.elim, hmon0 := fun e => e.elim, dmon := fun e => e.elim
            Om := 0, dOm := by simp, Pd := 0, dPd := by simp
            pub := fun ω => -∑ j ∈ range 256, ω.τ ^ j * ∑ g : Fin 26, ω.κ ^ ((pk g).1 + 1) *
              b (Fin.castLE (by norm_num) g) * ∑ l, (wt h (some l)).eval ω.ζ
            hOm := by simp }, rfl, rfl, ?_, ?_, ⟨rfl, rfl, rfl, ci, rfl⟩,
    ⟨Fin.castLE_injective (by norm_num), (by decide : Function.Surjective pk), rfl, rfl, rfl⟩, ?_, ?_,
    fun i => if i.1 < 156 then ∑ n ∈ range 512, monomial n (∑ u, e u) else 0,
    fun i hi => if_neg ((by simp : ∀ i ∈ ([348, 349, 350, 351, 365, 366] : List (Fin 376)), ¬ i.1 < 156) i hi), fun i => ?_, fun p j hj => ?_,
    by simp, by simp [comp]⟩
  · simp [IOP.e2, hB]
  · simp [IOP.e3, hB]
  · simp [IOP.Witness, CharTwo.add_self_eq_zero]
  · simpa [IOP.Witness] using ⟨0, by norm_num⟩
  · show _ < 512
    dsimp only
    split_ifs
    · exact (natDegree_sum_le_of_forall_le _ _ (n := 511) fun n hn => (natDegree_monomial_le _).trans
        (by have := mem_range.1 hn; omega)).trans_lt (by norm_num)
    · simp
  · have hj : j < 256 := hj
    have one : ∑ l, wt h (some l) = 1 := Lagrange.sum_basis h.injective.injOn univ_nonempty
    have lt : ∀ i : Fin 26, 2 * j + i.1 % 2 < 512 := fun i => by omega
    simp only [IOP.num, IOP.ext_poly]
    simp [combP, c, coeff_monomial, lt, Finsupp.single_apply, Fintype.sum_option, ite_and,
      apply_ite, one, ← sum_add_distrib, ← smul_add, CharTwo.add_self_eq_zero]

section full
variable {k B F K : Type*} [Field k] [Field B] [Algebra k B] [Field F] [Algebra k F] [Field K] [Algebra B K]
  [FiniteDimensional k B] [FiniteDimensional k F] [Fintype F]
  {U G Ln Eq ι Yt At : Type*} [Fintype U] [DecidableEq U] [Fintype G] [Fintype Ln] [Fintype Eq]
  [DecidableEq Ln] [Fintype ι] [DecidableEq ι] [Fintype Yt] [Fintype At] {μ nc nd np nθ w t : ℕ} {n : Fin t → ℕ}
namespace IOP
section
variable {I : Type*} [Fintype I]
variable (π : IOP k B F I U G Ln Eq μ nc nd np nθ)

open Classical in
/-- rounds 3 and 4 after coin ω: off eps3, at most ((a-1)/t)^t of the ∏ n_j position tuples
(one per stratum) hit unerased columns in S = S(g) that pass the three checks. -/
def Doomed4 (r r' a : ℕ) (x : ι → B) (pos : ι → Σ j, Fin (n j)) (col : ι → I → B) (S : Finset ι)
    (ω : Co F nθ) : Prop :=
  ∀ P : F[X], P.natDegree ≤ 2 * π.m0 + 1 → P.coeff π.m0 = π.pub ω →
    ∃ Bad3 : F → Prop, Dn Bad3 (Fintype.card F) (π.e3 r r') ∧
    ∀ ξ, ¬ Bad3 ξ → ∀ b1 b2, IsBr k (ω.τ * ξ) b1 → IsBr k ξ⁻¹ b2 → ∀ z1 z2 z3 : B[X],
      z1.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F →
      z2.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F →
      z3.natDegree < μ * (π.m0 + 1) + μ * Module.finrank k F → π.V0 ω P ξ z1 z2 z3 →
    #{y : (∀ j, Fin (n j)) | ∀ j, ∃ q ∈ S, pos q = ⟨j, y j⟩ ∧
        π.ChkA (fun i _ => col q i) ω.ζ (ω.τ * ξ) b1 π.N1 π.M1 z1 (x q) ∧
        π.ChkA (fun i _ => col q i) ω.ζ ξ⁻¹ b2 π.N2 π.M2 z2 (x q) ∧
        π.Chk3 (fun i _ => col q i) ω ξ b2 z3 (x q)} * t ^ t ≤ (a - 1) ^ t

lemma hits (pos : ι → Σ j, Fin (n j)) (S : Finset ι) (p : ι → Prop) (a : ℕ)
    (h : ∀ S' ⊆ S, (∀ q ∈ S', p q) → #S' < a)
    {_ : DecidablePred fun y : (∀ j, Fin (n j)) => ∀ j, ∃ q ∈ S, pos q = ⟨j, y j⟩ ∧ p q} :
    #{y : (∀ j, Fin (n j)) | ∀ j, ∃ q ∈ S, pos q = ⟨j, y j⟩ ∧ p q} * t ^ t ≤ (a - 1) ^ t := by
  classical
  have h1 := h (S.filter p) (filter_subset _ _) fun q hq => (mem_filter.1 hq).2
  have h2 := eps4 t (a - 1) n ((S.filter p).image pos) (card_image_le.trans (by omega))
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun y hy => ?_)) h2
  simp only [mem_filter, mem_univ, true_and, mem_image] at hy ⊢
  intro j; obtain ⟨q, a1, a2, a3⟩ := hy j; exact ⟨q, ⟨a1, a3⟩, a2⟩

lemma doomed4 {r r' a : ℕ} {x : ι → B} (pos : ι → Σ j, Fin (n j)) {col : ι → I → B} {S : Finset ι}
    {ω : Co F nθ} (h3 : μ * (π.m0 + 1) + μ * Module.finrank k F + r' ≤ a)
    (h : #S < a ∨ π.Doomed r r' x col S ω) : π.Doomed4 r r' a x pos col S ω := by
  intro P hP hct
  rcases h with h | h
  · exact ⟨fun _ => False, by simp [Dn], fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      hits pos S _ a fun S' h1 _ => (card_le_card h1).trans_lt h⟩
  · obtain ⟨B3, b3, H⟩ := h P hP hct
    exact ⟨B3, b3, fun ξ a1 b1 b2 a2 a3 z1 z2 z3 d1 d2 d3 hV => hits pos S _ a fun S' h1 h2 =>
      (H ξ a1 b1 b2 a2 a3 z1 z2 z3 d1 d2 d3 hV S' h1 h2).trans_le h3⟩

open Classical in
/-- **The honest prover is not doomed**, under the hypotheses of complete, once more than e3 values of ξ are valid
and the bound of the last round is below the number of tuples of positions. -/
theorem not_doomed4 (r r' a : ℕ) (x : ι → B) {pos : ι → Σ j, Fin (n j)} (hpos : Function.Surjective pos)
    (Pn : I → B[X]) (hf : ∀ i, (Pn i).natDegree < μ * (π.m0 + 1))
    (he : ∀ e, π.err e (π.ext fun i => algebraMap _ _ (Pn i)) = 0)
    (hQ : ∀ p, ∀ j < π.m0 + 1, π.num (π.ext fun i => algebraMap _ _ (Pn i)) p j
      + wt π.h none * π.Q p j (π.ext fun i => algebraMap _ _ (Pn i)) = 0)
    (hp : ∑ i, ∑ c, ∑ j ∈ range (π.m0 + 2),
      (π.Pd i c).coeff j * algebraMap k F (π.ext (fun i => algebraMap _ _ (Pn i)) i c j) = 0)
    (hM : comp μ π.tr (μ - 1) (Pn π.M3') = 0) (ω : Co F nθ) (hτ : ω.τ ≠ 0)
    (hv : π.e3 r r' < #{ξ : F | Valid k ω.τ ξ}) (ha : (a - 1) ^ t < (∏ j, n j) * t ^ t) :
    ¬ π.Doomed4 r r' a x pos (fun q i => (Pn i).eval (x q)) univ ω := by
  intro hD
  obtain ⟨P, h1, h2, h3⟩ := π.complete Pn hf he hQ hp hM ω hτ
  obtain ⟨Bad3, b3, H⟩ := hD P h1 h2
  obtain ⟨ξ, hξ, hn⟩ := exists_mem_notMem_of_card_lt_card
    ((Nat.le_of_mul_le_mul_right b3 Fintype.card_pos).trans_lt hv)
  obtain ⟨v0, v1, v2⟩ := (mem_filter.1 hξ).2
  obtain ⟨b1, i1⟩ := isBr_exists v1
  obtain ⟨b2, i2⟩ := isBr_exists v2
  obtain ⟨d1, d3, c1⟩ := π.complete_columns Pn hf ω _ ξ i1 i2 π.N1 π.M1
  obtain ⟨d2, -, c2⟩ := π.complete_columns Pn hf ω _ ξ i2 i2 π.N2 π.M2
  have := H ξ (by simpa using hn) b1 b2 i1 i2 _ _ _ d1 d2 d3 (h3 ξ v0 b1 b2 i1 i2)
  rw [filter_true_of_mem fun y _ j => (hpos ⟨j, y j⟩).elim fun q hq =>
    ⟨q, mem_univ _, hq, (c1 _).1, (c2 _).1, (c1 _).2⟩] at this
  simp only [card_univ, Fintype.card_pi, Fintype.card_fin] at this
  omega

end
section
variable (π : IOP k B F (Fin w) U G Ln Eq μ nc nd np nθ)
lemma fits_of {x : ι → B} {col : ι → Fin w → B} {U0 : ι → K} {kk r a : ℕ} (i0 : Fin w)
    {sd : Fin (r + 1) → K × K} (h : ¬ SeededPinCounts.Bad x (fun i q => col q i) U0 kk r a sd) {g : K[X]}
    (hg : g.degree < (kk + r : ℕ)) (ha : a ≤ #(SeededPinCounts.agree x (fun i q => col q i) U0 sd g)) :
    ∃ φ, FractionTupleList.Fits x col kk r φ (SeededPinCounts.agree x (fun i q => col q i) U0 sd g) := by
  have : ∃ D : B[X], _ := not_not.1 fun hc => h ⟨g, hg, ha, hc⟩
  obtain ⟨D, hD⟩ := this
  choose P hP using hD
  exact ⟨_, D, P, (hP i0).1, (hP i0).2.1, fun i => (hP i).2.2.1, fun _ => rfl,
    fun q hq i => (hP i).2.2.2 q hq⟩

/-- the extractor succeeds on S: the unique tuple that fits S expands to a witness. -/
def Extracts (r : ℕ) (x : ι → B) (col : ι → Fin w → B) (S : Finset ι) : Prop :=
  ∃ φ, FractionTupleList.Fits x col (μ * (π.m0 + 1)) r φ S ∧ (∀ φ', FractionTupleList.Fits x col (μ * (π.m0 + 1)) r φ' S → φ' = φ) ∧
    π.Witness (π.ext φ)

/-- on the columns of rows Pn, the extractor succeeds exactly when the committed table is a witness. -/
theorem extracts_iff (r : ℕ) {x : ι → B} (hx : Function.Injective x) (Pn : Fin w → B[X])
    (hf : ∀ i, (Pn i).natDegree < μ * (π.m0 + 1)) {S : Finset ι} (hS : μ * (π.m0 + 1) + 2 * r ≤ #S) :
    π.Extracts r x (fun q i => (Pn i).eval (x q)) S ↔
      π.Witness fun i c j => π.e.coord c.2 ((Pn i).coeff (μ * j + c.1)) := by
  have f : FractionTupleList.Fits x (fun q i => (Pn i).eval (x q)) (μ * (π.m0 + 1)) r
      (fun i => algebraMap _ _ (Pn i)) S :=
    ⟨1, Pn, one_ne_zero, by simp, fun i => degree_le_natDegree.trans_lt (by
      exact_mod_cast (hf i).trans_le (Nat.le_add_right _ _)), by simp, by simp⟩
  rw [← funext₃ (π.ext_poly Pn)]
  exact ⟨fun ⟨φ, _, h, hw⟩ => h _ f ▸ hw, fun hw => ⟨_, f, fun _ h => FractionTupleList.names hx hS h f, hw⟩⟩

open Classical in
/-- **Soundness, unique-decoding form, all four rounds.** ι = unerased columns, at positions pos; seeds (y_j,a_j) from
subsets of K; a ≥ max(k+3r, k+μf+r). eps1 is the seeded pin bound. -/
theorem unique_decoding_full (r a : ℕ) {x : ι → B} (hx : Function.Injective x) (pos : ι → Σ j, Fin (n j))
    (col : ι → Fin w → B) (U0 : ι → K) {iy : Yt → K} (hy : Function.Injective iy) {ia : At → K}
    (hia : Function.Injective ia) (h2 : μ * (π.m0 + 1) + 3 * r ≤ a)
    (h3 : μ * (π.m0 + 1) + μ * Module.finrank k F + r ≤ a) :
    ∃ Bad1 : (Fin (r + 1) → Yt × At) → Prop,
      (Bad1 = fun sd => SeededPinCounts.Bad x (fun i q => col q i) U0 (μ * (π.m0 + 1)) r a (SeededPinCounts.sd iy ia sd)) ∧
      #{sd | Bad1 sd} * (a - (r + 1)).choose (μ * (π.m0 + 1) + r) ≤
        (Fintype.card At + (w - 1) * Fintype.card Yt) ^ (r + 1)
          * (Fintype.card ι).choose (μ * (π.m0 + 1) + 2 * r + 1) ∧
      ∀ sd, ¬ Bad1 sd → ∀ g : K[X], g.degree < (μ * (π.m0 + 1) + r : ℕ) →
        π.Extracts r x col (SeededPinCounts.agree x (fun i q => col q i) U0 (SeededPinCounts.sd iy ia sd) g) ∨
        ∃ Bad2 : Co F nθ → Prop, Dn Bad2 (Fintype.card F) (π.e2 r r) ∧ ∀ ω, ω.τ ≠ 0 → ¬ Bad2 ω →
          π.Doomed4 r r a x pos col (SeededPinCounts.agree x (fun i q => col q i) U0 (SeededPinCounts.sd iy ia sd) g) ω := by
  have h1 : μ * (π.m0 + 1) + 2 * r + 1 ≤ a := by
    have := Nat.mul_pos π.hμ (Module.finrank_pos (R := k) (M := F)); omega
  refine ⟨_, rfl, by convert SeededPinCounts.pin_sharp hx (fun i q => col q i) U0 _ r a h1 h2 hy hia, fun sd hb g hg => ?_⟩
  by_cases ha : a ≤ #(SeededPinCounts.agree x (fun i q => col q i) U0 (SeededPinCounts.sd iy ia sd) g)
  · obtain ⟨φ, hφ⟩ := fits_of π.N1 hb hg ha
    by_cases hw : π.Witness (π.ext φ)
    · exact Or.inl ⟨φ, hφ, fun φ' h => FractionTupleList.names hx (by omega) h hφ, hw⟩
    · obtain ⟨B2, b2, H⟩ := π.sound24' r hx col φ hw
      exact Or.inr ⟨B2, b2, fun ω hτ h => π.doomed4 pos h3 (Or.inr (H ω hτ h _ hφ))⟩
  · exact Or.inr ⟨fun _ => False, by simp [Dn], fun ω _ _ => π.doomed4 pos h3 (Or.inl (by omega))⟩

end
end IOP
end full

/-- The round errors at the parameters of Section G (n = 2^16, k = 512, w = 376 rows, |K| = 2^64, r = 93, a = 861, t = 16,
m1 = 156, nc = 26, q = 180, degree of the glue monomials 1651): eps1 ≤ 2^-200, eps4 ≤ 2^-100, and the numerators of eps2, eps3. -/
theorem cert :
    (2^64 + 375 * 2^64) ^ 94 * Nat.choose (2^16) 699 * 2^200 ≤ (2^128) ^ 94 * Nat.choose 767 605 ∧
    860 ^ 16 * 2^100 ≤ (2^16) ^ 16 ∧
    max (max (16 * 93 + 156 + 26 + 1) (max (2 * 156) (156 + 179) + 256 + 2 * 93 + 2)) 1651 = 1671 ∧
    4 * (16 * 93) + 2 * 256 + 2 * 93 + 2 = 6652 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

#print axioms coin3
#print axioms ct_formula
#print axioms reduce
#print axioms exists_series
#print axioms Data.case_pole
#print axioms Data.coin2
#print axioms Data.coin3_protocol
#print axioms Data.complete
#print axioms IOP.sound24
#print axioms honest_Q
#print axioms exists_Om
#print axioms eps4
#print axioms IOP.sound24'
#print axioms IOP.ext_poly
#print axioms IOP.complete
#print axioms IOP.complete_columns
#print axioms invalid_count
#print axioms IOP.not_doomed4
#print axioms IOP.extracts_iff
#print axioms IOP.num_node
#print axioms IOP.unique_decoding_full
#print axioms cert
#print axioms instance_with_glue
#print axioms instance_at_parameters
end RowLeaf
