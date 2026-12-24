import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree

/-! Certificates that the roots of a set polynomial lie on one side of an F2-linear bit, in characteristic 2 (Section F). -/

open Polynomial

namespace Part

variable {F : Type*} [Field F]

/-- s is an Artin-Schreier value: u^2 + u = s is solvable in F. -/
def AS (s : F) : Prop := ∃ u : F, u ^ 2 + u = s

/-- The norm form P^2 + P Q + s Q^2. -/
def nf {R : Type*} [CommRing R] (s P Q : R) : R := P ^ 2 + P * Q + s * Q ^ 2

/-- The linear polynomial aX + c. -/
noncomputable def lin (a c : F) : F[X] := C a * X + C c

@[simp] lemma eval_lin (a c t : F) : (lin a c).eval t = a * t + c := by simp [lin]

lemma natDegree_lin {a : F} (ha : a ≠ 0) (c : F) : (lin a c).natDegree = 1 :=
  natDegree_linear ha

lemma two_poly [CharP F 2] : (2 : F[X]) = 0 := CharTwo.two_eq_zero

/-! ## Additive Hilbert 90 for a finite field of characteristic 2 -/

/-- Additive Hilbert 90: u^2+u = s is solvable iff Tr s = 0. -/
theorem AS_iff_trace [Finite F] [CharP F 2] [Algebra (ZMod 2) F] (s : F) :
    AS s ↔ Algebra.trace (ZMod 2) F s = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  let e := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  have he : ∀ u : F, e u = u ^ 2 := by
    intro u
    simp [e]
  let φ : F →ₗ[ZMod 2] F := e.toLinearMap + LinearMap.id
  have hφ : ∀ u, φ u = u ^ 2 + u := by intro u; simp [φ, he]
  have hle : LinearMap.range φ ≤ LinearMap.ker (Algebra.trace (ZMod 2) F) := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, hφ, map_add, ← he, Algebra.trace_eq_of_algEquiv]
    exact CharTwo.add_self_eq_zero _
  have hker : LinearMap.ker φ ≤ Submodule.span (ZMod 2) {(1 : F)} := by
    intro u hu
    rw [LinearMap.mem_ker, hφ] at hu
    have : u * (u - 1) = 0 := by linear_combination hu - u * h2
    rcases mul_eq_zero.1 this with h | h
    · simp [h]
    · rw [sub_eq_zero.1 h]; exact Submodule.mem_span_singleton_self _
  have h1 := Submodule.finrank_mono hker
  rw [finrank_span_singleton one_ne_zero] at h1
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  have h4 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod 2) F)
  rw [LinearMap.range_eq_top.2 (Algebra.trace_surjective (ZMod 2) F), finrank_top,
    Module.finrank_self] at h4
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [← LinearMap.mem_ker, ← heq]
  simp only [AS, LinearMap.mem_range, hφ]

/-! ## Degrees of the norm form (any characteristic) -/

/-- Degree part: for a ≠ 0, 2 deg P ≤ deg O, and 2 deg Q + 1 ≤ deg O if Q ≠ 0. -/
theorem nf_degree {a : F} (ha : a ≠ 0) (c : F) (P Q : F[X]) :
    2 * P.natDegree ≤ (nf (lin a c) P Q).natDegree ∧
    (Q ≠ 0 → 2 * Q.natDegree + 1 ≤ (nf (lin a c) P Q).natDegree) := by
  by_cases hQ : Q = 0
  · simp [nf, hQ]
  have hs := natDegree_lin ha c
  have hs0 : lin a c ≠ 0 := by intro h; simp [h] at hs
  have d1 : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow _ _
  have d2 : (P * Q).natDegree ≤ P.natDegree + Q.natDegree := natDegree_mul_le
  have d3 : (lin a c * Q ^ 2).natDegree = 1 + 2 * Q.natDegree := by
    rw [natDegree_mul hs0 (pow_ne_zero _ hQ), hs, natDegree_pow]
  rcases le_or_gt P.natDegree Q.natDegree with h | h
  · have d4 := natDegree_add_le (P ^ 2) (P * Q)
    have : (nf (lin a c) P Q).natDegree = 1 + 2 * Q.natDegree := by
      rw [nf, natDegree_add_eq_right_of_natDegree_lt (by omega), d3]
    constructor
    · omega
    · intro _; omega
  · have d4 := natDegree_add_le (P * Q) (lin a c * Q ^ 2)
    have : (nf (lin a c) P Q).natDegree = 2 * P.natDegree := by
      rw [nf, add_assoc, natDegree_add_eq_left_of_natDegree_lt (by omega), d1]
    constructor
    · omega
    · intro _; omega

/-- Coarser form: deg P, deg Q ≤ deg O / 2. -/
theorem nf_degree_half {a : F} (ha : a ≠ 0) (c : F) (P Q : F[X]) :
    P.natDegree ≤ (nf (lin a c) P Q).natDegree / 2 ∧
    Q.natDegree ≤ (nf (lin a c) P Q).natDegree / 2 := by
  obtain ⟨h1, h2⟩ := nf_degree ha c P Q
  refine ⟨by omega, ?_⟩
  by_cases hQ : Q = 0
  · simp [hQ]
  · have := h2 hQ; omega

/-- The form is anisotropic over F[X]; O = 0 IS represented (P = Q = 0), so the norm-form check
does not by itself give O ≠ 0. -/
theorem nf_eq_zero_iff {a : F} (ha : a ≠ 0) (c : F) (P Q : F[X]) :
    nf (lin a c) P Q = 0 ↔ P = 0 ∧ Q = 0 := by
  constructor
  · intro h
    by_cases hQ : Q = 0
    · simpa [nf, hQ] using h
    · have := (nf_degree ha c P Q).2 hQ
      simp [h] at this
  · rintro ⟨rfl, rfl⟩; simp [nf]

/-! ## Two-hint form U^2 + U + aX + c = h O -/

/-- Two-hint soundness: every root t of O has a t + c an Artin-Schreier value. No splitting needed. -/
theorem AS_sound [CharP F 2] {a c t : F} {U h O : F[X]}
    (H : U ^ 2 + U + lin a c = h * O) (ht : O.IsRoot t) : AS (a * t + c) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have := congrArg (eval t) H
  simp only [eval_add, eval_pow, eval_lin, eval_mul, ht.eq_zero, mul_zero] at this
  exact ⟨U.eval t, by linear_combination this - (a * t + c) * h2⟩

/-- For a ≠ 0, h = 0 is impossible; so is O = 0. -/
theorem AS_ne_zero {a c : F} (ha : a ≠ 0) {U h O : F[X]}
    (H : U ^ 2 + U + lin a c = h * O) : h ≠ 0 ∧ O ≠ 0 := by
  have : h * O ≠ 0 := by
    intro h0
    have h1 : nf (lin a c) U 1 = 0 := by rw [← h0, ← H]; simp [nf]
    simpa using ((nf_eq_zero_iff ha c U 1).1 h1).2
  exact mul_ne_zero_iff.1 this

lemma AS_complete_prod [CharP F 2] (a c : F) (S : Multiset F) (hS : ∀ t ∈ S, AS (a * t + c)) :
    ∃ U h : F[X], U ^ 2 + U + lin a c = h * (S.map (X - C ·)).prod := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h2p : (2 : F[X]) = 0 := two_poly
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, lin a c, by simp⟩
  | cons t S ih =>
    obtain ⟨U, h, H⟩ := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    obtain ⟨u, hu⟩ := hS t (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons]
    generalize (S.map (X - C ·)).prod = O at H ⊢
    have Ht := congrArg (eval t) H
    simp only [eval_add, eval_pow, eval_lin, eval_mul] at Ht
    have : ∃ e : F, h.eval t + e + e ^ 2 * O.eval t = 0 := by
      by_cases h0 : O.eval t = 0
      · exact ⟨-h.eval t, by simp [h0]⟩
      · obtain ⟨e, he⟩ : ∃ e, e * O.eval t = u - U.eval t :=
          ⟨(u - U.eval t) / O.eval t, div_mul_cancel₀ _ h0⟩
        refine ⟨e, mul_right_cancel₀ h0 ?_⟩
        linear_combination (-1) * Ht + hu + (1 + e * O.eval t + (u - U.eval t)) * he
          + ((U.eval t) ^ 2 - u * U.eval t + (a * t + c)) * h2
    obtain ⟨e, he⟩ := this
    obtain ⟨h', hh'⟩ : X - C t ∣ h + C e + C e ^ 2 * O := by
      rw [dvd_iff_isRoot]; simpa [IsRoot] using he
    exact ⟨U + C e * O, h', by linear_combination H + O * hh' + (U * C e * O) * h2p⟩

/-- Two-hint completeness, repeated roots included (Hensel), with deg U < deg O and the bound on h. -/
theorem AS_complete [CharP F 2] (a c : F) {O : F[X]} (hO : O ≠ 0) (hs : O.Splits)
    (hS : ∀ t, O.IsRoot t → AS (a * t + c)) :
    ∃ U h : F[X], U ^ 2 + U + lin a c = h * O ∧ U.degree < O.degree ∧
      h.natDegree ≤ max 1 (2 * U.natDegree) - O.natDegree := by
  have h2p : (2 : F[X]) = 0 := two_poly
  obtain ⟨U, h, H⟩ := AS_complete_prod a c O.roots fun t ht => hS t ((mem_roots hO).1 ht)
  have hl : O.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hO
  have hC : (C O.leadingCoeff⁻¹ : F[X]) * C O.leadingCoeff = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hl, C_1]
  have hp := hs.eq_prod_roots
  have H' : U ^ 2 + U + lin a c = (h * C O.leadingCoeff⁻¹) * O := by
    linear_combination H - h * C O.leadingCoeff⁻¹ * hp - h * (O.roots.map (X - C ·)).prod * hC
  have hd := EuclideanDomain.div_add_mod U O
  have H'' : (U % O) ^ 2 + U % O + lin a c
      = (h * C O.leadingCoeff⁻¹ - U / O - (U / O) ^ 2 * O) * O := by
    linear_combination H' + (1 + U + O * (U / O) + U % O) * hd - (O * (U / O) * (U % O)) * h2p
  refine ⟨_, _, H'', degree_mod_lt U hO, ?_⟩
  generalize (h * C O.leadingCoeff⁻¹ - U / O - (U / O) ^ 2 * O) = k at H''
  generalize U % O = V at H''
  by_cases hk : k = 0
  · simp [hk]
  have e1 := natDegree_mul hk hO
  rw [← H''] at e1
  have e2 := natDegree_add_le (V ^ 2 + V) (lin a c)
  have e3 := natDegree_add_le (V ^ 2) V
  have e4 : (V ^ 2).natDegree = 2 * V.natDegree := natDegree_pow _ _
  have e5 : (lin a c).natDegree ≤ 1 := natDegree_linear_le
  omega

/-- The two-hint iff, abstract form. -/
theorem AS_iff [CharP F 2] (a c : F) {O : F[X]} (hO : O ≠ 0) (hs : O.Splits) :
    (∃ U h : F[X], U ^ 2 + U + lin a c = h * O) ↔ ∀ t, O.IsRoot t → AS (a * t + c) :=
  ⟨fun ⟨_, _, H⟩ _ ht => AS_sound H ht,
   fun hS => let ⟨U, h, H, _⟩ := AS_complete a c hO hs hS; ⟨U, h, H⟩⟩

/-! ## One-hint norm form O = P^2 + PQ + (aX+c) Q^2 -/

lemma nf_mul {R : Type*} [CommRing R] (s P Q P' Q' : R) :
    nf s P Q * nf s P' Q' = nf s (P * P' - s * Q * Q') (P * Q' + Q * P' + Q * Q') := by
  simp only [nf]; ring

/-- Soundness half of the norm-form partition lemma. Needs neither splitting nor a ≠ 0 nor perfectness;
s is any polynomial. -/
theorem nf_sound [CharP F 2] (s : F[X]) {t : F} (ht : ¬ AS (s.eval t)) :
    ∀ P Q : F[X], nf s P Q ≠ 0 → Even ((nf s P Q).rootMultiplicity t) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  intro P Q
  induction hn : (nf s P Q).rootMultiplicity t using Nat.strong_induction_on generalizing P Q with
  | _ n ih =>
  intro hO
  by_cases hr : (nf s P Q).IsRoot t
  swap
  · rw [← hn, rootMultiplicity_eq_zero hr]; exact Even.zero
  have he : (P.eval t) ^ 2 + P.eval t * Q.eval t + s.eval t * (Q.eval t) ^ 2 = 0 := by
    simpa [IsRoot, nf] using hr
  have hQ : Q.eval t = 0 := by
    by_contra hQ
    apply ht
    refine ⟨P.eval t / Q.eval t, ?_⟩
    field_simp
    linear_combination he - s.eval t * (Q.eval t) ^ 2 * h2
  have hP : P.eval t = 0 := by simpa [hQ] using he
  obtain ⟨P', rfl⟩ := dvd_iff_isRoot.2 hP
  obtain ⟨Q', rfl⟩ := dvd_iff_isRoot.2 hQ
  have hf : nf s ((X - C t) * P') ((X - C t) * Q') = nf s P' Q' * (X - C t) ^ 2 := by
    simp only [nf]; ring
  rw [hf] at hO hn
  have hO' := left_ne_zero_of_mul hO
  rw [rootMultiplicity_mul_X_sub_C_pow hO'] at hn
  rw [← hn]
  exact (ih _ (by omega) P' Q' rfl hO').add even_two

/-- Values of the norm form are a submonoid. -/
def norms {R : Type*} [CommRing R] (s : R) : Submonoid R where
  carrier := {O | ∃ P Q, O = nf s P Q}
  one_mem' := ⟨1, 0, by simp [nf]⟩
  mul_mem' := by
    rintro _ _ ⟨P, Q, rfl⟩ ⟨P', Q', rfl⟩
    exact ⟨_, _, nf_mul ..⟩

/-- Completeness half of the norm-form partition lemma; perfectness makes constants squares. -/
theorem nf_complete [CharP F 2] [PerfectRing F 2] {a : F} (ha : a ≠ 0) (c : F) {O : F[X]}
    (hs : O.Splits) (hS : ∀ t, ¬ AS (a * t + c) → Even (O.rootMultiplicity t)) :
    ∃ P Q, O = nf (lin a c) P Q := by
  classical
  have h2p : (2 : F[X]) = 0 := two_poly
  have hC : ∀ x : F, C x ∈ norms (lin a c) := by
    intro x
    obtain ⟨r, hr⟩ := surjective_frobenius F 2 x
    exact ⟨C r, 0, by simp [nf, ← hr, frobenius_def]⟩
  change O ∈ norms (lin a c)
  rw [hs.eq_prod_roots, Finset.prod_multiset_map_count]
  refine Submonoid.mul_mem _ (hC _) (Submonoid.prod_mem _ fun t _ => ?_)
  by_cases ht : AS (a * t + c)
  · apply Submonoid.pow_mem
    obtain ⟨u, hu⟩ := ht
    have hu' : (C u : F[X]) ^ 2 + C u = C a * C t + C c := by
      rw [← C_pow, ← C_add, hu, C_add, C_mul]
    have hi : (C a⁻¹ : F[X]) * C a = 1 := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
    have : X - C t = C a⁻¹ * nf (lin a c) (C u) 1 := by
      simp only [nf, lin]
      linear_combination (-C a⁻¹) * hu' - (X + C t) * hi - (C t + C a⁻¹ * C c) * h2p
    rw [this]
    exact Submonoid.mul_mem _ (hC _) ⟨_, _, rfl⟩
  · obtain ⟨m, hm⟩ := hS t ht
    rw [count_roots, hm]
    exact ⟨(X - C t) ^ m, 0, by simp only [nf]; ring⟩

/-- The norm-form partition lemma, over a perfect field of characteristic 2. -/
theorem nf_iff [CharP F 2] [PerfectRing F 2] {a : F} (ha : a ≠ 0) (c : F) {O : F[X]}
    (hO : O ≠ 0) (hs : O.Splits) :
    (∃ P Q, O = nf (lin a c) P Q) ↔ ∀ t, ¬ AS (a * t + c) → Even (O.rootMultiplicity t) := by
  refine ⟨?_, nf_complete ha c hs⟩
  rintro ⟨P, Q, rfl⟩ t ht
  exact nf_sound _ (by simpa using ht) P Q hO

/-! ## Multiset consequence -/

lemma roots_part (p : F → Prop) [DecidablePred p] {L O0 O1 : F[X]} (hL : L ≠ 0)
    (H : O0 * O1 = L) (h0 : ∀ t, O0.IsRoot t → p t) (h1 : ∀ t, O1.IsRoot t → ¬ p t) :
    O0.roots = L.roots.filter p ∧ O1.roots = L.roots.filter (fun t => ¬ p t) := by
  subst H
  have a0 : ∀ t ∈ O0.roots, p t := fun t ht => h0 t (isRoot_of_mem_roots ht)
  have a1 : ∀ t ∈ O1.roots, ¬ p t := fun t ht => h1 t (isRoot_of_mem_roots ht)
  rw [roots_mul hL, Multiset.filter_add, Multiset.filter_add]
  constructor
  · rw [Multiset.filter_eq_self.2 a0, Multiset.filter_eq_nil.2 a1, add_zero]
  · rw [Multiset.filter_eq_self.2 a1, Multiset.filter_eq_nil.2 fun t ht => not_not.2 (a0 t ht),
      zero_add]

section Finite
variable [Finite F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "Tr" => Algebra.trace (ZMod 2) F

lemma zmod2 (x : ZMod 2) : ¬ x = 0 ↔ x = 1 := by revert x; decide

lemma AS_side1 {eps : F} (he : Tr eps = 1) (s : F) : AS (s + eps) ↔ Tr s = 1 := by
  rw [AS_iff_trace, map_add, he]
  generalize Tr s = x
  revert x; decide

/-- The two-hint iff with the trace: O nonzero and split; hints exist iff all roots have Tr(at+c) = 0. -/
theorem AS_iff_tr (a c : F) {O : F[X]} (hO : O ≠ 0) (hs : O.Splits) :
    (∃ U h : F[X], U ^ 2 + U + lin a c = h * O) ↔ ∀ t, O.IsRoot t → Tr (a * t + c) = 0 := by
  simp only [AS_iff a c hO hs, AS_iff_trace]

/-- The norm-form partition lemma in trace form (finite field). -/
theorem nf_iff_tr {a : F} (ha : a ≠ 0) (c : F) {O : F[X]} (hO : O ≠ 0) (hs : O.Splits) :
    (∃ P Q, O = nf (lin a c) P Q) ↔ ∀ t, Tr (a * t + c) = 1 → Even (O.rootMultiplicity t) := by
  simp only [nf_iff ha c hO hs, AS_iff_trace, zmod2]

omit [CharP F 2] in
/-- Every F2-linear bit is t ↦ Tr(a t). -/
theorem bit_is_trace (f : F →ₗ[ZMod 2] ZMod 2) : ∃! a : F, ∀ t, f t = Tr (a * t) := by
  have hD : ∀ b t, (Algebra.traceForm (ZMod 2) F).toDual (traceForm_nondegenerate (ZMod 2) F) b t
      = Tr (b * t) := fun b t => by simp [LinearMap.BilinForm.toDual_def]
  obtain ⟨a, ha⟩ := ((Algebra.traceForm (ZMod 2) F).toDual
    (traceForm_nondegenerate (ZMod 2) F)).surjective f
  have hat : ∀ t, f t = Tr (a * t) := fun t => by rw [← ha, hD]
  refine ⟨a, hat, fun b hb => ((Algebra.traceForm (ZMod 2) F).toDual
    (traceForm_nondegenerate (ZMod 2) F)).injective (LinearMap.ext fun t => ?_)⟩
  rw [hD, hD, ← hb, ← hat]

/-- Part soundness, two-hint form: exact multiset partition, duplicates allowed.
L ≠ 0 is a hypothesis here; for a ≠ 0 it follows from AS_ne_zero. -/
theorem part_sound_AS {a eps : F} (he : Tr eps = 1) {L O0 O1 U0 h0 U1 h1 : F[X]} (hL : L ≠ 0)
    (H : O0 * O1 = L) (H0 : U0 ^ 2 + U0 + lin a 0 = h0 * O0)
    (H1 : U1 ^ 2 + U1 + lin a eps = h1 * O1) :
    O0.roots = L.roots.filter (fun t => Tr (a * t) = 0) ∧
    O1.roots = L.roots.filter (fun t => Tr (a * t) = 1) := by
  have := roots_part (fun t => Tr (a * t) = 0) hL H
    (fun t ht => by simpa [AS_iff_trace] using AS_sound H0 ht)
    (fun t ht => (zmod2 _).2 ((AS_side1 he _).1 (AS_sound H1 ht)))
  simpa only [zmod2] using this

omit [Finite F] [Algebra (ZMod 2) F] in
lemma nf_root_AS {a c t : F} {L O P Q : F[X]} (hL : L ≠ 0) (hd : O ∣ L) (hn : L.roots.Nodup)
    (H : O = nf (lin a c) P Q) (ht : O.IsRoot t) : AS (a * t + c) := by
  classical
  by_contra hc
  have hO : O ≠ 0 := ne_zero_of_dvd_ne_zero hL hd
  have e := nf_sound (lin a c) (t := t) (by simpa using hc) P Q (H ▸ hO)
  rw [← H] at e
  have h1 := (rootMultiplicity_pos hO).2 ht
  have h2 := Multiset.nodup_iff_count_le_one.1
    (Multiset.nodup_of_le (roots.le_of_dvd hL hd) hn) t
  rw [count_roots] at h2
  obtain ⟨m, hm⟩ := e
  omega

/-- Part soundness, one-hint norm form: needs L ≠ 0 and duplicate-free. -/
theorem part_sound_nf {a eps : F} (he : Tr eps = 1) {L O0 O1 P0 Q0 P1 Q1 : F[X]} (hL : L ≠ 0)
    (hn : L.roots.Nodup) (H : O0 * O1 = L) (H0 : O0 = nf (lin a 0) P0 Q0)
    (H1 : O1 = nf (lin a eps) P1 Q1) :
    O0.roots = L.roots.filter (fun t => Tr (a * t) = 0) ∧
    O1.roots = L.roots.filter (fun t => Tr (a * t) = 1) := by
  have := roots_part (fun t => Tr (a * t) = 0) hL H
    (fun t ht => by simpa [AS_iff_trace] using nf_root_AS hL (Dvd.intro _ H) hn H0 ht)
    (fun t ht => (zmod2 _).2 ((AS_side1 he _).1 (nf_root_AS hL (Dvd.intro_left _ H) hn H1 ht)))
  simpa only [zmod2] using this

/-- Part completeness: a nonzero split L (duplicates allowed) has a split with BOTH kinds of hints. -/
theorem part_complete {a eps : F} (ha : a ≠ 0) (he : Tr eps = 1) {L : F[X]} (hL : L ≠ 0)
    (hs : L.Splits) : ∃ O0 O1 : F[X], O0 * O1 = L ∧
      (∃ U h, U ^ 2 + U + lin a 0 = h * O0) ∧ (∃ U h, U ^ 2 + U + lin a eps = h * O1) ∧
      (∃ P Q, O0 = nf (lin a 0) P Q) ∧ (∃ P Q, O1 = nf (lin a eps) P Q) := by
  obtain ⟨O0, O1, H, r0, r1⟩ : ∃ O0 O1 : F[X], O0 * O1 = L ∧
      (∀ t ∈ O0.roots, AS (a * t + 0)) ∧ (∀ t ∈ O1.roots, AS (a * t + eps)) := by
    refine ⟨C L.leadingCoeff * ((L.roots.filter fun t => Tr (a * t) = 0).map (X - C ·)).prod,
      ((L.roots.filter fun t => ¬ Tr (a * t) = 0).map (X - C ·)).prod, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
      exact hs.eq_prod_roots.symm
    · intro t ht
      rw [roots_C_mul _ (leadingCoeff_ne_zero.2 hL), roots_multiset_prod_X_sub_C] at ht
      rw [add_zero, AS_iff_trace]
      exact (Multiset.mem_filter.1 ht).2
    · intro t ht
      rw [roots_multiset_prod_X_sub_C] at ht
      rw [AS_side1 he, ← zmod2]
      exact (Multiset.mem_filter.1 ht).2
  have n := mul_ne_zero_iff.1 (H ▸ hL)
  have s0 : O0.Splits := hs.of_dvd hL (Dvd.intro _ H)
  have s1 : O1.Splits := hs.of_dvd hL (Dvd.intro_left _ H)
  have q0 : ∀ t, O0.IsRoot t → AS (a * t + 0) := fun t ht => r0 t ((mem_roots n.1).2 ht)
  have q1 : ∀ t, O1.IsRoot t → AS (a * t + eps) := fun t ht => r1 t ((mem_roots n.2).2 ht)
  refine ⟨O0, O1, H, (AS_iff _ _ n.1 s0).2 q0, (AS_iff _ _ n.2 s1).2 q1,
    nf_complete ha _ s0 fun t ht => ?_, nf_complete ha _ s1 fun t ht => ?_⟩
  · rw [rootMultiplicity_eq_zero fun h => ht (q0 t h)]; exact Even.zero
  · rw [rootMultiplicity_eq_zero fun h => ht (q1 t h)]; exact Even.zero

/-- Two-hint sides: roots of O0 have Tr(a t) = 0, roots of O1 have Tr(a t) ≠ 0. -/
theorem part_sides_AS {a eps : F} (he : Tr eps = 1) {O0 O1 U0 h0 U1 h1 : F[X]}
    (H0 : U0 ^ 2 + U0 + lin a 0 = h0 * O0) (H1 : U1 ^ 2 + U1 + lin a eps = h1 * O1) :
    (∀ t, O0.IsRoot t → Tr (a * t) = 0) ∧ (∀ t, O1.IsRoot t → ¬ Tr (a * t) = 0) :=
  ⟨fun t ht => by simpa [AS_iff_trace] using AS_sound H0 ht,
   fun t ht => (zmod2 _).2 ((AS_side1 he _).1 (AS_sound H1 ht))⟩

/-- L ≠ 0 cannot be dropped from part_sound_nf: L = 0, O0 = 0, O1 = (X - t)^2 meet the
other hypotheses, but the conclusion fails. -/
theorem zero_break (a eps t : F) :
    (0 : F[X]).roots.Nodup ∧ (0 : F[X]) * (X - C t) ^ 2 = 0 ∧ (0 : F[X]) = nf (lin a 0) 0 0 ∧
    (X - C t) ^ 2 = nf (lin a eps) (X - C t) 0 ∧
    ¬ ((0 : F[X]).roots = (0 : F[X]).roots.filter (fun s => Tr (a * s) = 0) ∧
      ((X - C t) ^ 2).roots = (0 : F[X]).roots.filter (fun s => Tr (a * s) = 1)) := by
  refine ⟨by simp, zero_mul _, by simp [nf], by simp [nf], ?_⟩
  rintro ⟨-, h⟩
  have hm : t ∈ ((X - C t) ^ 2).roots :=
    (mem_roots (pow_ne_zero 2 (X_sub_C_ne_zero t))).2 (by simp [IsRoot])
  rw [h] at hm
  simp at hm

/-- The duplicate-free hypothesis cannot be dropped from part_sound_nf: for Tr(a t) = 1,
L = (X - t)^2, O0 = L, O1 = 1 meet the other hypotheses, but the conclusion fails. -/
theorem duplicate_break_inst {a : F} (eps : F) {t : F} (ht : Tr (a * t) = 1) :
    (X - C t) ^ 2 ≠ 0 ∧ (X - C t) ^ 2 * 1 = (X - C t) ^ 2 ∧
    (X - C t) ^ 2 = nf (lin a 0) (X - C t) 0 ∧ (1 : F[X]) = nf (lin a eps) 1 0 ∧
    ¬ (((X - C t) ^ 2).roots = ((X - C t) ^ 2).roots.filter (fun s => Tr (a * s) = 0) ∧
      (1 : F[X]).roots = ((X - C t) ^ 2).roots.filter (fun s => Tr (a * s) = 1)) := by
  have hne : (X - C t) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero t)
  refine ⟨hne, mul_one _, by simp [nf], by simp [nf], ?_⟩
  rintro ⟨h, -⟩
  have hm : t ∈ ((X - C t) ^ 2).roots := (mem_roots hne).2 (by simp [IsRoot])
  rw [h] at hm
  have h2 : Tr (a * t) = 0 := (Multiset.mem_filter.1 hm).2
  rw [ht] at h2
  exact absurd h2 (by decide)

/-- Some element has trace 1. -/
lemma exists_trace_one : ∃ eps : F, Tr eps = 1 := Algebra.trace_surjective (ZMod 2) F 1

end Finite

/-- Bucket derivations: Bucket f flt O says O was derived for the range polynomial f
and filter flt by base, union of ranges with equal filter, and splits in which the
DROPPED sibling O' carries a hint (either form) for (a, c). No Insert, no free Union. -/
inductive Bucket : F[X] → List (F × F) → F[X] → Prop
  | base (f) : Bucket f [] f
  | union {f g flt O O'} : Bucket f flt O → Bucket g flt O' → Bucket (f * g) flt (O * O')
  | splitNf {f flt L} (a c O P Q) : Bucket f flt L → O * nf (lin a c) P Q = L →
      Bucket f ((a, c) :: flt) O
  | splitAS {f flt L} (a c O O' U h) : Bucket f flt L → O * O' = L →
      U ^ 2 + U + lin a c = h * O' → Bucket f ((a, c) :: flt) O

/-- Bucket invariant (divides, contains all matching): if the range polynomial is nonzero
and duplicate-free, O divides f and holds every root of f that fails each sibling's predicate.
So O(x) ≠ 0 with a matching filter proves x is not in the range. -/
theorem bucket_invariant [CharP F 2] {f O : F[X]} {flt : List (F × F)} (B : Bucket f flt O)
    (hf : f ≠ 0) (hn : f.roots.Nodup) :
    O ∣ f ∧ ∀ t, f.IsRoot t → (∀ ac ∈ flt, ¬ AS (ac.1 * t + ac.2)) → O.IsRoot t := by
  induction B with
  | base f => exact ⟨dvd_rfl, fun t ht _ => ht⟩
  | union _ _ i1 i2 =>
    have n := mul_ne_zero_iff.1 hf
    obtain ⟨d1, c1⟩ := i1 n.1 (Multiset.nodup_of_le (roots.le_of_dvd hf (Dvd.intro _ rfl)) hn)
    obtain ⟨d2, c2⟩ := i2 n.2 (Multiset.nodup_of_le (roots.le_of_dvd hf (Dvd.intro_left _ rfl)) hn)
    refine ⟨mul_dvd_mul d1 d2, fun t ht hp => ?_⟩
    rw [root_mul] at ht ⊢
    exact ht.imp (fun h => c1 t h hp) (fun h => c2 t h hp)
  | splitNf a c O P Q _ H i =>
    obtain ⟨d, k⟩ := i hf hn
    refine ⟨(Dvd.intro _ H).trans d, fun t ht hp => ?_⟩
    have := k t ht fun ac h => hp ac (List.mem_cons_of_mem _ h)
    rw [← H, root_mul] at this
    exact this.resolve_right fun h => hp (a, c) List.mem_cons_self
      (nf_root_AS hf ((Dvd.intro_left _ H).trans d) hn rfl h)
  | splitAS a c O O' U h _ H H' i =>
    obtain ⟨d, k⟩ := i hf hn
    refine ⟨(Dvd.intro _ H).trans d, fun t ht hp => ?_⟩
    have := k t ht fun ac h => hp ac (List.mem_cons_of_mem _ h)
    rw [← H, root_mul] at this
    exact this.resolve_right fun h => hp (a, c) List.mem_cons_self (AS_sound H' h)

/-- One row [P|Q] per full side: deg O < 2m forces deg P, deg Q < m. -/
theorem nf_half_rows {a : F} (ha : a ≠ 0) (c : F) (P Q : F[X]) {m : ℕ}
    (h : (nf (lin a c) P Q).natDegree < 2 * m) : P.natDegree < m ∧ Q.natDegree < m := by
  obtain ⟨h1, h2⟩ := nf_degree_half ha c P Q
  omega

/-- Checked at one point zeta: with deg O < 2m and deg P, Q < m, a false norm identity holds at fewer
than 2m points zeta. -/
theorem nf_pin_count {a c : F} {O P Q : F[X]} {m : ℕ} (hO : O.natDegree < 2 * m)
    (hP : P.natDegree < m) (hQ : Q.natDegree < m) (hne : O ≠ nf (lin a c) P Q) (Z : Finset F)
    (hZ : ∀ z ∈ Z, O.eval z = nf (a * z + c) (P.eval z) (Q.eval z)) : Z.card < 2 * m := by
  have d1 : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow _ _
  have d2 : (P * Q).natDegree ≤ P.natDegree + Q.natDegree := natDegree_mul_le
  have d3 : (lin a c * Q ^ 2).natDegree ≤ (lin a c).natDegree + (Q ^ 2).natDegree :=
    natDegree_mul_le
  have d4 : (Q ^ 2).natDegree = 2 * Q.natDegree := natDegree_pow _ _
  have d5 : (lin a c).natDegree ≤ 1 := natDegree_linear_le
  have d6 := natDegree_add_le (P ^ 2) (P * Q)
  have d7 : (nf (lin a c) P Q).natDegree ≤ _ := natDegree_add_le (P ^ 2 + P * Q) (lin a c * Q ^ 2)
  have d8 := natDegree_sub_le O (nf (lin a c) P Q)
  have := card_le_degree_of_subset_roots (p := O - nf (lin a c) P Q) (Z := Z) fun z hz => by
    rw [mem_roots (sub_ne_zero.2 hne)]
    simp [IsRoot, hZ z hz, nf]
  omega


/-- Duplicates: Union(S,S) gives L = f^2; O0 = L, O1 = 1 passes every one-hint check
for every a, c0, c1, so side 1 is empty whatever the bits of the elements of S (and symmetrically). -/
theorem duplicate_break (a c0 c1 : F) (f : F[X]) :
    ∃ O0 O1 P0 Q0 P1 Q1 : F[X], O0 * O1 = f * f ∧ O0 = nf (lin a c0) P0 Q0 ∧
      O1 = nf (lin a c1) P1 Q1 ∧ ∀ x, ¬ O1.IsRoot x :=
  ⟨f * f, 1, f, 0, 1, 0, by simp, by simp [nf, sq], by simp [nf], by simp⟩

/-- The degree bound needs a ≠ 0: for a = c = 0 in characteristic 2, O = 0 = nf(P,P), any P. -/
theorem nf_degree_needs_a [CharP F 2] (P : F[X]) : nf (lin (0 : F) 0) P P = 0 := by
  have h2p : (2 : F[X]) = 0 := two_poly
  simp only [nf, lin, C_0]
  linear_combination P ^ 2 * h2p

section Finite2
variable [Finite F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "Tr" => Algebra.trace (ZMod 2) F

/-- Corollary 1 (absence): a bucket of a duplicate-free range, nonzero at a matching x, shows x ∉ S. -/
theorem consumer_absent {S : Multiset F} (hS : S.Nodup) {flt : List (F × F)} {O : F[X]}
    (B : Bucket (S.map (fun e => X - C e)).prod flt O) {x : F}
    (hx : ∀ ac ∈ flt, Tr (ac.1 * x + ac.2) = 1) (hO : O.eval x ≠ 0) : x ∉ S := by
  intro hxS
  have hr := roots_multiset_prod_X_sub_C S
  have hf : (S.map (fun e => X - C e)).prod ≠ 0 := by
    intro h0
    rw [h0, roots_zero] at hr
    rw [← hr] at hxS
    simp at hxS
  obtain ⟨-, k⟩ := bucket_invariant B hf (by rw [hr]; exact hS)
  have h1 : (S.map (fun e => X - C e)).prod.IsRoot x := by
    rw [← mem_roots hf, hr]; exact hxS
  have h2 : ∀ ac ∈ flt, ¬ AS (ac.1 * x + ac.2) := fun ac hac => by
    rw [AS_iff_trace, zmod2]; exact hx ac hac
  exact hO (k x h1 h2)

/-- The honest side-1 product over the e ∈ S with Tr (a e) = 1 is a bucket for the range of S.
Its filter is [(a, 0)], which consumer_absent reads as Tr (a x) = 1. -/
theorem bucket_honest (S : Multiset F) (a : F) :
    Bucket (S.map (fun e => X - C e)).prod [(a, 0)]
      ((S.filter (fun e => Tr (a * e) = 1)).map (fun e => X - C e)).prod := by
  obtain ⟨U, h, H⟩ := AS_complete_prod a 0 (S.filter (fun e => ¬ Tr (a * e) = 1))
    (fun t ht => by
      rw [add_zero, AS_iff_trace]
      by_contra hc
      exact (Multiset.mem_filter.1 ht).2 ((zmod2 _).1 hc))
  exact Bucket.splitAS a 0 _ _ U h (Bucket.base _)
    (by rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]) H

end Finite2

/-- The field GaloisField 2 256 has an element of trace 1. -/
theorem exists_eps : ∃ eps : GaloisField 2 256,
    Algebra.trace (ZMod 2) (GaloisField 2 256) eps = 1 :=
  exists_trace_one

end Part

#print axioms Part.AS_iff_trace
#print axioms Part.bit_is_trace
#print axioms Part.nf_degree
#print axioms Part.nf_degree_half
#print axioms Part.nf_eq_zero_iff
#print axioms Part.AS_sound
#print axioms Part.AS_ne_zero
#print axioms Part.AS_complete
#print axioms Part.AS_iff
#print axioms Part.AS_iff_tr
#print axioms Part.nf_sound
#print axioms Part.nf_complete
#print axioms Part.nf_iff
#print axioms Part.nf_iff_tr
#print axioms Part.part_sound_AS
#print axioms Part.part_sound_nf
#print axioms Part.duplicate_break
#print axioms Part.nf_degree_needs_a
#print axioms Part.part_complete
#print axioms Part.bucket_invariant
#print axioms Part.nf_half_rows
#print axioms Part.nf_pin_count
#print axioms Part.zero_break
#print axioms Part.part_sides_AS
#print axioms Part.duplicate_break_inst
#print axioms Part.exists_trace_one
#print axioms Part.consumer_absent
#print axioms Part.exists_eps
#print axioms Part.bucket_honest
