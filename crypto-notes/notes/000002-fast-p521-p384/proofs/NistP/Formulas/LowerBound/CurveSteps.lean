import NistP.Formulas.LowerBound.CurveForms
import NistP.Formulas.LowerBound.Sums

/-!
# One curve: the steps of a program with five reductions

Values are polynomials in `T`, which stands for `Z`, over the functions on the curve; the degree in `T` is the weight. The results are
in `NistP.Formulas.LowerBound.FixedCurve`.
-/
namespace NistP.LowerBound

open Polynomial

variable {K : Type*} [Field K] {a b : K}

local notation "ι" => algebraMap K (Fn a b)
local notation "x" => fnX a b
local notation "n" => fnN a b
local notation "l" => fnL a b
local notation "f" => fnF a b
local notation "φ" => ofX a b (dX a b)
local notation "ν" => ofX a b (dN a b)
local notation "lam" => ofX a b (dL a b)
local notation "T" => (Polynomial.X : Polynomial (Fn a b))

theorem mem_sq_step {R : Type*} [CommRing R] [Algebra K R] {V : Submodule K R} {w g : R}
    (h : g ∈ (V ⊔ Submodule.span K {w}) * (V ⊔ Submodule.span K {w})) :
    ∃ q ∈ V * V, ∃ v ∈ V, ∃ c : K, g = q + v * w + c • w ^ 2 := by
  refine Submodule.mul_induction_on h (fun g hg g' hg' => ?_) fun g g' hg hg' => ?_
  · obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hg
    obtain ⟨c', v', hv', rfl⟩ := mem_step.1 hg'
    exact ⟨v * v', Submodule.mul_mem_mul hv hv', c • v' + c' • v, V.add_mem (V.smul_mem _ hv') (V.smul_mem _ hv),
      c * c', by simp only [Algebra.smul_def, map_mul]; ring⟩
  · obtain ⟨q, hq, v, hv, c, rfl⟩ := hg
    obtain ⟨q', hq', v', hv', c', rfl⟩ := hg'
    exact ⟨q + q', add_mem hq hq', v + v', add_mem hv hv', c + c', by rw [add_smul]; ring⟩

/-- A combination of `1, Z, X, N, L` and `m T⁴`. -/
def IsLow (m : Fn a b) (g : (Fn a b)[X]) : Prop := g.natDegree ≤ 4 ∧ ∃ c0 c1 c2 c3 c4 c5 : K, g.coeff 0 = ι c0 ∧
  g.coeff 1 = ι c1 ∧ g.coeff 2 = ι c2 * x ∧ g.coeff 3 = ι c3 * n ∧ g.coeff 4 = ι c4 * l + ι c5 * m

/-- The upper parts of a sum of products of such combinations. -/
structure Quad (m : Fn a b) (q : (Fn a b)[X]) : Prop where
  deg : q.natDegree ≤ 8
  four : ∃ s1 s2 s3 s4 : K, q.coeff 4 = ι s1 * l + ι s2 * m + ι s3 * n + ι s4 * x ^ 2
  five : ∃ s1 s2 s3 : K, q.coeff 5 = ι s1 * l + ι s2 * m + ι s3 * x * n
  six : ∃ s1 s2 s3 : K, q.coeff 6 = ι s1 * x * l + ι s2 * x * m + ι s3 * f
  seven : ∃ s1 s2 : K, q.coeff 7 = ι s1 * n * l + ι s2 * n * m
  eight : ∃ s1 s2 s3 : K, q.coeff 8 = ι s1 * l ^ 2 + ι s2 * l * m + ι s3 * m ^ 2

theorem quad_of_mem {m : Fn a b} {V : Submodule K (Fn a b)[X]} (hV : ∀ g ∈ V, IsLow m g) {q : (Fn a b)[X]}
    (hq : q ∈ V * V) : Quad m q := by
  refine Submodule.mul_induction_on hq (fun g hg g' hg' => ?_) fun g g' hg hg' => ?_
  · obtain ⟨d, c0, c1, c2, c3, c4, c5, e0, e1, e2, e3, e4⟩ := hV g hg
    obtain ⟨d', k0, k1, k2, k3, k4, k5, f0, f1, f2, f3, f4⟩ := hV g' hg'
    have z : ∀ i, 4 < i → g.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
    have z' : ∀ i, 4 < i → g'.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨natDegree_mul_le.trans (by omega), ⟨c0 * k4 + c4 * k0, c0 * k5 + c5 * k0, c1 * k3 + c3 * k1, c2 * k2, ?_⟩,
      ⟨c1 * k4 + c4 * k1, c1 * k5 + c5 * k1, c2 * k3 + c3 * k2, ?_⟩,
      ⟨c2 * k4 + c4 * k2, c2 * k5 + c5 * k2, c3 * k3, ?_⟩, ⟨c3 * k4 + c4 * k3, c3 * k5 + c5 * k3, ?_⟩,
      ⟨c4 * k4, c4 * k5 + c5 * k4, c5 * k5, ?_⟩⟩ <;>
    simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd,
      Function.Embedding.refl_apply, Nat.succ_eq_add_one, Nat.reduceAdd, zero_add, e0, e1, e2, e3, e4, f0, f1, f2, f3, f4,
      z 5 (by omega), z 6 (by omega), z 7 (by omega), z 8 (by omega), z' 5 (by omega), z' 6 (by omega),
      z' 7 (by omega), z' 8 (by omega), map_add, map_mul, ← fnN_sq'] <;> ring
  · obtain ⟨d, ⟨a1, a2, a3, a4, e4⟩, ⟨b1, b2, b3, e5⟩, ⟨c1, c2, c3, e6⟩, ⟨d1, d2, e7⟩, ⟨g1, g2, g3, e8⟩⟩ := hg
    obtain ⟨d', ⟨a1', a2', a3', a4', f4⟩, ⟨b1', b2', b3', f5⟩, ⟨c1', c2', c3', f6⟩, ⟨d1', d2', f7⟩,
      ⟨g1', g2', g3', f8⟩⟩ := hg'
    refine ⟨(natDegree_add_le _ _).trans (max_le d d'), ⟨a1 + a1', a2 + a2', a3 + a3', a4 + a4', ?_⟩,
      ⟨b1 + b1', b2 + b2', b3 + b3', ?_⟩, ⟨c1 + c1', c2 + c2', c3 + c3', ?_⟩, ⟨d1 + d1', d2 + d2', ?_⟩,
      ⟨g1 + g1', g2 + g2', g3 + g3', ?_⟩⟩ <;>
    simp only [coeff_add, e4, e5, e6, e7, e8, f4, f5, f6, f7, f8, map_add] <;> ring

theorem scalar_eq_zero {c : K} {g : Fn a b} (hg : g ≠ 0) (h : ι c * g = 0) : c = 0 :=
  (algebraMap K (Fn a b)).injective (by simpa using (mul_eq_zero.1 h).resolve_right hg)

section Square
variable {q v w : (Fn a b)[X]} {c : K} (dq : q.natDegree ≤ 8) (dv : v.natDegree ≤ 4)
include dq dv

theorem natDegree_sq_le : (q + v * w + c • w ^ 2).natDegree ≤ max 8 (2 * w.natDegree) := by
  have h₁ := natDegree_mul_le (p := v) (q := w)
  have h₂ := (natDegree_smul_le c (w ^ 2)).trans natDegree_pow_le
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))

theorem natDegree_lin_le : (q + v * w).natDegree ≤ max 8 (4 + w.natDegree) := by
  have h₁ := natDegree_mul_le (p := v) (q := w)
  exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))

theorem coeff_sq {ω : ℕ} (hω : 5 ≤ ω) (dw : w.natDegree ≤ ω) :
    (q + v * w + c • w ^ 2).coeff (2 * ω) = ι c * w.coeff ω ^ 2 := by
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt ((natDegree_lin_le dq dv).trans_lt (by omega)), zero_add, coeff_smul,
    coeff_pow_of_natDegree_le dw, Algebra.smul_def]

end Square

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
include h2 h3 ha hb

/-! ## A constant scale -/

theorem phi_notMem {g : K} (h : ι g * φ ∈ Submodule.span K {x ^ 2, 1, n} * Submodule.span K {x ^ 2, 1, n}) : g = 0 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, e⟩ : ∃ s0 s1 s2 s3 s4 s5 : K,
      ι g * φ = ι s0 * x ^ 4 + ι s1 * x ^ 2 + ι s2 + ι s3 * f + ι s4 * x ^ 2 * n + ι s5 * n := by
    refine Submodule.mul_induction_on h (fun u hu u' hu' => ?_) fun u u' hu hu' => ?_
    · obtain ⟨p, q, r, rfl⟩ := Submodule.mem_span_triple.1 hu
      obtain ⟨p', q', r', rfl⟩ := Submodule.mem_span_triple.1 hu'
      exact ⟨p * p', p * q' + q * p', q * q', r * r', p * r' + r * p', q * r' + r * q', by
        simp only [Algebra.smul_def, map_add, map_mul, ← fnN_sq']; ring⟩
    · obtain ⟨s0, s1, s2, s3, s4, s5, rfl⟩ := hu
      obtain ⟨t0, t1, t2, t3, t4, t5, rfl⟩ := hu'
      exact ⟨s0 + t0, s1 + t1, s2 + t2, s3 + t3, s4 + t4, s5 + t5, by simp only [map_add]; ring⟩
  exact phi_ne_low h2 h3 ha hb e

theorem second_step {V : Submodule K (Fn a b)[X]} (hV : ∀ g ∈ V, IsLow n g) {w : (Fn a b)[X]} (hw : w ∈ V * V)
    {γ α β : K} (hm : γ • (C φ * T ^ 8) + α • (C ν * T ^ 12) + β • (C lam * T ^ 16)
      ∈ (V ⊔ Submodule.span K {w}) * (V ⊔ Submodule.span K {w})) :
    α = 0 ∧ β = 0 ∧ (γ ≠ 0 → 5 ≤ w.natDegree ∧ w.natDegree ≤ 6 ∧ ∃ κ : K, w.coeff 6 = ι κ * f) := by
  obtain ⟨q, hq, v, hv, c, e⟩ := mem_sq_step hm
  obtain ⟨dq, -, -, -, -, A', B', D', q8⟩ := quad_of_mem hV hq
  obtain ⟨dw, ⟨p1, p2, p3, p4, w4⟩, -, ⟨A6, B6, D6, w6⟩, ⟨A7, B7, w7⟩, A8, B8, D8, w8⟩ := quad_of_mem hV hw
  obtain ⟨dv, c0, c1, c2, c3, c4, c5, v0, v1, v2, v3, v4⟩ := hV v hv
  generalize hF : γ • (C φ * T ^ 8) + α • (C ν * T ^ 12) + β • (C lam * T ^ 16) = F at e
  have co : ∀ i, F.coeff i = (if i = 8 then ι γ * φ else 0) + (if i = 12 then ι α * ν else 0)
      + if i = 16 then ι β * lam else 0 := fun i => by
    simp only [← hF, coeff_add, coeff_smul, coeff_C_mul_X_pow, Algebra.smul_def (A := Fn a b), mul_ite, mul_zero]
  have F8 : F.coeff 8 = ι γ * φ := by simp [co]
  have F12 : F.coeff 12 = ι α * ν := by simp [co]
  have F16 : F.coeff 16 = ι β * lam := by simp [co]
  have hν := dN_ne_zero (a := a) (b := b) h2
  have hlam := dL_ne_zero (a := a) (b := b) h3
  -- products of combinations of `x², 1, n`
  generalize hU : Submodule.span K {x ^ 2, 1, n} = U
  have ux : x ^ 2 ∈ U := hU ▸ Submodule.subset_span (by simp)
  have u1 : (1 : Fn a b) ∈ U := hU ▸ Submodule.subset_span (by simp)
  have un : n ∈ U := hU ▸ Submodule.subset_span (by simp)
  have sm : ∀ (P : Submodule K (Fn a b)) (k : K) {y}, y ∈ P → ι k * y ∈ P := fun P k y hy => by
    rw [← Algebra.smul_def]; exact P.smul_mem k hy
  have ul : l ∈ U := by
    rw [fnL]; exact add_mem (by simpa [map_ofNat] using sm U 3 ux) (by simpa using sm U a u1)
  have eight : ∀ A B D : K, ι A * l ^ 2 + ι B * l * n + ι D * n ^ 2 ∈ U * U := fun A B D => by
    rw [pow_two, pow_two, mul_assoc]
    exact add_mem (add_mem (sm _ _ (Submodule.mul_mem_mul ul ul)) (sm _ _ (Submodule.mul_mem_mul ul un)))
      (sm _ _ (Submodule.mul_mem_mul un un))
  have no : ι γ * φ ∈ U * U → γ = 0 := fun h => phi_notMem h2 h3 ha hb (hU ▸ h)
  rcases le_or_gt w.natDegree 4 with d4 | d5
  · have d := e ▸ natDegree_sq_le (w := w) (c := c) dq dv
    refine ⟨scalar_eq_zero hν (F12 ▸ coeff_eq_zero_of_natDegree_lt (by omega)),
      scalar_eq_zero hlam (F16 ▸ coeff_eq_zero_of_natDegree_lt (by omega)), fun hγ => absurd (no ?_) hγ⟩
    have uw : w.coeff 4 ∈ U := w4 ▸ add_mem (add_mem (add_mem (sm _ _ ul) (sm _ _ un)) (sm _ _ un)) (sm _ _ ux)
    have uv : v.coeff 4 ∈ U := v4 ▸ add_mem (sm _ _ ul) (sm _ _ un)
    rw [← F8, e, coeff_add, coeff_add, coeff_smul, q8, coeff_mul_add_eq_of_natDegree_le (df := 4) (dg := 4) dv d4,
      coeff_pow_of_natDegree_le (m := 2) d4, pow_two (w.coeff 4)]
    exact add_mem (add_mem (eight _ _ _) (Submodule.mul_mem_mul uv uw))
      (Submodule.smul_mem _ _ (Submodule.mul_mem_mul uw uw))
  have hw0 : w ≠ 0 := by rintro rfl; simp at d5
  have lc : w.coeff w.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hw0
  obtain rfl : c = 0 := by
    have top := e ▸ coeff_sq (c := c) dq dv d5 le_rfl
    refine scalar_eq_zero (pow_ne_zero 2 lc) (top ▸ ?_)
    generalize w.natDegree = ω at *
    interval_cases ω
    · simp [co]
    · rw [F12] at top ⊢
      rw [w6] at top
      rw [nu_ne_sq h2 h3 ha hb top, map_zero, zero_mul]
    · simp [co]
    · rw [F16] at top ⊢
      rw [w8, fnN_sq'] at top
      rw [lam_ne_sq h2 h3 ha hb top, map_zero, zero_mul]
  rw [zero_smul, add_zero] at e
  have d := e ▸ natDegree_lin_le (w := w) dq dv
  have hβ : β = 0 := scalar_eq_zero hlam (F16 ▸ coeff_eq_zero_of_natDegree_lt (by omega))
  have hα : α = 0 := by
    rw [e, coeff_add, coeff_eq_zero_of_natDegree_lt (p := q) (by omega), zero_add,
      coeff_mul_add_eq_of_natDegree_le (df := 4) (dg := 8) dv dw, v4, w8, fnN_sq'] at F12
    exact nu_ne_cubic h2 h3 ha hb F12.symm
  refine ⟨hα, hβ, fun hγ => ?_⟩
  have dF : F.natDegree ≤ 8 := by
    rw [← hF, hα, hβ, zero_smul, zero_smul, add_zero, add_zero]
    exact (natDegree_smul_le _ _).trans (natDegree_C_mul_X_pow_le _ _)
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hγ (no (by rw [← F8, e, zero_mul, add_zero, q8]; exact eight _ _ _))
  have dvw : v.natDegree + w.natDegree ≤ 8 := by
    rw [← natDegree_mul hv0 hw0, ← add_sub_cancel_left q (v * w), ← e]
    exact (natDegree_sub_le _ _).trans (max_le dF dq)
  have top : ι γ * φ = q.coeff 8 + v.coeff (8 - w.natDegree) * w.coeff w.natDegree := by
    rw [← F8, e, coeff_add, ← coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl, Nat.sub_add_cancel dw]
  have z6 : w.natDegree < 6 → w.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt
  generalize w.natDegree = ω at *
  interval_cases ω
  · exact ⟨le_rfl, by omega, 0, by rw [z6 (by omega), map_zero, zero_mul]⟩
  · rw [q8, v2, w6, fnN_sq'] at top
    obtain ⟨hA, hB, hD⟩ := phi_six h2 h3 ha hb top
    have hc : c2 ≠ 0 := by rintro rfl; exact mul_ne_zero h2 hγ (by simpa using hD)
    exact ⟨by omega, le_rfl, D6, by
      rw [w6, (mul_eq_zero.1 hA).resolve_left hc, (mul_eq_zero.1 hB).resolve_left hc]; simp⟩
  · refine absurd (no ?_) hγ
    convert eight A' (B' + c1 * A7) (D' + c1 * B7) using 1
    rw [top, q8, v1, w7]; simp only [map_add, map_mul]; ring
  · refine absurd (no ?_) hγ
    convert eight (A' + c0 * A8) (B' + c0 * B8) (D' + c0 * D8) using 1
    rw [top, q8, v0, w8]; simp only [map_add, map_mul]; ring

omit h2 h3 ha hb in
theorem natDegree_step_le {R : Type*} [CommRing R] [Algebra K R] {V : Submodule K R[X]} {w : R[X]} {d : ℕ}
    (hV : ∀ g ∈ V, g.natDegree ≤ d) (hw : w.natDegree ≤ d) : ∀ g ∈ V ⊔ Submodule.span K {w}, g.natDegree ≤ d :=
  fun g hg => by
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hg
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans hw) (hV v hv))

theorem third_step_curve {V : Submodule K (Fn a b)[X]} (hV : ∀ g ∈ V, IsLow n g) {w : (Fn a b)[X]}
    (d5 : 5 ≤ w.natDegree) (d6 : w.natDegree ≤ 6) {κ : K} (w6 : w.coeff 6 = ι κ * f) {α β : K}
    (hm : α • (C ν * T ^ 12) + β • (C lam * T ^ 16) ∈ (V ⊔ Submodule.span K {w} ⊔ Submodule.span K {C φ * T ^ 8})
      * (V ⊔ Submodule.span K {w} ⊔ Submodule.span K {C φ * T ^ 8})) : α = 0 ∧ β = 0 := by
  obtain ⟨q', hq', y, hy, ρ, e⟩ := mem_sq_step hm
  obtain ⟨q, hq, v, hv, c, rfl⟩ := mem_sq_step hq'
  have dq := (quad_of_mem hV hq).deg
  have dv := (hV v hv).1
  have dy := natDegree_step_le (fun g hg => (hV g hg).1.trans (by omega)) d6 y hy
  obtain ⟨c', v', hv', rfl⟩ := mem_step.1 hy
  obtain ⟨dv', -, -, -, -, c4, c5, -, -, -, -, v4⟩ := hV v' hv'
  have d := natDegree_sq_le (w := w) (c := c) dq dv
  have q12 := coeff_sq (c := c) dq dv (ω := 6) (by omega) d6
  generalize q + v * w + c • w ^ 2 = q' at *
  have co : ∀ i, (if i + 8 = 12 then ι α * ν else 0) + (if i + 8 = 16 then ι β * lam else 0)
      = q'.coeff (i + 8) + (c' • w + v').coeff i * φ + if i + 8 = 16 then ι ρ * φ ^ 2 else 0 := fun i => by
    have := congrArg (fun p => p.coeff (i + 8)) e
    simp only [coeff_add (q' + _), coeff_add q', coeff_add (α • _), coeff_smul, mul_pow, ← map_pow, ← pow_mul,
      coeff_C_mul_X_pow, ← mul_assoc, coeff_mul_X_pow, coeff_mul_C, Algebra.smul_def (A := Fn a b), mul_ite,
      mul_zero] at this
    simpa only [map_pow] using this
  have e16 := co 8
  rw [coeff_eq_zero_of_natDegree_lt (p := q') (by omega), coeff_eq_zero_of_natDegree_lt (by omega)] at e16
  obtain ⟨hβ, -⟩ := lam_ne_phi_sq h2 h3 ha hb (be := β) (rho := ρ) (by simpa using e16)
  have hw0 : w ≠ 0 := by rintro rfl; simp at d5
  obtain rfl : c' = 0 := by
    have := co w.natDegree
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), coeff_eq_zero_of_natDegree_lt (p := q') (by omega),
      coeff_add, coeff_eq_zero_of_natDegree_lt (p := v') (by omega), coeff_smul, Algebra.smul_def] at this
    refine scalar_eq_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hw0) dX_ne_zero) ?_
    rw [leadingCoeff]
    linear_combination -this
  have e12 := co 4
  rw [zero_smul, zero_add, q12, w6, v4] at e12
  exact ⟨nu_ne_last h2 h3 ha hb (ka := c * κ ^ 2) (c4 := c4) (c5 := c5) (by
    simp only [map_mul, map_pow]; simp only [if_true, Nat.reduceAdd, Nat.reduceEqDiff, if_false] at e12
    linear_combination e12), hβ⟩

/-! ## A scale of positive weight -/

/-- A combination of the four targets, for `s = u T⁴` with the scale `u`. -/
noncomputable def combS (s : (Fn a b)[X]) (c0 c1 c2 c3 : K) : (Fn a b)[X] :=
  c0 • (C n * s) + c1 • (C φ * s ^ 2) + c2 • (C ν * s ^ 3) + c3 • (C lam * s ^ 4)

omit h2 h3 ha hb in
theorem coeff_combS (s : (Fn a b)[X]) (hδ : 1 ≤ s.natDegree) (c0 c1 c2 c3 : K) :
    (combS s c0 c1 c2 c3).coeff (4 * s.natDegree) = ι c3 * (lam * s.leadingCoeff ^ 4) ∧
    ((combS s c0 c1 c2 0).natDegree ≤ 3 * s.natDegree ∧
      (combS s c0 c1 c2 0).coeff (3 * s.natDegree) = ι c2 * (ν * s.leadingCoeff ^ 3)) ∧
    ((combS s c0 c1 0 0).natDegree ≤ 2 * s.natDegree ∧
      (combS s c0 c1 0 0).coeff (2 * s.natDegree) = ι c1 * (φ * s.leadingCoeff ^ 2)) ∧
    (combS s c0 0 0 0).natDegree ≤ s.natDegree ∧
      (combS s c0 0 0 0).coeff s.natDegree = ι c0 * (n * s.leadingCoeff) := by
  have d : ∀ (c : K) (g : Fn a b) (j : ℕ), (c • (C g * s ^ j)).natDegree ≤ j * s.natDegree := fun c g j =>
    (natDegree_smul_le _ _).trans ((natDegree_C_mul_le _ _).trans natDegree_pow_le)
  have e : ∀ (c : K) (g : Fn a b) (j : ℕ), (c • (C g * s ^ j)).coeff (j * s.natDegree)
      = ι c * (g * s.leadingCoeff ^ j) := fun c g j => by
    rw [coeff_smul, coeff_C_mul, coeff_pow_of_natDegree_le le_rfl, Algebra.smul_def, leadingCoeff]
  have d1 := d c0 n 1
  have e1 := e c0 n 1
  rw [pow_one, one_mul] at d1 e1
  rw [pow_one] at e1
  have d2 := (natDegree_add_le _ _).trans (max_le (d1.trans (show _ ≤ 2 * s.natDegree by omega)) (d c1 φ 2))
  have d3 := (natDegree_add_le _ _).trans (max_le (d2.trans (show _ ≤ 3 * s.natDegree by omega)) (d c2 ν 3))
  simp only [combS, zero_smul, add_zero]
  refine ⟨?_, ⟨d3, ?_⟩, ⟨d2, ?_⟩, d1, e1⟩ <;>
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega), zero_add, e]

theorem first_scaled {V : Submodule K (Fn a b)[X]} (hV : ∀ g ∈ V, IsLow 0 g) {w : (Fn a b)[X]} (hw : w ∈ V * V)
    {s : (Fn a b)[X]} (hδ : 5 ≤ s.natDegree) (hp : pole s.leadingCoeff + 4 ≤ s.natDegree) {c0 c1 c2 c3 : K}
    (hm : combS s c0 c1 c2 c3 ∈ (V ⊔ Submodule.span K {w}) * (V ⊔ Submodule.span K {w})) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ (c0 ≠ 0 → w.natDegree < s.natDegree) := by
  obtain ⟨q, hq, v, hv, c, e⟩ := mem_sq_step hm
  obtain ⟨dq, -, ⟨A5', _, D5', q5⟩, ⟨A6', _, D6', q6⟩, ⟨A7', _, q7⟩, A8', _, _, q8⟩ := quad_of_mem hV hq
  obtain ⟨dw, -, ⟨A5, _, D5, w5⟩, ⟨A6, _, D6, w6⟩, ⟨A7, _, w7⟩, A8, _, _, w8⟩ := quad_of_mem hV hw
  obtain ⟨dv, k0, k1, k2, k3, k4, _, v0, v1, v2, v3, v4⟩ := hV v hv
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    at q5 q6 q7 q8 w5 w6 w7 w8 v4
  obtain ⟨e4, ⟨d3, e3⟩, ⟨d2, e2⟩, d1, e1⟩ := coeff_combS s (by omega) c0 c1 c2 c3
  have ht : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)
  generalize s.leadingCoeff = t at *
  generalize s.natDegree = δ at *
  have dR := natDegree_sq_le (w := w) (c := c) dq dv
  have dR' := natDegree_lin_le (w := w) dq dv
  -- the square of `w` is absent if the combination has lower degree
  have noSq : 5 ≤ w.natDegree → (q + v * w + c • w ^ 2).natDegree < 2 * w.natDegree → c = 0 := fun h5 h =>
    scalar_eq_zero (pow_ne_zero 2 (leadingCoeff_ne_zero.2 (by rintro rfl; simp at h5)))
      ((coeff_sq dq dv h5 le_rfl).symm.trans (coeff_eq_zero_of_natDegree_lt h))
  obtain rfl : c3 = 0 := scalar_eq_zero (mul_ne_zero (dL_ne_zero h3) (pow_ne_zero 4 ht))
    (by rw [← e4, e]; exact coeff_eq_zero_of_natDegree_lt (by omega))
  obtain rfl : c2 = 0 := by
    refine scalar_eq_zero (mul_ne_zero (dN_ne_zero h2) (pow_ne_zero 3 ht)) ?_
    rw [← e3, e]
    refine coeff_eq_zero_of_natDegree_lt ?_
    by_contra h
    rw [e] at d3
    rw [noSq (by omega) (by omega), zero_smul, add_zero] at h
    omega
  obtain rfl : c1 = 0 := by
    by_contra hc
    rw [e] at d2 e2
    have ne := e2 ▸ mul_ne_zero ((map_ne_zero_iff _ (algebraMap K (Fn a b)).injective).2 hc)
      (mul_ne_zero dX_ne_zero (pow_ne_zero 2 ht))
    have ge := le_natDegree_of_ne_zero ne
    rcases (show δ ≤ w.natDegree by omega).eq_or_lt with h | h
    · rw [h, coeff_sq dq dv (by omega) le_rfl] at e2
      exact hc (phi_ne_sq h2 hb ht (c := c) (w := w.coeff w.natDegree) (by linear_combination -e2))
    obtain rfl := noSq (by omega) (by omega)
    rw [zero_smul, add_zero] at d2 e2 ne ge
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact ne (by rw [zero_mul, add_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega))
    have hw0 : w ≠ 0 := by rintro rfl; simp at h
    have dvw : v.natDegree + w.natDegree ≤ 2 * δ := by
      rw [← natDegree_mul hv0 hw0, ← add_sub_cancel_left q (v * w)]
      exact (natDegree_sub_le _ _).trans (max_le d2 (by omega))
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega), zero_add,
      ← Nat.sub_add_cancel (show w.natDegree ≤ 2 * δ by omega),
      coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl] at e2
    obtain ⟨p, r, rfl, hr⟩ := of_pole_le_two (t := t) (by omega)
    have five : δ = 5 → ∀ s1 s2 : K, ι c1 * (φ * (ι p + ι r * x) ^ 2) ≠ ι s1 * x * l ^ 2 + ι s2 * f * l :=
      fun h5 s1 s2 h => by
        obtain rfl := hr (by omega)
        have := phi_ne_ten h2 (ka := c1 * p ^ 2) (s1 := s1) (s2 := s2) (by
          rw [← h]; simp only [map_mul, map_pow, map_zero]; ring)
        exact ht (by simp [(pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 this).resolve_left hc)])
    generalize w.natDegree = ω at *
    rcases (by omega : (δ = 5 ∧ ω = 6) ∨ (δ = 5 ∧ ω = 7) ∨ (δ = 5 ∧ ω = 8) ∨ (δ = 6 ∧ ω = 8)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact five rfl (k4 * A6) (k4 * D6) (by rw [← e2, v4, w6]; simp only [map_mul]; ring)
    · exact five rfl 0 (k3 * A7) (by rw [← e2, v3, w7, ← fnN_sq']; simp only [map_mul, map_zero]; ring)
    · exact five rfl (k2 * A8) 0 (by rw [← e2, v2, w8]; simp only [map_mul, map_zero]; ring)
    · obtain ⟨hp', hr'⟩ := phi_ne_twelve h2 h3 ha hb (ka := c1) (p := p) (q := r) (si := k4 * A8) (by
        rw [v4, w8] at e2; simp only [map_mul]; linear_combination -e2)
      exact ht (by simp [(pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hp').resolve_left hc),
        (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hr').resolve_left hc)])
  refine ⟨rfl, rfl, rfl, fun hc => ?_⟩
  by_contra hω
  rw [e] at d1 e1
  obtain rfl := noSq (by omega) (by omega)
  rw [zero_smul, add_zero] at d1 e1
  have lc : w.coeff w.natDegree ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hω; omega)
  -- the factor `v` is a constant
  have down : ∀ j, v.natDegree ≤ j + 1 → (q.coeff (j + 1 + w.natDegree) + v.coeff (j + 1) * w.coeff w.natDegree = 0 →
      q.coeff (j + 1 + w.natDegree) = 0) → v.natDegree ≤ j := fun j hj h => by
    have z := coeff_eq_zero_of_natDegree_lt (show (q + v * w).natDegree < j + 1 + w.natDegree by omega)
    rw [coeff_add, coeff_mul_add_eq_of_natDegree_le hj le_rfl] at z
    rw [h z, zero_add] at z
    exact natDegree_le_pred hj ((mul_eq_zero.1 z).resolve_right lc)
  have hi : ∀ i, 8 < i → q.coeff i = 0 := fun i h => coeff_eq_zero_of_natDegree_lt (by omega)
  have z8 : ∀ s2 s3 s4 : K, q.coeff 8 + (ι s2 * n * l + ι s3 * x ^ 2 * l + ι s4 * x * f) = 0 → q.coeff 8 = 0 :=
    fun s2 s3 s4 h => by
      rw [q8, (indep_eight h2 h3 ha hb (s1 := A8') (s2 := s2) (s3 := s3) (s4 := s4)
        (by rw [← h, q8]; ring)).1, map_zero, zero_mul]
  have z7 : ∀ s2 s3 s4 : K, q.coeff 7 + (ι s2 * x * l + ι s3 * f + ι s4 * x ^ 2 * n) = 0 → q.coeff 7 = 0 :=
    fun s2 s3 s4 h => by
      rw [q7, (indep_seven h2 h3 ha hb (s1 := A7') (s2 := s2) (s3 := s3) (s4 := s4)
        (by rw [← h, q7]; ring)).1, map_zero, zero_mul, zero_mul]
  have dv0 : v.natDegree ≤ 0 := by
    generalize w.natDegree = ω at *
    refine down 0 (down 1 (down 2 (down 3 dv fun _ => hi _ (by omega)) fun h => ?_) fun h => ?_) fun h => ?_ <;>
    rcases (by omega : ω = 5 ∨ ω = 6 ∨ ω = 7 ∨ ω = 8) with rfl | rfl | rfl | rfl
    · exact z8 (k3 * A5) 0 (k3 * D5) (by rw [← h, v3, w5, ← fnN_sq']; simp only [map_mul, map_zero]; ring)
    iterate 3 exact hi _ (by omega)
    · exact z7 (k2 * A5) 0 (k2 * D5) (by rw [← h, v2, w5]; simp only [map_mul, map_zero]; ring)
    · exact z8 0 (k2 * A6) (k2 * D6) (by rw [← h, v2, w6]; simp only [map_mul, map_zero]; ring)
    iterate 2 exact hi _ (by omega)
    · obtain ⟨hA, hD, -⟩ := indep_six h2 h3 ha hb (s1 := A6') (s2 := D6') (s3 := k1 * A5) (s4 := k1 * D5) (s5 := 0)
        (by rw [← h, v1, w5, q6]; simp only [map_mul, map_zero]; ring)
      rw [q6, hA, hD]; simp
    · exact z7 (k1 * A6) (k1 * D6) 0 (by rw [← h, v1, w6]; simp only [map_mul, map_zero]; ring)
    · exact z8 (k1 * A7) 0 0 (by rw [← h, v1, w7]; simp only [map_mul, map_zero]; ring)
    · exact hi _ (by omega)
  rw [eq_C_of_natDegree_le_zero dv0, v0, coeff_add, coeff_C_mul] at e1
  have hn := fnN_ne_zero (a := a) (b := b) h2
  have hc' := (map_ne_zero_iff _ (algebraMap K (Fn a b)).injective).2 hc
  have hl : l ≠ 0 := fun h => by
    have := pole_fnL (a := a) (b := b) h3
    rw [h, ← map_zero (algebraMap K (Fn a b)), pole_algebraMap] at this
    omega
  have big : ∀ (k : K) (g : Fn a b), g ≠ 0 → ι k * g = ι c0 * (n * t) → pole g = 3 + pole t := fun k g hg h => by
    have hk : ι k ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero hc' (mul_ne_zero hn ht))
    have := congrArg pole h
    rwa [pole_mul hk hg, pole_mul hc' (mul_ne_zero hn ht), pole_mul hn ht, pole_algebraMap, pole_algebraMap,
      pole_fnN h2, zero_add, zero_add] at this
  rcases (by omega : δ = 5 ∨ δ = 6 ∨ δ = 7 ∨ δ = 8) with rfl | rfl | rfl | rfl
  · obtain ⟨p, r, rfl, hr⟩ := of_pole_le_two (t := t) (by omega)
    obtain rfl := hr (by omega)
    have := (indep_six h2 h3 ha hb (s1 := 0) (s2 := 0) (s3 := A5' + k0 * A5) (s4 := D5' + k0 * D5) (s5 := -(c0 * p))
      (by rw [q5, w5] at e1; simp only [map_add, map_mul, map_neg, map_zero] at e1 ⊢; linear_combination e1)).2.2.2.2
    exact ht (by simp [(mul_eq_zero.1 (neg_eq_zero.1 this)).resolve_left hc])
  · obtain ⟨p, r, rfl, -⟩ := of_pole_le_two (t := t) (by omega)
    obtain ⟨-, -, -, hr, hp'⟩ := indep_six h2 h3 ha hb (s1 := A6' + k0 * A6) (s2 := D6' + k0 * D6) (s3 := 0)
      (s4 := -(c0 * r)) (s5 := -(c0 * p))
      (by rw [q6, w6] at e1; simp only [map_add, map_mul, map_neg, map_zero] at e1 ⊢; linear_combination e1)
    exact ht (by simp [(mul_eq_zero.1 (neg_eq_zero.1 hr)).resolve_left hc,
      (mul_eq_zero.1 (neg_eq_zero.1 hp')).resolve_left hc])
  · have := big (A7' + k0 * A7) (n * l) (mul_ne_zero hn hl) (by
      rw [← e1, q7, w7]; simp only [map_add, map_mul]; ring)
    rw [pole_mul hn hl, pole_fnN h2, pole_fnL h3] at this
    omega
  · have := big (A8' + k0 * A8) (l ^ 2) (pow_ne_zero 2 hl) (by
      rw [← e1, q8, w8]; simp only [map_add, map_mul]; ring)
    rw [pole_pow, pole_fnL h3] at this
    omega

theorem second_scaled {U : Submodule K (Fn a b)[X]} {s : (Fn a b)[X]} (hδ : 1 ≤ s.natDegree)
    (hU : ∀ g ∈ U, g.natDegree ≤ s.natDegree - 1) {c1 c2 c3 : K}
    (hm : combS s 0 c1 c2 c3 ∈ (U ⊔ Submodule.span K {C n * s}) * (U ⊔ Submodule.span K {C n * s})) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  obtain ⟨q, hq, v, hv, c, e⟩ := mem_sq_step hm
  obtain ⟨e4, ⟨-, e3⟩, ⟨-, e2⟩, -⟩ := coeff_combS s hδ 0 c1 c2 c3
  have ht : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)
  have dq : q.natDegree ≤ 2 * (s.natDegree - 1) := by
    refine Submodule.mul_induction_on hq (fun g hg g' hg' => natDegree_mul_le.trans ?_)
      fun g g' hg hg' => (natDegree_add_le _ _).trans (max_le hg hg')
    have := hU g hg
    have := hU g' hg'
    omega
  have ds := natDegree_C_mul_le n s
  have d₁ : (q + v * (C n * s)).natDegree < 2 * s.natDegree := by
    have := natDegree_mul_le (p := v) (q := C n * s)
    have := hU v hv
    exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
  have d₂ : (q + v * (C n * s) + c • (C n * s) ^ 2).natDegree ≤ 2 * s.natDegree :=
    (natDegree_add_le _ _).trans (max_le d₁.le (((natDegree_smul_le _ _).trans natDegree_pow_le).trans (by omega)))
  obtain rfl : c3 = 0 := scalar_eq_zero (mul_ne_zero (dL_ne_zero h3) (pow_ne_zero 4 ht))
    (by rw [← e4, e]; exact coeff_eq_zero_of_natDegree_lt (by omega))
  obtain rfl : c2 = 0 := scalar_eq_zero (mul_ne_zero (dN_ne_zero h2) (pow_ne_zero 3 ht))
    (by rw [← e3, e]; exact coeff_eq_zero_of_natDegree_lt (by omega))
  rw [e, coeff_add, coeff_eq_zero_of_natDegree_lt d₁, zero_add, coeff_smul, coeff_pow_of_natDegree_le ds, coeff_C_mul,
    Algebra.smul_def, mul_pow, fnN_sq'] at e2
  refine ⟨phi_ne_low h2 h3 ha hb (s0 := 0) (s1 := 0) (s2 := 0) (s3 := c) (s4 := 0) (s5 := 0)
    (mul_right_cancel₀ (pow_ne_zero 2 ht) ?_), rfl, rfl⟩
  rw [leadingCoeff] at e2 ⊢
  simp only [map_zero]
  linear_combination -e2

end NistP.LowerBound
