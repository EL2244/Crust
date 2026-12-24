import NistP.Formulas.LowerBound.ScaledTools

/-!
# One curve, a scale of positive weight: two steps

The result is in `NistP.Formulas.LowerBound.CurveSevenScales`.
-/
set_option maxHeartbeats 200000
namespace NistP.LowerBound.OnCurve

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
local notation "Pl" => Polynomial (Fn a b)

variable (a b) in
/-- The combinations of `1, Z, X, N, L`. -/
def Low0 : Submodule K Pl where
  carrier := {g | IsLow 0 g}
  add_mem' := fun h h' => by simpa using IsLow.add 1 h h'
  zero_mem' := ⟨by simp, 0, 0, 0, 0, 0, 0, by simp⟩
  smul_mem' := fun c _ h => by simpa using IsLow.add c h (g' := 0) ⟨by simp, 0, 0, 0, 0, 0, 0, by simp⟩

theorem Low0.low {g : Pl} (h : g ∈ Low0 a b) : g ∈ Low a b := by
  obtain ⟨d, c0, c1, c2, c3, c4, c5, e0, e1, e2, e3, e4⟩ := h
  exact ⟨d, c0, c1, c2, c3, c4, 0, e0, e1, e2, e3, by simpa using e4⟩

/-- The inputs and the target `Z'`. -/
noncomputable def Gift (s : Pl) : Submodule K Pl := Low0 a b ⊔ Submodule.span K {C n * s}

theorem one_mem_Gift (s : Pl) : (1 : Pl) ∈ Gift s :=
  Submodule.mem_sup_left (show (1 : Pl) ∈ Low0 a b from ⟨by simp, 1, 0, 0, 0, 0, 0, by simp [coeff_one]⟩)

/-- A value whose top form is that of a target other than `Z'`. -/
def HighS (s F : Pl) : Prop :=
  (F.natDegree = 2 * s.natDegree ∧ ∃ c : K, c ≠ 0 ∧ F.leadingCoeff = ι c * (φ * s.leadingCoeff ^ 2)) ∨
  (F.natDegree = 3 * s.natDegree ∧ ∃ c : K, c ≠ 0 ∧ F.leadingCoeff = ι c * (ν * s.leadingCoeff ^ 3)) ∨
  (F.natDegree = 4 * s.natDegree ∧ ∃ c : K, c ≠ 0 ∧ F.leadingCoeff = ι c * (lam * s.leadingCoeff ^ 4))

theorem Mon.mono {σ t : Fn a b} {δ d d' : ℕ} (h : Mon σ δ d t) (hd : d ≤ d') : Mon σ δ d' t := by
  obtain ⟨c, i, j, e, r, hr, rfl⟩ := h
  exact ⟨c, i, j, e, r, hr.trans hd, rfl⟩

theorem Mon.zero (σ : Fn a b) (δ d : ℕ) : Mon σ δ d 0 := ⟨0, 0, 0, 0, 0, by simp, by simp⟩

theorem mon_mu (σ : Fn a b) (δ : ℕ) : Mon σ δ δ (n * σ) := ⟨1, 0, 1, 0, 1, by simp, by simp⟩

theorem Low0.mon {g : Pl} (h : g ∈ Low0 a b) (σ : Fn a b) (δ i : ℕ) : Mon σ δ 0 (g.coeff i) := by
  obtain ⟨d, c0, c1, c2, c3, c4, c5, e0, e1, e2, e3, e4⟩ := h
  rcases Nat.lt_or_ge 4 i with hi | hi
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact .zero _ _ _
  interval_cases i
  exacts [⟨c0, 0, 0, 0, 0, by simp, by simp [e0]⟩, ⟨c1, 0, 0, 0, 0, by simp, by simp [e1]⟩,
    ⟨c2, 1, 0, 0, 0, by simp, by simp [e2]⟩, ⟨c3, 0, 1, 0, 0, by simp, by simp [e3]⟩,
    ⟨c4, 0, 0, 1, 0, by simp, by simp [e4]⟩]

theorem Low0.sq_le : Low0 a b * Low0 a b ≤ Low a b * Low a b :=
  mul_le_mul' (fun _ h => Low0.low h) fun _ h => Low0.low h

theorem quad0 {q : Pl} (h : q ∈ Low0 a b * Low0 a b) : Quad 0 q := quad_of_mem (fun _ h => h) h

theorem odd_eq_zero (h2 : (2 : K) ≠ 0) {P Q : K[X]} (h : ofX a b P = ofX a b Q * n) : Q = 0 :=
  (mul_eq_zero.1 (neg_eq_zero.1 (parts_eq_zero (a := a) (b := b) (p := P) (q := -(C 2 * Q)) (by
    rw [fnN] at h
    simp only [map_neg, map_mul, ofX_C, map_ofNat]
    linear_combination h)).2)).resolve_left (C_ne_zero.2 h2)

section Forms
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0)
include h2 h3 ha hb hf

omit ha hb hf in
theorem pole_phi_sub (k : K) : pole (φ - ι k * f) = 8 := by
  have := (pole_targets (a := a) (b := b) h2 h3 one_ne_zero (-k)).1
  rwa [map_one, one_mul, map_neg, neg_mul, ← sub_eq_add_neg] at this

omit hf in
/-- No part of a sum of products of inputs is a multiple of `X' - k N²`. -/
theorem part_ne_mul {q : Pl} (hq : q ∈ Low a b * Low a b) (d : ℕ) (σ' : Fn a b) (c k : K) (h0 : σ' ≠ 0) :
    ι c * q.coeff d ≠ σ' * (φ - ι k * f) := fun e => by
  have p8 := pole_phi_sub (a := a) (b := b) h2 h3 k
  have g0 : φ - ι k * f ≠ 0 := fun h => by rw [h, pole_zero] at p8; omega
  have p₁ := pole_mul_le (ι c) (q.coeff d)
  have p₂ := (mid_of_mem h2 h3 hq).1 d
  rw [e, pole_mul h0 g0, p8, pole_algebraMap] at p₁
  obtain rfl : d = 8 := by
    by_contra hd
    rw [coeff_eq_zero_of_natDegree_lt ((quad hq).deg.trans_lt (by omega)), mul_zero] at e
    exact mul_ne_zero h0 g0 e.symm
  obtain ⟨p, r, rfl, z⟩ := of_pole_le_two (t := σ') (by omega)
  obtain rfl := z (by omega)
  have : p = 0 := phi_notMem h2 h3 ha hb (k := -(p * k)) (by
    convert mul_mem (ι_mem c) (ev_eight hq) using 1
    rw [e]; simp only [map_neg, map_mul, map_zero]; ring)
  exact h0 (by simp [this])

/-- A part of weight `d ≥ 5` of a sum of products of inputs is zero if `N Z` divides it and its pole order is below `d`. -/
theorem part_eq_zero {q : Pl} (hq : q ∈ Low0 a b * Low0 a b) {d : ℕ} (hd : 5 ≤ d) (hn : n ∣ q.coeff d)
    (hp : pole (q.coeff d) < d) : q.coeff d = 0 := by
  have hΔ := disc_ne h2 ha hf
  have n0 := fnN_ne_zero (a := a) (b := b) h2
  have x0 : x ≠ 0 := fun h => by have := pole_fnX (a := a) (b := b); rw [h, pole_zero] at this; omega
  have l0 : l ≠ 0 := fun h => by have := pole_fnL (a := a) (b := b) h3; rw [h, pole_zero] at this; omega
  have big : ∀ {c : K} {t : Fn a b}, t ≠ 0 → pole (ι c * t) < pole t → ι c * t = 0 := fun {c t} ht h => by
    by_contra h0
    rw [pole_mul (left_ne_zero_of_mul h0) ht] at h
    omega
  rcases Nat.lt_or_ge 8 d with h8 | h8
  · exact coeff_eq_zero_of_natDegree_lt ((quad0 hq).deg.trans_lt h8)
  interval_cases d
  · obtain ⟨s1, s2, s3, e⟩ := (quad0 hq).five
    obtain rfl : s1 = 0 := scalar_of_n_dvd h2 hΔ (k := 1) (r := ι s3 * x) hn (by rw [e]; ring)
    rw [e, map_zero, zero_mul, mul_zero, zero_add, zero_add, mul_assoc] at hp ⊢
    exact big (mul_ne_zero x0 n0) (by rwa [pole_mul x0 n0, pole_fnX, pole_fnN h2])
  · obtain ⟨s1, s2, s3, e⟩ := (quad0 hq).six
    have z : ι s1 * x = 0 := of_n_dvd h2 (of_n_dvd_mul h2 hΔ (k := 1) ((dvd_add_left (Dvd.intro (ι s3 * n) rfl)).1
      (by convert hn using 1; rw [e, ← fnN_sq']; ring))) (by
        have := pole_mul_le (ι s1) x
        rw [pole_algebraMap, pole_fnX] at this; omega)
    rw [e, z, zero_mul, mul_zero, zero_add, zero_add, ← fnN_sq'] at hp ⊢
    exact big (pow_ne_zero 2 n0) (by rwa [pole_pow, pole_fnN h2])
  · obtain ⟨s1, s2, e⟩ := (quad0 hq).seven
    rw [e, mul_zero, add_zero, mul_assoc] at hp ⊢
    exact big (mul_ne_zero n0 l0) (by rwa [pole_mul n0 l0, pole_fnN h2, pole_fnL h3])
  · obtain ⟨s1, s2, s3, e⟩ := (quad0 hq).eight
    rw [e, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hp ⊢
    exact big (pow_ne_zero 2 l0) (by rwa [pole_pow, pole_fnL h3])

omit hf in
theorem phi_sub_564 {c k c4 s1 s3 t : K}
    (e : ι c * (φ - ι k * f) = ι c4 * l * (ι s1 * x * l + ι s3 * f + ι t * n)) : c = 0 := by
  obtain ⟨-, -, -, -, e4, -⟩ := coeffs (a := a) (b := b) h2 (c * (a ^ 2 - 4 * k * b) - 4 * a * b * c4 * s3)
    (c * (-8 * b - 4 * k * a) - c4 * (a ^ 2 * s1 + 4 * a ^ 2 * s3)) (-2 * a * c - 12 * b * c4 * s3)
    (-4 * k * c - c4 * (6 * a * s1 + 16 * a * s3)) c (-(c4 * (9 * s1 + 12 * s3))) 0 0 0 (-(a * c4 * t)) 0
    (-(3 * c4 * t)) 0 0 0 0 (by
      simp only [fnL, fnF, dX, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at e ⊢
      linear_combination e)
  exact e4

omit hf in
theorem phi_sub_582 {c k c2 s1 s3 : K} (e : ι c * (φ - ι k * f) = ι c2 * x * (ι s1 * l ^ 2 + ι s3 * f)) : c = 0 := by
  obtain ⟨-, -, e2, -, e4, -⟩ := coeffs (a := a) (b := b) h2 (c * (a ^ 2 - 4 * k * b))
    (c * (-8 * b - 4 * k * a) - c2 * (a ^ 2 * s1 + 4 * b * s3)) (-2 * a * c - 4 * a * c2 * s3)
    (-4 * k * c - 6 * a * c2 * s1) (c - 4 * c2 * s3) (-(9 * c2 * s1)) 0 0 0 0 0 0 0 0 0 0 (by
      simp only [fnL, fnF, dX, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at e ⊢
      linear_combination e)
  exact cancel h2 h3 ha hb 0 1 1 0 (by linear_combination a * e4 - e2)

end Forms

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0)
variable {s : (Fn a b)[X]} (hδ : 5 ≤ s.natDegree) (hp : pole s.leadingCoeff + 4 ≤ s.natDegree) 
  (hm : InCone (C (fnN a b) * s))
include h2 h3 ha hb hf hδ hp hm

/-- If no known value is heavier than `Z'` and their parts of that weight are combinations of its top and one form `h`,
then one more step gives no other target. -/
theorem not_high_of_le {U : Submodule K Pl} {h : Fn a b} (hU : ∀ y ∈ U, y.natDegree ≤ s.natDegree ∧
      ∃ α β : K, y.coeff s.natDegree = ι α * (n * s.leadingCoeff) + ι β * h)
    (hh : ∀ (σ' : Fn a b) (c k : K), σ' ≠ 0 → ι c * h ≠ σ' * (φ - ι k * f)) {F : Pl} (hF : F ∈ U * U) :
    ¬HighS s F := fun hi => by
  have hσ : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hδ)
  obtain ⟨d, A, B, D, e⟩ : F.natDegree ≤ 2 * s.natDegree ∧ ∃ A B D : K, F.coeff (2 * s.natDegree)
      = ι A * (n * s.leadingCoeff) ^ 2 + ι B * (n * s.leadingCoeff) * h + ι D * h ^ 2 := by
    clear hi
    refine Submodule.mul_induction_on hF (fun u hu v hv => ?_) fun u v hu hv => ?_
    · obtain ⟨du, α, β, eu⟩ := hU u hu
      obtain ⟨dv, α', β', ev⟩ := hU v hv
      exact ⟨natDegree_mul_le.trans (by omega), α * α', α * β' + α' * β, β * β', by
        rw [two_mul, coeff_mul_add_eq_of_natDegree_le du dv, eu, ev]; simp only [map_add, map_mul]; ring⟩
    · obtain ⟨du, A, B, D, eu⟩ := hu
      obtain ⟨dv, A', B', D', ev⟩ := hv
      exact ⟨(natDegree_add_le _ _).trans (max_le du dv), A + A', B + B', D + D', by
        rw [coeff_add, eu, ev]; simp only [map_add]; ring⟩
  rcases hi with ⟨d', c, hc, e'⟩ | ⟨d', -⟩ | ⟨d', -⟩
  · obtain ⟨σ', k, e₁, e₂⟩ := quadratic_form h2 h3 ha hb hf hσ hc (by rw [← e', lc_eq d', e])
    exact hh (ι c * σ') B k (mul_ne_zero ((map_ne_zero_iff _ (algebraMap K (Fn a b)).injective).2 hc)
      (right_ne_zero_of_mul (e₁ ▸ hσ))) e₂
  · omega
  · omega

/-- Two steps from the inputs and `Z'`, each a sum of products, give no other target. -/
theorem not_high_two_steps {r F : Pl} (hr : r ∈ Gift s * Gift s)
    (hF : F ∈ (Gift s ⊔ Submodule.span K {r}) * (Gift s ⊔ Submodule.span K {r})) :
    ¬HighS s F := fun hi => by
  have hΔ := disc_ne h2 ha hf
  have s0 : s ≠ 0 := by rintro rfl; simp at hδ
  have hσ : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 s0
  have n0 := fnN_ne_zero (a := a) (b := b) h2
  obtain ⟨m, hm'⟩ : ∃ m, m = C n * s := ⟨_, rfl⟩
  have dm : m.natDegree = s.natDegree := by rw [hm', natDegree_C_mul n0]
  have lm : m.leadingCoeff = n * s.leadingCoeff := by rw [hm', leadingCoeff_mul, leadingCoeff_C]
  have m0 : m ≠ 0 := fun h => by rw [h, natDegree_zero] at dm; omega
  have G : Gift s = Low0 a b ⊔ Submodule.span K {m} := by rw [hm', Gift]
  have cm : m.coeff s.natDegree = n * s.leadingCoeff := by rw [← lm, lc_eq dm]
  have pμ : pole (n * s.leadingCoeff) < s.natDegree := by rw [pole_mul n0 hσ, pole_fnN h2]; omega
  rw [G] at hr
  obtain ⟨q, hq, v, hv, c₀, er⟩ := mem_sq_step hr
  have dq := (quad0 hq).deg
  have dv := hv.1
  have dvm : (v * m).natDegree ≤ v.natDegree + s.natDegree := dm ▸ natDegree_mul_le
  have dqv := natDegree_add_le q (v * m)
  have sq : c₀ ≠ 0 → r.natDegree = 2 * s.natDegree ∧ r.leadingCoeff = ι c₀ * (n * s.leadingCoeff) ^ 2 := fun hc => by
    obtain ⟨d₁, e₁⟩ := top_smul hc (m ^ 2)
    rw [natDegree_pow, dm] at d₁
    obtain ⟨d₂, e₂⟩ := top_add (u := c₀ • m ^ 2) (v := q + v * m) (by omega)
    rw [er, add_comm, d₂, e₂, d₁, e₁, leadingCoeff_pow, lm]
    exact ⟨rfl, rfl⟩
  have lin : c₀ = 0 → r = q + v * m := fun hc => by rw [er, hc, zero_smul, add_zero]
  have ge : c₀ = 0 → 1 ≤ v.natDegree → v.natDegree + s.natDegree ≤ r.natDegree := fun hc h₁ => by
    refine le_natDegree_of_ne_zero fun h0 => ?_
    have v0 : v.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at h₁)
    rw [lin hc, coeff_add, coeff_mul_add_eq_of_natDegree_le le_rfl dm.le, cm] at h0
    have e := eq_neg_of_add_eq_zero_left h0
    have p₁ := pole_mul_le (v.coeff v.natDegree) (n * s.leadingCoeff)
    have p₂ := Low.cone h2 h3 (Low0.low hv) v.natDegree
    have z := part_eq_zero h2 h3 ha hb hf hq (d := v.natDegree + s.natDegree) (by omega)
      ⟨-(v.coeff v.natDegree * s.leadingCoeff), by rw [e]; ring⟩ (by
        have := pole_smul_le (-1 : K) (v.coeff v.natDegree * (n * s.leadingCoeff))
        rw [neg_one_smul, ← e] at this
        omega)
    rw [z, zero_add] at h0
    exact mul_ne_zero v0 (mul_ne_zero n0 hσ) h0
  rcases Nat.lt_or_ge s.natDegree r.natDegree with big | small
  swap
  · have hc : c₀ = 0 := by by_contra hc; have := (sq hc).1; omega
    have v0 : v.natDegree = 0 := by by_contra h; have := ge hc (by omega); omega
    obtain ⟨-, k₀, -, -, -, -, -, ev, -⟩ := hv
    have cr : r.coeff s.natDegree = ι k₀ * (n * s.leadingCoeff) + q.coeff s.natDegree := by
      rw [lin hc, coeff_add, eq_C_of_natDegree_eq_zero v0, coeff_C_mul, ev, cm, add_comm]
    refine not_high_of_le h2 h3 ha hb hf hδ hp hm (h := q.coeff s.natDegree) (fun y hy => ?_)
      (fun σ' c k h0 => part_ne_mul h2 h3 ha hb (Low0.sq_le hq) _ σ' c k h0) hF hi
    obtain ⟨β, y', hy', rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
    rw [G] at hy'
    obtain ⟨α, A, hA, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy'
    have := hA.1
    have := natDegree_smul_le β r
    have := natDegree_smul_le α m
    have := natDegree_add_le (α • m) A
    refine ⟨(natDegree_add_le _ _).trans (max_le (by omega) (by omega)), β * k₀ + α, β, ?_⟩
    rw [coeff_add, coeff_add, coeff_smul', coeff_smul', cr, cm,
      coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < s.natDegree)]
    simp only [map_add, map_mul]; ring
  have r0 : r ≠ 0 := fun h => by rw [h, natDegree_zero] at big; omega
  have le₀ : c₀ = 0 → r.natDegree ≤ 8 ∨ r.natDegree ≤ s.natDegree + 4 := fun hc => by
    rw [lin hc]
    have := natDegree_add_le q (v * m)
    have := natDegree_mul_le (p := v) (q := m)
    omega
  have le₂ : r.natDegree ≤ 2 * s.natDegree := by
    by_cases hc : c₀ = 0
    · have := le₀ hc; omega
    · exact (sq hc).1.le
  have part : c₀ = 0 → r.leadingCoeff
      = q.coeff r.natDegree + v.coeff (r.natDegree - s.natDegree) * (n * s.leadingCoeff) := fun hc => by
    have dv' : v.natDegree ≤ r.natDegree - s.natDegree := by
      by_cases h : 1 ≤ v.natDegree
      · have := ge hc h; omega
      · omega
    have := coeff_mul_add_eq_of_natDegree_le dv' dm.le
    rw [Nat.sub_add_cancel big.le, cm] at this
    rw [← this, ← coeff_add, ← lin hc, coeff_natDegree]
  have mon : c₀ ≠ 0 ∨ 8 < r.natDegree → Mon s.leadingCoeff s.natDegree r.natDegree r.leadingCoeff := fun h => by
    by_cases hc : c₀ = 0
    · have h8 := h.resolve_left (not_not.2 hc)
      rw [part hc, coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < r.natDegree), zero_add]
      exact ((Low0.mon hv _ _ _).mul (mon_mu _ _)).mono (by omega)
    · rw [(sq hc).1, (sq hc).2, pow_two, two_mul]
      exact ((mon_mu _ _).mul (mon_mu _ _)).smul c₀
  obtain ⟨Q, hQ, V, hV, c₁, rfl⟩ := mem_sq_step hF
  rw [G] at hQ hV
  obtain ⟨q₂, hq₂, v₂, hv₂, c₃, rfl⟩ := mem_sq_step hQ
  obtain ⟨c₂, A, hA, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hV
  have dA := hA.1
  have dG : (q₂ + v₂ * m).natDegree < 2 * s.natDegree := by
    have := (quad0 hq₂).deg
    have := hv₂.1
    have := natDegree_mul_le (p := v₂) (q := m)
    have := natDegree_add_le q₂ (v₂ * m)
    omega
  have dM : (c₃ • m ^ 2).natDegree ≤ 2 * s.natDegree := (natDegree_smul_le _ _).trans (by rw [natDegree_pow, dm])
  have dQ := natDegree_add_le (q₂ + v₂ * m) (c₃ • m ^ 2)
  have dAr := natDegree_mul_le (p := A) (q := r)
  have dmr : (m * r).natDegree = s.natDegree + r.natDegree := by rw [natDegree_mul m0 r0, dm]
  have dR := natDegree_add_le (q₂ + v₂ * m + c₃ • m ^ 2) (A * r)
  rw [show q₂ + v₂ * m + c₃ • m ^ 2 + (c₂ • m + A) * r + c₁ • r ^ 2
    = c₁ • r ^ 2 + (c₂ • (m * r) + (q₂ + v₂ * m + c₃ • m ^ 2 + A * r)) by rw [add_mul, smul_mul_assoc]; abel] at hi
  by_cases h₁ : c₁ = 0
  swap
  · obtain ⟨d₁, e₁⟩ := top_smul h₁ (r ^ 2)
    rw [natDegree_pow] at d₁
    have := natDegree_smul_le c₂ (m * r)
    have := natDegree_add_le (c₂ • (m * r)) (q₂ + v₂ * m + c₃ • m ^ 2 + A * r)
    obtain ⟨d₂, e₂⟩ := top_add (u := c₁ • r ^ 2) (v := c₂ • (m * r) + (q₂ + v₂ * m + c₃ • m ^ 2 + A * r)) (by omega)
    rw [HighS, d₂, e₂, d₁, e₁, leadingCoeff_pow] at hi
    rcases hi with ⟨d, -⟩ | ⟨d, c, hc, e⟩ | ⟨d, c, hc, e⟩
    · omega
    · refine hc (not_mon_nu h2 h3 ha hb hf hσ (δ := s.natDegree) (by omega) ?_)
      rw [← e, ← d, pow_two, two_mul]
      exact ((mon (.inr (by omega))).mul (mon (.inr (by omega)))).smul c₁
    · exact hc (lam_ne_sq' h2 h3 ha hb hf (t := s.leadingCoeff ^ 2) (w := r.leadingCoeff) (c := c₁)
        (pow_ne_zero 2 hσ) (by rw [e]; ring))
  rw [h₁, zero_smul, zero_add] at hi
  by_cases h₂ : c₂ = 0
  swap
  · obtain ⟨d₁, e₁⟩ := top_smul h₂ (m * r)
    obtain ⟨d₂, e₂⟩ := top_add (u := c₂ • (m * r)) (v := q₂ + v₂ * m + c₃ • m ^ 2 + A * r) (by omega)
    rw [HighS, d₂, e₂, d₁, e₁, dmr, leadingCoeff_mul, lm] at hi
    rcases hi with ⟨d, -⟩ | ⟨d, c, hc, e⟩ | ⟨d, -⟩
    · omega
    · refine hc (not_mon_nu h2 h3 ha hb hf hσ (δ := s.natDegree) (by omega) ?_)
      rw [← e, ← d]
      exact ((mon_mu _ _).mul (mon (.inr (by omega)))).smul c₂
    · omega
  rw [h₂, zero_smul, zero_add] at hi
  obtain ⟨d, c, hc, e⟩ := hi.resolve_right (by rintro (⟨d, -⟩ | ⟨d, -⟩) <;> omega)
  have dAr' : (A * r).natDegree ≤ 2 * s.natDegree := le_of_add (by omega) d.le
  have key : ι c * ((φ - ι (c₃ / c) * f) * s.leadingCoeff ^ 2) = (A * r).coeff (2 * s.natDegree) := by
    have e₃ : (m ^ 2).coeff (2 * s.natDegree) = (n * s.leadingCoeff) ^ 2 := by
      rw [coeff_pow_of_natDegree_le dm.le, cm]
    have u : ι c * ι (c₃ / c) = ι c₃ := by rw [← map_mul, mul_div_cancel₀ _ hc]
    rw [lc_eq d, coeff_add, coeff_add, coeff_eq_zero_of_natDegree_lt dG, zero_add, coeff_smul', e₃, mul_pow,
      fnN_sq'] at e
    linear_combination -e - f * s.leadingCoeff ^ 2 * u
  have fin : ¬Mon s.leadingCoeff s.natDegree (2 * s.natDegree) ((A * r).coeff (2 * s.natDegree)) := fun h =>
    hc (not_mon_phi h2 h3 ha hb hf hσ (δ := s.natDegree) (by omega) (by rw [key]; exact h))
  rcases dAr'.eq_or_lt with dE | dE
  swap
  · exact fin (by rw [coeff_eq_zero_of_natDegree_lt dE]; exact .zero _ _ _)
  have A0 : A ≠ 0 := by rintro rfl; rw [zero_mul, natDegree_zero] at dE; omega
  rw [← lc_eq dE, leadingCoeff_mul] at key fin
  rw [natDegree_mul A0 r0] at dE
  by_cases hm₀ : c₀ ≠ 0 ∨ 8 < r.natDegree
  · exact fin (((Low0.mon hA _ _ _).mul (mon hm₀)).mono (by omega))
  push Not at hm₀
  rw [part hm₀.1] at key fin
  obtain ⟨-, -, -, a2, a3, a4, _, -, -, eA2, eA3, eA4⟩ := hA
  obtain ⟨-, -, k1, k2, k3, -, -, -, ev1, ev2, ev3, -⟩ := hv
  obtain ⟨p, t, eσ, ht⟩ := of_pole_le_two (t := s.leadingCoeff) (by omega)
  have five : s.natDegree = 5 → s.leadingCoeff = ι p ∧ c * p ^ 2 ≠ 0 := fun h => by
    have e : s.leadingCoeff = ι p := by rw [eσ, ht (by omega), map_zero, zero_mul, add_zero]
    exact ⟨e, mul_ne_zero hc (pow_ne_zero 2 fun h0 => hσ (by rw [e, h0, map_zero]))⟩
  rcases (by omega : s.natDegree = 5 ∧ r.natDegree = 6 ∧ A.natDegree = 4 ∨ s.natDegree = 5 ∧ r.natDegree = 7 ∧
    A.natDegree = 3 ∨ s.natDegree = 5 ∧ r.natDegree = 8 ∧ A.natDegree = 2 ∨ s.natDegree = 6 ∧ r.natDegree = 8 ∧
    A.natDegree = 4) with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩
  · obtain ⟨e₅, ne⟩ := five a₁
    obtain ⟨s1, s2, s3, e₆⟩ := (quad0 hq).six
    rw [lc_eq a₃, a₁, a₂, eA4, e₆, show 6 - 5 = 1 from rfl, ev1, e₅] at key
    exact ne (phi_sub_564 h2 h3 ha hb (k := c₃ / c) (c4 := a4) (s1 := s1) (s3 := s3) (t := k1 * p) (by
      simp only [map_mul, map_pow]; linear_combination key))
  · obtain ⟨e₅, ne⟩ := five a₁
    rw [lc_eq a₃, eA3, e₅] at key
    exact ne (not_n_dvd_phi h2 hΔ (k := -(c * p ^ 2 * (c₃ / c))) (by
      refine ⟨ι a3 * (q.coeff r.natDegree + v.coeff (r.natDegree - s.natDegree) * (n * ι p)), ?_⟩
      simp only [map_mul, map_pow, map_neg]; linear_combination key))
  · obtain ⟨e₅, ne⟩ := five a₁
    obtain ⟨s1, s2, s3, e₈⟩ := (quad0 hq).eight
    rw [lc_eq a₃, a₁, a₂, eA2, e₈, show 8 - 5 = 3 from rfl, ev3, e₅] at key
    exact ne (phi_sub_582 h2 h3 ha hb (k := c₃ / c) (c2 := a2) (s1 := s1) (s3 := k3 * p) (by
      rw [← fnN_sq'] at key ⊢
      simp only [map_mul, map_pow]; linear_combination key))
  · obtain ⟨s1, s2, s3, e₈⟩ := (quad0 hq).eight
    rw [lc_eq a₃, a₂, eA4, e₈, show 8 - s.natDegree = 2 by omega, ev2] at key fin
    have z := congrArg (ofX a b) (odd_eq_zero (a := a) (b := b) h2
      (P := C c * ((dX a b - C (c₃ / c) * (C 4 * (X ^ 3 + C a * X + C b))) * (C p + C t * X) ^ 2)
        - C (a4 * s1) * (C 3 * X ^ 2 + C a) ^ 3)
      (Q := C (a4 * k2) * (C 3 * X ^ 2 + C a) * X * (C p + C t * X)) (by
        rw [eσ] at key
        simp only [fnL, fnF, ofX_C, ofX_X, map_add, map_sub, map_mul, map_pow, map_ofNat] at key ⊢
        linear_combination key))
    refine fin ⟨a4 * s1, 0, 0, 3, 0, by simp, ?_⟩
    rw [eσ]
    simp only [fnL, ofX_C, ofX_X, map_add, map_mul, map_pow, map_ofNat, map_zero] at z ⊢
    linear_combination n * z

end NistP.LowerBound.OnCurve
