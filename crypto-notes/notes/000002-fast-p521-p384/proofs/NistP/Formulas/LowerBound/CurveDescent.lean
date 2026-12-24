import NistP.Formulas.LowerBound.CurveKinds

/-!
# One curve: the descent at a constant scale

After two products a third gives, of the targets, at most `X'`, and after it a fourth gives none of the others. The result is in
`NistP.Formulas.LowerBound.CurveSeven`.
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
local notation "tX" => (C (ofX a b (dX a b)) * X ^ 8 : Polynomial (Fn a b))

variable (a b) in
/-- A value whose top form is `L'` or `N'`. -/
def High (F : Pl) : Prop := (F.natDegree = 16 ∧ ∃ c : K, c ≠ 0 ∧ F.leadingCoeff = ι c * lam) ∨
  (F.natDegree = 12 ∧ ∃ c : K, c ≠ 0 ∧ F.leadingCoeff = ι c * ν)

theorem High.le {F : Pl} (h : High a b F) : 12 ≤ F.natDegree := by rcases h with h | h <;> omega

theorem natDegree_tX : (tX).natDegree = 8 := natDegree_C_mul_X_pow _ _ dX_ne_zero

theorem coeff_tX : (tX).coeff 8 = φ := by simp

theorem Flat.sq {W : Submodule K Pl} (h : Flat W) : ∀ y ∈ W, y ∈ Low a b * Low a b := fun y hy => by
  obtain ⟨f₁, hf₁, g₁, hg₁, f₂, hf₂, g₂, hg₂, h⟩ := h
  obtain ⟨α, β, r, hr, rfl⟩ := h y hy
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.mul_mem_mul hf₁ hg₁))
    (Submodule.smul_mem _ _ (Submodule.mul_mem_mul hf₂ hg₂))) (Low.sq hr)

theorem lc_eq {u : Pl} {d : ℕ} (h : u.natDegree = d) : u.leadingCoeff = u.coeff d := by rw [leadingCoeff, h]

theorem coeff_eight {u v : Pl} (hu : u.natDegree ≤ 4) (hv : v.natDegree ≤ 4) : (u * v).coeff 8 = u.coeff 4 * v.coeff 4 :=
  coeff_mul_add_eq_of_natDegree_le hu hv

theorem Shallow.kinds {W : Submodule K Pl} (h : Shallow W) : ∃ u ∈ Mid a b, ∃ v ∈ Mid a b, u.natDegree ≤ 4 ∧
    v.natDegree ≤ 4 ∧ ∀ y ∈ W, y.natDegree ≤ 8 ∧ y.coeff 8 ∈ Ev a b ∧
      ((u * v).natDegree ≤ 4 → y.natDegree ≤ 4) ∧ (4 < (u * v).natDegree → y ∈ Mid a b ∧ y.natDegree ≤ 4 ∨
        y.natDegree = u.natDegree + v.natDegree ∧ ∃ c : K, y.leadingCoeff = ι c * (u.leadingCoeff * v.leadingCoeff)) := by
  obtain ⟨u, hu, v, hv, du, dv, mem⟩ := h
  refine ⟨u, hu, v, hv, du, dv, fun y hy => ?_⟩
  obtain ⟨β, r, hr, dr, rfl⟩ := mem y hy
  have := natDegree_mul_le (p := u) (q := v)
  have := natDegree_smul_le β (u * v)
  have := natDegree_add_le (β • (u * v)) r
  refine ⟨by omega, ?_, fun _ => by omega, fun h => ?_⟩
  · rw [coeff_add, coeff_smul', coeff_eight du dv, coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < 8), add_zero]
    exact mul_mem (ι_mem _) (mul_mem (Mid.ev hu) (Mid.ev hv))
  · by_cases hβ : β = 0
    · rw [hβ, zero_smul, zero_add]; exact .inl ⟨hr, dr⟩
    · have p0 : u * v ≠ 0 := fun h0 => by simp [h0] at h
      obtain ⟨e, e'⟩ := top_smul hβ (u * v)
      obtain ⟨d, d'⟩ := top_add (u := β • (u * v)) (v := r) (by omega)
      exact .inr ⟨by rw [d, e, natDegree_mul (left_ne_zero_of_mul p0) (right_ne_zero_of_mul p0)], β, by
        rw [d', e', leadingCoeff_mul]⟩

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
include h2 h3 ha hb hΔ

theorem High.not_pure {F : Pl} (h : High a b F) : ¬Pure a b F.natDegree F.leadingCoeff := fun p => by
  rcases h with ⟨d, c, hc, e⟩ | ⟨d, c, hc, e⟩ <;> rw [d, e] at p
  exacts [hc (not_pure_lam h2 h3 ha hb hΔ p), hc (not_pure_nu h2 h3 ha hb hΔ p)]

omit hΔ in
theorem High.notMem {F : Pl} (h : High a b F) : F.leadingCoeff ∉ Ev a b := fun p => by
  rcases h with ⟨-, c, hc, e⟩ | ⟨-, c, hc, e⟩ <;> rw [e] at p
  exacts [hc (lam_notMem h2 h3 ha hb p), hc (nu_notMem h2 h3 ha hb p)]

omit hΔ in
theorem phi_notMem' {c : K} (h : ι c * φ ∈ Ev a b) : c = 0 := phi_notMem h2 h3 ha hb (k := 0) (by simpa using h)

omit hΔ in
theorem phi_notMem₁ : φ ∉ Ev a b := fun h => one_ne_zero (phi_notMem' h2 h3 ha hb (a := a) (b := b) (by simpa using h))

/-- Products of two values of weight below eight in the flat case. -/
theorem flat_nu {u v : Pl} (hu : u ∈ Low a b * Low a b) (hv : v ∈ Low a b * Low a b) {c : K}
    (d : u.natDegree + v.natDegree = 12) (e : u.leadingCoeff * v.leadingCoeff = ι c * ν) : c = 0 := by
  have du := (quad hu).deg
  have dv := (quad hv).deg
  wlog le : v.natDegree ≤ u.natDegree generalizing u v
  · exact this hv hu (by omega) (mul_comm u.leadingCoeff _ ▸ e) dv du (by omega)
  rcases (by omega : u.natDegree = 8 ∧ v.natDegree = 4 ∨ u.natDegree = 7 ∨ u.natDegree = 6 ∧ v.natDegree = 6) with
    ⟨d₁, d₂⟩ | d₁ | ⟨d₁, d₂⟩
  · exact nu_notMem h2 h3 ha hb (by
      rw [← e, lc_eq d₁, lc_eq d₂]; exact mul_mem (ev_eight hu) (Mid.ev (mid_of_mem h2 h3 hv)))
  · exact not_n_dvd_nu h2 hΔ (by rw [← e, lc_eq d₁]; exact (ev_seven hu).2.mul_right _)
  · obtain ⟨A, B, D, e₁⟩ := (quad hu).six
    obtain ⟨A', B', D', e₂⟩ := (quad hv).six
    exact nu_66 h2 h3 ha hb (by rw [← e, lc_eq d₁, lc_eq d₂, e₁, e₂])

/-- A third product gives neither `N'` nor `L'` as a top form. -/
theorem not_high_three {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Low a b) 2 W) {u v F : Pl} (hu : u ∈ W)
    (hv : v ∈ W) (hF : F ∈ W ⊔ Submodule.span K {u * v}) : ¬High a b F := fun hi => by
  obtain ⟨u, hu, v, hv, w, hw, rfl, hp⟩ := step_form (reach_cone h2 h3 h) hu hv hF
  have d := hi.le
  rcases three_kinds h2 h3 h with hW | hW | ⟨p, q, hW⟩
  · obtain ⟨u₀, -, v₀, -, du₀, dv₀, k⟩ := hW.kinds
    obtain ⟨du, eu, lu, ku⟩ := k u hu
    obtain ⟨dv, ev, lv, kv⟩ := k v hv
    obtain ⟨-, -, s, e⟩ := top_of_lt (w := w) (by have := (k w hw).1; omega) hp
    have big : 4 < (u₀ * v₀).natDegree := by
      by_contra hb
      have := lu (by omega)
      have := lv (by omega)
      omega
    refine hi.notMem h2 h3 ha hb (e ▸ ?_)
    rcases ku big with ⟨mu, du'⟩ | ⟨du', c, eu'⟩ <;> rcases kv big with ⟨mv, dv'⟩ | ⟨dv', c', ev'⟩
    · omega
    · rw [lc_eq (by omega : u.natDegree = 4), lc_eq (by omega : v.natDegree = 8)]; exact mul_mem (Mid.ev mu) ev
    · rw [lc_eq (by omega : u.natDegree = 8), lc_eq (by omega : v.natDegree = 4)]; exact mul_mem eu (Mid.ev mv)
    · rcases hi with ⟨d', -⟩ | ⟨d', k, hk, e'⟩
      · rw [lc_eq (by omega : u.natDegree = 8), lc_eq (by omega : v.natDegree = 8)]; exact mul_mem eu ev
      · exact absurd (nu_ne_sq' h2 h3 ha hb hΔ (k := c * c') (s := u₀.leadingCoeff * v₀.leadingCoeff)
          (by rw [← e', ← e, eu', ev', map_mul]; ring)) hk
  · have du := (quad (hW.sq u hu)).deg
    have dv := (quad (hW.sq v hv)).deg
    obtain ⟨-, -, s, e⟩ := top_of_lt (w := w) (by have := (quad (hW.sq w hw)).deg; omega) hp
    rcases hi with ⟨d', c, hc, e'⟩ | ⟨d', c, hc, e'⟩
    · refine hc (lam_notMem h2 h3 ha hb ?_)
      rw [← e', ← e, lc_eq (by omega : u.natDegree = 8), lc_eq (by omega : v.natDegree = 8)]
      exact mul_mem (ev_eight (hW.sq u hu)) (ev_eight (hW.sq v hv))
    · exact hc (flat_nu h2 h3 ha hb hΔ (hW.sq u hu) (hW.sq v hv) (by omega) (e.trans e'))
  · refine hi.not_pure h2 h3 ha hb hΔ ?_
    have p8 := (quad hW.sq).deg
    rcases Nat.lt_or_ge (u * v + w).natDegree (u * v).natDegree with lt | le
    · obtain ⟨-, A, hA, B, hB, e⟩ := hW.cancel_top hu hv hw hp (by omega) lt
      rw [e] at d ⊢
      have := (quad hB).deg
      have := natDegree_add_le (p * A) B
      obtain ⟨d₁, e₁⟩ := top_add (u := p * A) (v := B) (by omega)
      have p0 : p * A ≠ 0 := fun h0 => by rw [d₁, h0, natDegree_zero] at d; omega
      rw [d₁, e₁, leadingCoeff_mul, natDegree_mul (left_ne_zero_of_mul p0) (right_ne_zero_of_mul p0)]
      exact (hW.pure_p h2 h3).mul (Low.pure h2 h3 hA _)
    · exact hW.pure_coeff h2 h3 hu hv hw hp (by omega)
        (fun mu mv => by have := (quad (Submodule.mul_mem_mul mu mv)).deg; omega) le (le_of_add le le_rfl)

/-- No combination with `X'` loses its part of weight eight. -/
theorem eight_ne {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Low a b) 2 W) {y : Pl} (hy : y ∈ W)
    (d : y.natDegree ≤ 8) {s : K} (e : y.coeff 8 = ι s * φ) : s = 0 := by
  rcases three_kinds h2 h3 h with hW | hW | ⟨p, q, hW⟩
  · obtain ⟨_, -, _, -, -, -, k⟩ := hW.kinds
    exact phi_notMem' h2 h3 ha hb (e ▸ (k y hy).2.1)
  · exact phi_notMem' h2 h3 ha hb (e ▸ ev_eight (hW.sq y hy))
  · refine not_pure_phi h2 h3 ha hb hΔ (k := 0) ?_
    rw [map_zero, zero_mul, add_zero, ← e]
    rcases d.eq_or_lt with d | d
    · rw [← lc_eq d, ← d]; exact hW.pure h2 h3 hy
    · rw [coeff_eq_zero_of_natDegree_lt d]; exact .zero 8

theorem tX_notMem {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Low a b) 2 W) : tX ∉ W := fun hm =>
  one_ne_zero (eight_ne h2 h3 ha hb hΔ h hm natDegree_tX.le (s := 1) (by simp))

omit hΔ in
/-- `X'` is no product of three top forms of weight at most four. -/
theorem phi_ne_three {u v w : Pl} (hu : u ∈ Mid a b) (hv : v ∈ Mid a b) (hw : w ∈ Mid a b) (du : u.natDegree ≤ 4)
    (dv : v.natDegree ≤ 4) (w₁ : 1 ≤ w.natDegree) (w₃ : w.natDegree ≤ 3) (d : u.natDegree + v.natDegree + w.natDegree = 8)
    {c : K} (e : φ = ι c * (u.leadingCoeff * v.leadingCoeff) * w.leadingCoeff) : False := by
  have one : ∀ {y : Pl}, y ∈ Mid a b → pole y.leadingCoeff ≤ y.natDegree ∧ (y.natDegree = 1 → pole y.leadingCoeff = 0) :=
    fun {y} hy => ⟨hy.1 _, fun h => by
      obtain ⟨k, hk⟩ := InCone.const hy.1 (i := 1) le_rfl
      rw [lc_eq h, hk, pole_algebraMap]⟩
  have p8 : pole φ = 8 := by rw [pole_ofX, natDegree_dX]
  have p₁ := pole_mul_le (ι c * (u.leadingCoeff * v.leadingCoeff)) w.leadingCoeff
  have p₂ := pole_mul_le (ι c) (u.leadingCoeff * v.leadingCoeff)
  have p₃ := pole_mul_le u.leadingCoeff v.leadingCoeff
  rw [← e, p8] at p₁
  rw [pole_algebraMap] at p₂
  obtain ⟨_, _⟩ := one hu
  obtain ⟨_, _⟩ := one hv
  obtain ⟨_, _⟩ := one hw
  wlog le : u.natDegree ≤ v.natDegree generalizing u v
  · exact this hv hu dv du (by omega) (by rw [e]; ring) (by rwa [mul_comm v.leadingCoeff])
      (by rwa [mul_comm v.leadingCoeff]) (by rw [mul_comm v.leadingCoeff]; omega) ‹_› ‹_› ‹_› ‹_› (by omega)
  have two : ∀ {y : Pl}, y ∈ Mid a b → y.natDegree = 2 → ∃ p q : K, y.leadingCoeff = ι p + ι q * x := fun {y} hy h => by
    obtain ⟨p, q, e, -⟩ := of_pole_le_two (hy.1 2)
    exact ⟨p, q, by rw [lc_eq h, e]⟩
  rcases (by omega : u.natDegree = 2 ∧ v.natDegree = 4 ∧ w.natDegree = 2 ∨ u.natDegree = 3 ∧ v.natDegree = 3 ∧
    w.natDegree = 2 ∨ u.natDegree = 2 ∧ v.natDegree = 3 ∧ w.natDegree = 3) with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩
  · obtain ⟨p, q, e₁⟩ := two hu a₁
    obtain ⟨p', q', e₃⟩ := two hw a₃
    obtain ⟨u0, u2, m, e₂⟩ := hv.2.2
    exact one_ne_zero (phi_224 h2 h3 ha hb (c := 1) (p := c * p) (q := c * q) (p1 := p') (q1 := q') (u0 := u0) (u2 := u2)
      (m := m) (by rw [e, e₁, e₃, lc_eq a₂, e₂]; simp only [map_mul, map_one]; ring))
  · obtain ⟨p, q, e₃⟩ := two hw a₃
    obtain ⟨β, μ, e₁⟩ := hu.2.1
    obtain ⟨β', μ', e₂⟩ := hv.2.1
    exact one_ne_zero (phi_233 h2 h3 ha hb (c := 1) (p := c * p) (q := c * q) (be := β) (m := μ) (be1 := β') (m1 := μ')
      (by rw [e, e₃, lc_eq a₁, lc_eq a₂, e₁, e₂]; simp only [map_mul, map_one]; ring))
  · obtain ⟨p, q, e₁⟩ := two hu a₁
    obtain ⟨β, μ, e₂⟩ := hv.2.1
    obtain ⟨β', μ', e₃⟩ := hw.2.1
    exact one_ne_zero (phi_233 h2 h3 ha hb (c := 1) (p := c * p) (q := c * q) (be := β) (m := μ) (be1 := β') (m1 := μ')
      (by rw [e, e₁, lc_eq a₂, lc_eq a₃, e₂, e₃]; simp only [map_mul, map_one]; ring))

omit hΔ in
theorem Shallow.of_tX {W : Submodule K Pl} (hW : Shallow W) {u v w : Pl} (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W)
    (hp : Proper u v) (e : tX = u * v + w) : ∀ y ∈ W, y.natDegree ≤ 4 := by
  obtain ⟨u₀, hu₀, v₀, hv₀, du₀, dv₀, k⟩ := hW.kinds
  rcases Nat.lt_or_ge 4 (u₀ * v₀).natDegree with big | small
  swap
  · exact fun y hy => (k y hy).2.2.1 small
  exfalso
  have d8 : (u * v).natDegree ≤ 8 := le_of_add (k w hw).1 (by rw [add_comm, ← e]; exact natDegree_tX.le)
  have e8 : φ = (u * v).coeff 8 + w.coeff 8 := by rw [← coeff_add, ← e, coeff_tX]
  have ne : (u * v).coeff 8 ∉ Ev a b := fun m => phi_notMem₁ h2 h3 ha hb (e8 ▸ add_mem m (k w hw).2.1)
  replace hp := hp.resolve_left fun h0 => ne (by rw [h0, coeff_zero]; exact zero_mem _)
  have d : (u * v).natDegree = 8 := by
    by_contra hd
    exact ne (by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _)
  have := natDegree_mul_le (p := u₀) (q := v₀)
  wlog le : v.natDegree ≤ u.natDegree generalizing u v
  · rw [mul_comm u] at e d8 e8 ne d hp
    exact this hv hu e d8 e8 ne ⟨hp.2.1, hp.1, by omega⟩ d (by omega)
  obtain ⟨mv, dv⟩ := ((k v hv).2.2.2 big).resolve_right fun h => by omega
  rcases (k u hu).2.2.2 big with ⟨mu, du⟩ | ⟨du, c, eu⟩
  · exact ne (by rw [coeff_eight du dv]; exact mul_mem (Mid.ev mu) (Mid.ev mv))
  · have w8 : w.natDegree < 8 := by rcases (k w hw).2.2.2 big with h | h <;> omega
    rw [coeff_eq_zero_of_natDegree_lt w8, add_zero, ← lc_eq d, leadingCoeff_mul, eu] at e8
    exact phi_ne_three h2 h3 ha hb hu₀ hv₀ mv du₀ dv₀ hp.2.1 (by omega) (by omega) e8

/-- What it says of the first two products that a third gives `X'`: the deep case. -/
theorem Deep.of_tX {W : Submodule K Pl} {p q : Pl} (hW : Deep W p q) {u v w : Pl} (hu : u ∈ W) (hv : v ∈ W)
    (hw : w ∈ W) (hp : Proper u v) (e : tX = u * v + w) : p.natDegree ≤ 6 ∧
      (n ∣ p.leadingCoeff ∧ (p.natDegree = 6 → ∃ c : K, p.leadingCoeff = ι c * f)) ∧ (q.natDegree = 8 → ∃ c : K, q.leadingCoeff = ι c * (x * f)) := by
  have d8 : (u * v + w).natDegree = 8 := e ▸ natDegree_tX
  have c8 : ∀ {s t : Pl}, tX = s + t → φ = s.coeff 8 + t.coeff 8 := fun h => by rw [← coeff_add, ← h, coeff_tX]
  have no := phi_notMem₁ h2 h3 ha hb (a := a) (b := b)
  have p5 := hW.five
  have p8 := (quad hW.sq).deg
  have lt := hW.lt
  rcases Nat.lt_or_ge 8 (u * v).natDegree with hlt | hle
  · obtain ⟨q8, A, hA, B, hB, e'⟩ := hW.cancel_top hu hv hw hp (by omega) (by omega)
    have k := c8 (e.trans e')
    have dA : (p * A).natDegree ≤ 8 := le_of_add (quad hB).deg (by rw [add_comm, ← e']; omega)
    have ne : (p * A).coeff 8 ∉ Ev a b := fun m => no (k ▸ add_mem m (ev_eight hB))
    have d : (p * A).natDegree = 8 := by
      by_contra hd
      exact ne (by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _)
    have p0 : p * A ≠ 0 := fun h0 => by simp [h0] at d
    rw [← lc_eq d, leadingCoeff_mul] at ne
    rw [natDegree_mul (left_ne_zero_of_mul p0) (right_ne_zero_of_mul p0)] at d
    obtain ⟨h₁, h₂, -⟩ := (hW.eight hA d).resolve_left ne
    exact ⟨h₁, h₂, fun h => by omega⟩
  have dw := le_of_add (w := w) hle d8.le
  have pure : ¬Pure a b 8 ((u * v + w).coeff 8) := fun h => one_ne_zero (not_pure_phi h2 h3 ha hb hΔ (c := 1) (k := 0)
    (by rw [← e, coeff_tX] at h; simpa using h))
  have low : ∀ {y : Pl}, y ∈ W → y.natDegree < p.natDegree → y ∈ Low a b := fun hy hd => by
    rcases hW.kinds hy with ⟨-, d | d⟩ | d
    exacts [d, by omega, by omega]
  have n8 : p.natDegree ≠ 8 := fun h8 => by
    obtain ⟨α, r, hr, rfl⟩ := ((hW.kinds hw).resolve_right fun d => by omega).1
    have m₁ : u * v ∈ Low a b * Low a b := by
      rcases hp with h0 | hp
      · rw [h0]; exact zero_mem _
      · exact Submodule.mul_mem_mul (low hu (by omega)) (low hv (by omega))
    exact no (c8 e ▸ add_mem (ev_eight m₁) (ev_eight (add_mem (Submodule.smul_mem _ α hW.sq) (Low.sq hr))))
  obtain ⟨mu, mv⟩ : u ∈ Low a b ∧ v ∈ Low a b := by
    by_contra hn
    exact pure (hW.pure_coeff h2 h3 hu hv hw hp (by omega) (fun mu mv => absurd ⟨mu, mv⟩ hn) hle dw)
  have ne : w.coeff 8 ∉ Ev a b := fun m => no (c8 e ▸ add_mem (ev_eight (Submodule.mul_mem_mul mu mv)) m)
  have w8 : w.natDegree = 8 := by
    by_contra hd
    exact ne (by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _)
  obtain ⟨dq, β, eβ⟩ := (hW.kinds hw).resolve_left (by
    rintro ⟨-, m | m⟩
    · have := m.1; omega
    · omega)
  rcases hW.top with ⟨m, hm, c, eq, dm⟩ | ⟨-, -, dm⟩
  · obtain ⟨h₁, h₂, k, ek⟩ := (hW.eight hm (by omega)).resolve_left fun mm => ne (by
      rw [← lc_eq w8, eβ, eq, mul_assoc]; exact mul_mem (ι_mem _) (mul_mem (ι_mem _) mm))
    exact ⟨h₁, h₂, fun _ => ⟨c * k, by rw [eq, mul_assoc, ek, map_mul, mul_assoc]⟩⟩
  · omega

/-- The flat case. -/
theorem Flat.of_tX {W : Submodule K Pl} (hW : Flat W) {u v w : Pl} (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W)
    (hp : Proper u v) (e : tX = u * v + w) : ∃ A B D : K,
      (∀ y ∈ W, ∃ β : K, y.coeff 8 = ι β * (ι A * l ^ 2 + ι B * l * n + ι D * f)) ∧ ¬(A = 0 ∧ B = 0) := by
  have k : φ = (u * v).coeff 8 + w.coeff 8 := by rw [← coeff_add, ← e, coeff_tX]
  have d8 : (u * v).natDegree ≤ 8 := le_of_add (quad (hW.sq w hw)).deg (by rw [add_comm, ← e]; exact natDegree_tX.le)
  have ne : (u * v).coeff 8 ∉ Ev a b := fun m => phi_notMem₁ h2 h3 ha hb (k ▸ add_mem m (ev_eight (hW.sq w hw)))
  replace hp := hp.resolve_left fun h0 => ne (by rw [h0, coeff_zero]; exact zero_mem _)
  have d : (u * v).natDegree = 8 := by
    by_contra hd
    exact ne (by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _)
  wlog le : v.natDegree ≤ u.natDegree generalizing u v
  · rw [mul_comm u] at e k d8 ne d hp
    exact this hv hu e k d8 ne ⟨hp.2.1, hp.1, by omega⟩ d (by omega)
  have su := hW.sq u hu
  have mv := mid_of_mem h2 h3 (hW.sq v hv)
  have u5 : 5 ≤ u.natDegree := by
    by_contra h5
    exact ne (by rw [coeff_eight (by omega) (by omega)]; exact mul_mem (Mid.ev (mid_of_mem h2 h3 su)) (Mid.ev mv))
  rw [← lc_eq d, leadingCoeff_mul] at k ne
  obtain ⟨f₁, hf₁, g₁, hg₁, f₂, hf₂, g₂, hg₂, mem⟩ := hW
  obtain ⟨α, β, r, hr, el⟩ := mem u hu
  wlog hα : α ≠ 0 generalizing f₁ g₁ f₂ g₂ α β
  · refine this f₂ hf₂ g₂ hg₂ f₁ hf₁ g₁ hg₁ (fun y hy => ?_) β α (by rw [el]; abel) fun hβ => ?_
    · obtain ⟨α', β', r', hr', rfl⟩ := mem y hy
      exact ⟨β', α', r', hr', by abel⟩
    · rw [not_not.1 hα, hβ, zero_smul, zero_smul, zero_add, zero_add] at el
      have := hr.1
      rw [← el] at this
      omega
  have l8 : ∀ {r : Pl}, r ∈ Low a b → r.coeff 8 = 0 := fun h =>
    coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (by norm_num))
  have rel : (f₁ * g₁).coeff 8 = (-(α⁻¹ * β)) • (f₂ * g₂).coeff 8 := by
    have := congrArg (·.coeff 8) el
    simp only [coeff_eq_zero_of_natDegree_lt (show u.natDegree < 8 by omega), coeff_add, coeff_smul, l8 hr,
      add_zero] at this
    rw [neg_smul, mul_smul, eq_neg_of_add_eq_zero_right this.symm, smul_neg, neg_neg, inv_smul_smul₀ hα]
  obtain ⟨A, B, D, e₂⟩ := (quad (Submodule.mul_mem_mul hf₂ hg₂)).eight
  rw [fnN_sq'] at e₂
  have all : ∀ y ∈ W, ∃ β' : K, y.coeff 8 = ι β' * (ι A * l ^ 2 + ι B * l * n + ι D * f) := fun y hy => by
    obtain ⟨α', β', r', hr', rfl⟩ := mem y hy
    exact ⟨α' * -(α⁻¹ * β) + β', by
      simp only [coeff_add, coeff_smul, l8 hr', rel, e₂, Algebra.smul_def (A := Fn a b), map_add, map_mul, map_neg]
      ring⟩
  refine ⟨A, B, D, all, ?_⟩
  rintro ⟨rfl, rfl⟩
  obtain ⟨β', eβ⟩ := all w hw
  rw [eβ, show ι β' * (ι 0 * l ^ 2 + ι 0 * l * n + ι D * f) = ι (β' * D) * f by simp [mul_assoc]] at k
  rcases (by omega : u.natDegree = 5 ∧ v.natDegree = 3 ∨ u.natDegree = 6 ∧ v.natDegree = 2 ∨
    u.natDegree = 7 ∧ v.natDegree = 1) with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rw [lc_eq a₁, lc_eq a₂] at k ne
  · obtain ⟨s1, s2, s3, e₁⟩ := (quad su).five
    obtain ⟨β, μ, e₃⟩ := mv.2.1
    exact one_ne_zero (phi_53 h2 h3 ha hb (a := a) (b := b) (k := β' * D) (s1 := s1) (s2 := s2) (s3 := s3) (be := β)
      (m := μ) (by rw [map_one, one_mul, k, e₁, e₃]))
  · obtain ⟨s1, s2, s3, e₁⟩ := (quad su).six
    obtain ⟨p, q, e₃, -⟩ := of_pole_le_two (mv.1 2)
    exact one_ne_zero (phi_62 h2 h3 ha hb hΔ (k := β' * D) (s1 := s1) (s2 := s2) (s3 := s3) (p := p) (q := q)
      (by rw [map_one, one_mul, k, e₁, e₃]))
  · obtain ⟨c, e₃⟩ := InCone.const mv.1 (i := 1) le_rfl
    exact ne (e₃ ▸ mul_mem (ev_seven su).1 (ι_mem c))

/-- The values known after `X'`. -/
theorem with_tX {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Low a b) 2 W) {y : Pl}
    (hy : y ∈ W ⊔ Submodule.span K {tX}) : ∃ s : K, ∃ v ∈ W, y.coeff 8 = ι s * φ + v.coeff 8 ∧
      (8 < v.natDegree ∧ y.natDegree = v.natDegree ∧ y.leadingCoeff = v.leadingCoeff ∨
        v.natDegree ≤ 8 ∧ (y.natDegree = 8 ∨ y = v)) := by
  obtain ⟨s, v, hv, rfl⟩ := (mem_step (K := K) (A := Pl)).1 hy
  have ds := (natDegree_smul_le s tX).trans natDegree_tX.le
  have c8 : (s • tX + v).coeff 8 = ι s * φ + v.coeff 8 := by rw [coeff_add, coeff_smul', coeff_tX]
  refine ⟨s, v, hv, c8, ?_⟩
  rcases Nat.lt_or_ge 8 v.natDegree with lt | le
  · obtain ⟨d, e⟩ := top_add (u := v) (v := s • tX) (by omega)
    rw [add_comm]
    exact .inl ⟨lt, d, e⟩
  refine .inr ⟨le, ?_⟩
  have d := natDegree_add_le (s • tX) v
  by_cases hs : s = 0
  · exact .inr (by rw [hs, zero_smul, zero_add])
  · left
    by_contra hd
    rw [coeff_eq_zero_of_natDegree_lt (by omega)] at c8
    exact neg_ne_zero.2 hs (eight_ne h2 h3 ha hb hΔ h hv le (by rw [map_neg]; linear_combination -c8))

/-- After `X'` as the third value, a fourth product gives neither `N'` nor `L'` as a top form. -/
theorem not_high_four {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Low a b) 2 W) {u₃ v₃ u v F : Pl}
    (hu₃ : u₃ ∈ W) (hv₃ : v₃ ∈ W) (hX : tX ∈ W ⊔ Submodule.span K {u₃ * v₃}) (cX : InCone tX)
    (hu : u ∈ W ⊔ Submodule.span K {tX}) (hv : v ∈ W ⊔ Submodule.span K {tX})
    (hF : F ∈ W ⊔ Submodule.span K {tX} ⊔ Submodule.span K {u * v}) : ¬High a b F := fun hi => by
  have im : ∀ y ∈ W ⊔ Submodule.span K {tX}, InCone y := fun y hy => by
    obtain ⟨s, v, hv, rfl⟩ := (mem_step (K := K) (A := Pl)).1 hy
    exact (InCone.smul' cX s).add (reach_cone h2 h3 h v hv)
  obtain ⟨u₃, hu₃, v₃, hv₃, w₃, hw₃, e₃, hp₃⟩ := step_form (reach_cone h2 h3 h) hu₃ hv₃ hX
  obtain ⟨u, hu, v, hv, w, hw, rfl, hp⟩ := step_form im hu hv hF
  clear hF
  wlog le : v.natDegree ≤ u.natDegree generalizing u v
  · rw [mul_comm u] at hi
    exact this v hv u hu (hp.imp (mul_comm u v ▸ ·) fun h => ⟨h.2.1, h.1, by rw [mul_comm v]; omega⟩) hi (by omega)
  have d := hi.le
  obtain ⟨s₁, u', hu', e₁, k₁⟩ := with_tX h2 h3 ha hb hΔ h hu
  obtain ⟨s₂, v', hv', e₂, k₂⟩ := with_tX h2 h3 ha hb hΔ h hv
  obtain ⟨s₃, w', hw', -, k₃⟩ := with_tX h2 h3 ha hb hΔ h hw
  rcases three_kinds h2 h3 h with hW | hW | ⟨p, q, hW⟩
  · have four := hW.of_tX h2 h3 ha hb hu₃ hv₃ hw₃ hp₃ e₃
    have := four u' hu'
    have := four v' hv'
    have := four w' hw'
    obtain ⟨-, -, s, e⟩ := top_of_lt (w := w) (by rcases k₃ with k | ⟨-, k | rfl⟩ <;> omega) hp
    have du : u.natDegree = 8 := by
      rcases k₁ with k | ⟨-, k | rfl⟩ <;> rcases k₂ with k' | ⟨-, k' | rfl⟩ <;> omega
    rw [coeff_eq_zero_of_natDegree_lt (by omega : u'.natDegree < 8), add_zero, ← lc_eq du] at e₁
    rcases hi with ⟨d', c, hc, e'⟩ | ⟨d', c, hc, e'⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : v'.natDegree < 8), add_zero,
        ← lc_eq (by omega : v.natDegree = 8)] at e₂
      exact hc (lam_ne_phi_sq h2 h3 ha hb (rho := s₁ * s₂) (by rw [← e', ← e, e₁, e₂, map_mul]; ring)).1
    · exact hc (nu_ne_phi_mul h2 h3 ha hb (r := ι s₁ * v.leadingCoeff) (by rw [← e', ← e, e₁]; ring))
  · have := (quad (hW.sq u' hu')).deg
    have := (quad (hW.sq v' hv')).deg
    have := (quad (hW.sq w' hw')).deg
    obtain ⟨-, -, s, e⟩ := top_of_lt (w := w) (by rcases k₃ with k | ⟨-, k | rfl⟩ <;> omega) hp
    have du : u.natDegree ≤ 8 := by rcases k₁ with k | ⟨-, k | rfl⟩ <;> omega
    rcases hi with ⟨d', c, hc, e'⟩ | ⟨d', c, hc, e'⟩
    · obtain ⟨A, B, D, all, no⟩ := hW.of_tX h2 h3 ha hb hΔ hu₃ hv₃ hw₃ hp₃ e₃
      obtain ⟨β₁, f₁⟩ := all u' hu'
      obtain ⟨β₂, f₂⟩ := all v' hv'
      exact no (lam_88' h2 h3 ha hb hΔ hc (by
        rw [← e', ← e, lc_eq (by omega : u.natDegree = 8), lc_eq (by omega : v.natDegree = 8), e₁, e₂, f₁, f₂]))
    · obtain rfl : v = v' := by rcases k₂ with k | ⟨-, k | k⟩; exacts [by omega, by omega, k]
      by_cases u8 : u.natDegree = 8
      · obtain ⟨A, B, D, f₁⟩ := (quad (hW.sq u' hu')).eight
        obtain ⟨u0, u2, m, f₂⟩ := (mid_of_mem h2 h3 (hW.sq v hv')).2.2
        exact hc (nu_84 h2 h3 ha hb (by
          rw [← e', ← e, lc_eq u8, lc_eq (by omega : v.natDegree = 4), e₁, f₁, f₂, fnN_sq']))
      · obtain rfl : u = u' := by rcases k₁ with k | ⟨-, k | k⟩; exacts [by omega, by omega, k]
        exact hc (flat_nu h2 h3 ha hb hΔ (hW.sq u hu') (hW.sq v hv') (by omega) (e.trans e'))
  · obtain ⟨p6, ⟨np, fp⟩, q8⟩ := hW.of_tX h2 h3 ha hb hΔ hu₃ hv₃ hw₃ hp₃ e₃
    have p5 := hW.five
    have q12 : q.natDegree ≤ 12 := by
      rcases hW.top with ⟨m, hm, -, -, d⟩ | ⟨-, -, d⟩
      · have := hm.1; omega
      · omega
    have nq : n ∣ q.leadingCoeff := by
      rcases hW.top with ⟨m, -, c, e, -⟩ | ⟨c, e, -⟩ <;> exact e ▸ (np.mul_left _).mul_right _
    -- a value of another weight than eight has the top form of an older value
    have old : ∀ {y y' : Pl}, y' ∈ W → (8 < y'.natDegree ∧ y.natDegree = y'.natDegree ∧ y.leadingCoeff = y'.leadingCoeff ∨
        y'.natDegree ≤ 8 ∧ (y.natDegree = 8 ∨ y = y')) → y.natDegree ≤ 12 ∧ (8 < y.natDegree → y.natDegree = q.natDegree) ∧
        (y.natDegree ≠ 8 → Pure a b y.natDegree y.leadingCoeff ∧ (5 ≤ y.natDegree → n ∣ y.leadingCoeff) ∧
          (y.natDegree ≤ 4 → y ∈ Low a b)) := fun {y y'} hy' k => by
      have t : y'.natDegree ≤ 12 ∧ (8 < y'.natDegree → y'.natDegree = q.natDegree) ∧ (5 ≤ y'.natDegree →
          n ∣ y'.leadingCoeff) ∧ (y'.natDegree ≤ 4 → y' ∈ Low a b) := by
        have := hW.lt
        rcases hW.kinds hy' with ⟨-, m | ⟨d, c, e⟩⟩ | ⟨d, c, e⟩
        · have := m.1; exact ⟨by omega, by omega, by omega, fun _ => m⟩
        · exact ⟨by omega, by omega, fun _ => e ▸ np.mul_left _, by omega⟩
        · exact ⟨by omega, fun _ => d, fun _ => e ▸ nq.mul_left _, by omega⟩
      rcases k with ⟨k, d, e⟩ | ⟨k, d | rfl⟩
      · rw [d, e]; exact ⟨t.1, t.2.1, fun _ => ⟨hW.pure h2 h3 hy', t.2.2.1, by omega⟩⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨t.1, t.2.1, fun _ => ⟨hW.pure h2 h3 hy', t.2.2.1, t.2.2.2⟩⟩
    have eight : ∀ {y' : Pl}, y' ∈ W → y'.natDegree ≤ 8 → ∃ β : K, y'.coeff 8 = ι β * (x * f) ∧
        (q.natDegree ≠ 8 → β = 0) := fun {y'} hy' k => by
      rcases k.eq_or_lt with k | k
      · rcases hW.kinds hy' with ⟨-, m | m⟩ | ⟨d, c, e⟩
        · have := m.1; omega
        · omega
        · obtain ⟨c', e'⟩ := q8 (by omega)
          exact ⟨c * c', by rw [← lc_eq k, e, e', map_mul, mul_assoc], by omega⟩
      · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt k, map_zero, zero_mul], fun _ => rfl⟩
    obtain ⟨du, bu, ou⟩ := old hu' k₁
    obtain ⟨dv, -, ov⟩ := old hv' k₂
    obtain ⟨dw, bw, ow⟩ := old hw' k₃
    rcases Nat.lt_or_ge w.natDegree (u * v + w).natDegree with lt | ge
    · obtain ⟨-, -, s, e⟩ := top_of_lt lt hp
      by_cases n8 : u.natDegree ≠ 8 ∧ v.natDegree ≠ 8
      · exact hi.not_pure h2 h3 ha hb hΔ (by rw [← s, ← e]; exact (ou n8.1).1.mul (ov n8.2).1)
      have u8 : u.natDegree = 8 := by rcases hi with h | h <;> omega
      obtain ⟨β₁, f₁, -⟩ := eight hu' (by rcases k₁ with k | k <;> omega)
      rcases hi with ⟨d', c, hc, e'⟩ | ⟨d', c, hc, e'⟩
      · obtain ⟨β₂, f₂, -⟩ := eight hv' (by rcases k₂ with k | k <;> omega)
        exact hc (lam_88 h2 h3 ha hb hΔ (by
          rw [← e', ← e, lc_eq u8, lc_eq (by omega : v.natDegree = 8), e₁, e₂, f₁, f₂]))
      · obtain ⟨-, -, -, -, -, c4, c5, -, -, -, -, f₂⟩ := (ov (by omega)).2.2 (by omega)
        exact hc (nu_84' h2 h3 ha hb (al := s₁) (be := β₁) (s1 := c4) (s2 := c5) (by
          rw [← e', ← e, lc_eq u8, lc_eq (by omega : v.natDegree = 4), e₁, f₁, f₂]; ring))
    obtain ⟨d', c, hc, e'⟩ := hi.resolve_left fun h => by omega
    have w12 : w.natDegree = 12 := by omega
    have le' : (u * v).natDegree ≤ 12 := le_of_add dw (by rw [add_comm]; omega)
    rw [lc_eq d', coeff_add, ← lc_eq w12] at e'
    have nw := (ow (by omega)).2.1 (by omega)
    rcases le'.eq_or_lt with z | z
    swap
    · rw [coeff_eq_zero_of_natDegree_lt z, zero_add] at e'
      exact hc (not_n_dvd_nu h2 hΔ (e' ▸ nw))
    replace hp := hp.resolve_left fun h0 => by simp [h0] at z
    rw [← lc_eq z, leadingCoeff_mul] at e'
    by_cases u8 : u.natDegree = 8
    swap
    · exact hc (not_n_dvd_nu h2 hΔ (e' ▸ dvd_add (((ou u8).2.1 (by omega)).mul_right _) nw))
    obtain ⟨β₁, f₁, z₁⟩ := eight hu' (by rcases k₁ with k | k <;> omega)
    obtain ⟨-, -, -, -, -, c4, c5, -, -, -, -, f₂⟩ := (ov (by omega)).2.2 (by omega)
    obtain ⟨κ, eκ⟩ : ∃ κ : K, w.leadingCoeff = ι κ * f ^ 2 := by
      obtain ⟨k, dw', ew'⟩ := k₃.resolve_right (by rintro ⟨k, k' | rfl⟩ <;> omega)
      obtain ⟨-, β, eβ⟩ := (hW.kinds hw').resolve_left (by
        rintro ⟨-, m | m⟩
        · have := m.1; omega
        · omega)
      rcases hW.top with ⟨m, hm, -, -, d⟩ | ⟨k, e, d⟩
      · have := hm.1; omega
      · obtain ⟨c', e'⟩ := fp (by omega)
        exact ⟨β * k * c' ^ 2, by rw [ew', eβ, e, e', map_mul, map_mul, map_pow]; ring⟩
    rw [lc_eq u8, lc_eq (by omega : v.natDegree = 4), e₁, f₁, z₁ (by omega), f₂, eκ] at e'
    exact hc (nu_ne_last h2 h3 ha hb (ka := κ) (c4 := s₁ * c4) (c5 := s₁ * c5) (by
      rw [← e']; simp only [map_mul, map_zero]; ring))

omit ha hb hΔ in
theorem high_comb {α β γ : K} (h : ¬(β = 0 ∧ γ = 0)) :
    High a b (α • tX + β • (C ν * X ^ 12) + γ • (C lam * X ^ 16)) := by
  have top : ∀ {c : K} {s : Fn a b} {d : ℕ} {r : Pl}, c ≠ 0 → s ≠ 0 → r.natDegree < d →
      (r + c • (C s * X ^ d)).natDegree = d ∧ (r + c • (C s * X ^ d)).leadingCoeff = ι c * s := fun {c s d r} hc hs lt => by
    obtain ⟨d₀, e₀⟩ := top_smul hc (C s * X ^ d)
    rw [natDegree_C_mul_X_pow d _ hs] at d₀
    obtain ⟨d₁, e₁⟩ := top_add (u := c • (C s * X ^ d)) (v := r) (by omega)
    rw [add_comm, d₁, e₁, d₀, e₀, leadingCoeff_C_mul_X_pow]
    exact ⟨rfl, rfl⟩
  have d₁ := (natDegree_smul_le α tX).trans natDegree_tX.le
  by_cases hγ : γ = 0
  · have hβ : β ≠ 0 := fun hβ => h ⟨hβ, hγ⟩
    obtain ⟨d, e⟩ := top (d := 12) (r := α • tX) hβ (dN_ne_zero h2) (by omega)
    rw [hγ, zero_smul, add_zero]
    exact .inr ⟨d, β, hβ, e⟩
  · have d₂ : (β • (C ν * X ^ 12 : Pl)).natDegree ≤ 12 := (natDegree_smul_le β _).trans (natDegree_C_mul_X_pow_le ..)
    have := natDegree_add_le (α • tX) (β • (C ν * X ^ 12))
    obtain ⟨d, e⟩ := top (d := 16) (r := α • tX + β • (C ν * X ^ 12)) hγ (dL_ne_zero h3) (by omega)
    exact .inl ⟨d, γ, hγ, e⟩

theorem six_le_of_low {k : ℕ} {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Low a b) k W) (hX : tX ∈ W)
    (hN : C ν * X ^ 12 ∈ W) (hL : C lam * X ^ 16 ∈ W) : 6 ≤ k := by
  by_contra hk
  obtain ⟨W', h', le'⟩ := h.pad (j := 4 + 1) (by omega)
  obtain ⟨W₄, h₄, r₄⟩ := h'.split
  have cX := reach_cone h2 h3 h _ hX
  obtain ⟨W₃, u, v, h₃, hu, hv, rfl⟩ := h₄.succ_inv
  obtain ⟨W₂, u₃, v₃, h₂, hu₃, hv₃, rfl⟩ := h₃.succ_inv
  obtain ⟨c, hc, m₃⟩ := ((Reach.base.step hu hv).trans r₄).reachSum.exists_relation (m := 3) (by omega)
    ![tX, C ν * X ^ 12, C lam * X ^ 16] fun i => by fin_cases i; exacts [le' hX, le' hN, le' hL]
  obtain ⟨d, hd, m₄⟩ := r₄.reachSum.exists_relation (m := 2) (by omega) ![C ν * X ^ 12, C lam * X ^ 16]
    fun i => by fin_cases i; exacts [le' hN, le' hL]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at m₃ m₄
  have z : c 1 = 0 ∧ c 2 = 0 := by
    by_contra hn
    exact not_high_three h2 h3 ha hb hΔ h₂ hu₃ hv₃ m₃ (high_comb h2 h3 hn)
  have c0 : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i; exacts [h0, z.1, z.2])
  rw [z.1, z.2, zero_smul, zero_smul, add_zero, add_zero, Submodule.smul_mem_iff _ c0] at m₃
  have le := step_le (K := K) (R := Pl) m₃ (tX_notMem h2 h3 ha hb hΔ h₂)
  refine not_high_four h2 h3 ha hb hΔ h₂ hu₃ hv₃ m₃ cX (le hu) (le hv) (sup_le_sup_right le _ m₄) ?_
  simpa using high_comb h2 h3 (a := a) (b := b) (α := 0) (β := d 0) (γ := d 1)
    fun h0 => hd (by ext i; fin_cases i; exacts [h0.1, h0.2])

theorem seven_le_const {k : ℕ} {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (curveInputs a b) k W) (hX : tX ∈ W)
    (hN : C ν * X ^ 12 ∈ W) (hL : C lam * X ^ 16 ∈ W) (hZ : C n * X ^ 4 ∈ W) : 7 ≤ k := by
  obtain ⟨j, V, rfl, hV, le⟩ := Reach.first (K := K) (A := Pl) (V₁ := Low a b) h (fun g hg => isLow_inputs n g hg) hZ
    (fun h₀ => by
      obtain ⟨-, -, -, -, -, c, _, -, -, -, -, e⟩ := isLow_inputs 0 _ h₀
      have := (indep_six h2 h3 ha hb (s1 := 0) (s2 := 0) (s3 := -c) (s4 := 0) (s5 := 1) (by
        simp only [coeff_C_mul_X_pow, if_true] at e
        simp only [map_zero, map_neg, map_one]
        linear_combination e)).2.2.2.2
      exact one_ne_zero this)
    ⟨natDegree_C_mul_X_pow_le _ _, 0, 0, 0, 0, 0, 1, by simp⟩
  exact Nat.succ_le_succ (six_le_of_low h2 h3 ha hb hΔ hV (le hX) (le hN) (le hL))

end NistP.LowerBound.OnCurve
