import NistP.Formulas.LowerBound.Graded

/-!
# Five multiplications for `X', N'` and six for `X', N', L'`, at any polynomial scale

Programs in the three variables `X, N, L`. The targets are `u² X', u³ N', u⁴ L'` for a polynomial
`u ≠ 0`: the same point over a denominator `u` times as large.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

local notation "x" => (X 0 : A _)
local notation "n" => (X 1 : A _)
local notation "l" => (X 2 : A _)
local notation "T" => (Polynomial.X : Polynomial (A _))
local notation "κ" => Polynomial.C

/-- A linear combination of the three scaled targets. -/
noncomputable def comb (u : A K) (γ α β : K) : A K :=
  γ • (u ^ 2 * dblX x n l) + α • (u ^ 3 * dblN x n l) + β • (u ^ 4 * dblL x n l)

theorem comb_sub (u : A K) (s t γ α β γ' α' β' : K) :
    t • comb u γ α β - s • comb u γ' α' β'
      = comb u (t * γ - s * γ') (t * α - s * α') (t * β - s * β') := by
  simp only [comb, smul_eq_C_mul, map_sub, map_mul]; ring

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

theorem natDegree_targets : (gr (dblX x n l : A K)).natDegree = 3 ∧
    (gr (dblN x n l : A K)).natDegree = 4 ∧ (gr (dblL x n l : A K)).natDegree = 6 := by
  have ne : ∀ {p : A K} (a b c : K), ev a b c p ≠ 0 → p ≠ 0 := fun a b c h h0 =>
    h (by rw [h0, map_zero])
  refine ⟨?_, ?_, ?_⟩
  · have : (-2 * n ^ 2 * x : A K) ≠ 0 := ne 1 1 0 (by simpa [ev_x, ev_n, map_ofNat] using h2)
    rw [gr_dblX]; generalize (-2 * n ^ 2 * x : A K) = p at this ⊢; compute_degree!
  · have : (n ^ 2 * (n ^ 2 - 6 * l * x) : A K) ≠ 0 := ne 0 1 0 (by simp [ev_x, ev_n])
    rw [gr_dblN]; generalize (n ^ 2 * (n ^ 2 - 6 * l * x) : A K) = p at this ⊢; compute_degree!
  · have : (9 * n ^ 4 * x ^ 2 : A K) ≠ 0 := ne 1 1 0 (by
      have : (9 : K) ≠ 0 := fun h => mul_ne_zero h3 h3 (by linear_combination h)
      simpa [ev_x, ev_n, map_ofNat] using this)
    rw [gr_dblL]; generalize (9 * n ^ 4 * x ^ 2 : A K) = p at this ⊢; compute_degree!

/-- For a scale that is not constant, three multiplications give no combination of the targets. -/
theorem three_of_nonconstant {u : A K} (hd : 1 ≤ (gr u).natDegree) {V : Submodule K (A K)}
    (h : Reach (inputs K (Fin 3)) 3 V) {γ α β : K} (hm : comb u γ α β ∈ V) :
    γ = 0 ∧ α = 0 ∧ β = 0 := by
  obtain ⟨V₂, f, g, h₂, hf, hg, rfl⟩ := h.succ_inv
  obtain ⟨S, hS⟩ := exists_shape h₂
  have shape : ∀ y ∈ V₂ ⊔ Submodule.span K {f * g}, ∃ a b w : El K, a.ν = 0 ∧ b.ν = 0 ∧
      a.poly S * b.poly S + w.poly S = gr y := fun y hy => by
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
    obtain ⟨a, na, ha⟩ := hS _ (V₂.smul_mem c hf)
    obtain ⟨b, nb, hb⟩ := hS _ hg
    obtain ⟨w, -, hw⟩ := hS _ hv
    exact ⟨a, b, w, na, nb, by rw [← ha, ← hb, ← hw, ← map_mul, ← map_add, smul_mul_assoc]⟩
  have deg : ∀ y ∈ V₂ ⊔ Submodule.span K {f * g}, (gr y).natDegree ≤ 8 ∧ (gr y).natDegree ≠ 7 :=
    fun y hy => by
      obtain ⟨a, b, w, na, nb, e⟩ := shape y hy
      obtain ⟨hle, e8, e7, -⟩ := coeff_mul_add S a b w e
      refine ⟨hle, fun h7 => ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at e8
      rw [deg_seven S a b na nb e8, ← h7, Polynomial.coeff_natDegree, eq_comm,
        Polynomial.leadingCoeff_eq_zero] at e7
      rw [e7] at h7
      simp at h7
  obtain ⟨dX, dN, dL⟩ := natDegree_targets h2 h3 (K := K)
  have hU : gr u ≠ 0 := fun h0 => by simp [h0] at hd
  have term : ∀ (c : K) (k m : ℕ) (p : A K), (gr p).natDegree = m + 1 →
      (gr (c • (u ^ k * p))).natDegree ≤ k * (gr u).natDegree + (m + 1) ∧
      (c ≠ 0 → (gr (c • (u ^ k * p))).natDegree = k * (gr u).natDegree + (m + 1)) := by
    intro c k m p hp
    have hp0 : gr p ≠ 0 := fun h0 => by simp [h0] at hp
    have e : (gr u ^ k * gr p).natDegree = k * (gr u).natDegree + (m + 1) := by
      rw [Polynomial.natDegree_mul (pow_ne_zero k hU) hp0, Polynomial.natDegree_pow, hp]
    rw [gr_smul, map_mul, map_pow]
    exact ⟨e ▸ Polynomial.natDegree_C_mul_le _ _,
      fun hc => by rw [Polynomial.natDegree_C_mul (C_ne_zero.2 hc), e]⟩
  obtain ⟨l₁, e₁⟩ := term γ 2 2 _ dX
  obtain ⟨l₂, e₂⟩ := term α 3 3 _ dN
  obtain ⟨-, e₃⟩ := term β 4 5 _ dL
  obtain ⟨d8, d7⟩ := deg _ hm
  have hβ : β = 0 := by
    by_contra hβ
    rw [comb, map_add, Polynomial.natDegree_add_eq_right_of_natDegree_lt, e₃ hβ] at d8
    · omega
    · rw [e₃ hβ, map_add]
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
  subst hβ
  have hα : α = 0 := by
    by_contra hα
    rw [comb, zero_smul, add_zero, map_add, Polynomial.natDegree_add_eq_right_of_natDegree_lt
      (by rw [e₂ hα]; omega), e₂ hα] at d8 d7
    omega
  subst hα
  refine ⟨?_, rfl, rfl⟩
  by_contra hγ
  rw [comb, zero_smul, zero_smul, add_zero, add_zero] at d8 d7 hm
  rw [e₁ hγ] at d8 d7
  have hd1 : (gr u).natDegree = 1 := by omega
  obtain ⟨⟨u₀, hu₀⟩, hu₁⟩ := gr_low u
  have hU1 : (gr u).coeff 1 ≠ 0 := by
    rw [← hd1, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.2 hU
  have eU := Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le
  rw [hu₀] at eU
  generalize (gr u).coeff 1 = u₁ at hu₁ hU1 eU
  obtain ⟨a, b, w, na, nb, e⟩ := shape _ ((Submodule.smul_mem_iff _ hγ).1 hm)
  have et : gr (u ^ 2 * dblX x n l) = κ (C u₀ ^ 2 * l ^ 2) * T ^ 2
      + κ (2 * C u₀ * u₁ * l ^ 2 - 2 * C u₀ ^ 2 * n ^ 2 * x) * T ^ 3
      + κ (u₁ ^ 2 * l ^ 2 - 4 * C u₀ * u₁ * n ^ 2 * x) * T ^ 4
      + κ (-2 * u₁ ^ 2 * n ^ 2 * x) * T ^ 5 := by
    rw [map_mul, map_pow, eU, gr_dblX]
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  rw [et] at e
  obtain ⟨-, e8, -, e6, e5, e4, -⟩ := coeff_mul_add S a b w e
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] at e8 e6 e5 e4
  norm_num at e8 e6 e5 e4
  exact no_scaled h2 S a b w na nb (u₀ := u₀) hu₁ hU1 (mul_eq_zero.2 e8) e6
    (by linear_combination e5) e4

/-- Four multiplications give at most one combination of the three targets, up to a constant factor. -/
theorem four {u : A K} (hu : u ≠ 0) {V : Submodule K (A K)} (h : Reach (inputs K (Fin 3)) 4 V)
    {γ α β γ' α' β' : K} (hm : comb u γ α β ∈ V) (hm' : comb u γ' α' β' ∈ V) :
    α * β' = α' * β ∧ α * γ' = α' * γ ∧ β * γ' = β' * γ := by
  obtain ⟨V₃, f, g, h₃, hf, hg, rfl⟩ := h.succ_inv
  -- in three multiplications only multiples of the first target; if it is there, nothing more in four
  have three : ∀ {γ α β : K}, comb u γ α β ∈ V₃ → α = 0 ∧ β = 0 ∧ (γ ≠ 0 →
      ∀ {γ α β : K}, comb u γ α β ∈ V₃ ⊔ Submodule.span K {f * g} → α = 0 ∧ β = 0) := by
    intro γ α β hm
    rcases Nat.eq_zero_or_pos (gr u).natDegree with hd | hd
    · obtain ⟨⟨c, hc⟩, -⟩ := gr_low u
      have huc : u = C c := by
        rw [← eval_one_gr u, Polynomial.eq_C_of_natDegree_eq_zero hd, hc, Polynomial.eval_C]
      have hc0 : c ≠ 0 := fun h0 => hu (by rw [huc, h0, map_zero])
      have ec : ∀ γ α β : K, comb u γ α β = (γ * c ^ 2) • dblX x n l + (α * c ^ 3) • dblN x n l
          + (β * c ^ 4) • dblL x n l := fun γ α β => by
        simp only [comb, huc, smul_eq_C_mul, map_mul, map_pow]; ring
      have fin : ∀ {α β : K}, α * c ^ 3 = 0 ∧ β * c ^ 4 = 0 → α = 0 ∧ β = 0 := fun h =>
        ⟨(mul_eq_zero.1 h.1).resolve_right (pow_ne_zero _ hc0),
          (mul_eq_zero.1 h.2).resolve_right (pow_ne_zero _ hc0)⟩
      obtain ⟨V₂, f₂, g₂, h₂, hf₂, hg₂, rfl⟩ := h₃.succ_inv
      obtain ⟨s, v, hv, e⟩ := mem_step.1 hm
      have le : V₂ ≤ V₂ ⊔ Submodule.span K {(dblX x n l : A K)} := le_sup_left
      obtain ⟨rfl, rfl⟩ := fin (not_N_L h2 h3 h₂ (le hf₂) (le hg₂) (le hv) ((ec _ _ _).symm.trans e))
      refine ⟨rfl, rfl, fun hγ γ' α' β' hm' => ?_⟩
      rw [ec, zero_mul, zero_mul, zero_smul, zero_smul, add_zero, add_zero] at e
      have hγc := mul_ne_zero hγ (pow_ne_zero 2 hc0)
      have hs : s ≠ 0 := by
        rintro rfl
        rw [zero_smul, zero_add] at e
        exact not_X h2 h₂ ((V₂.smul_mem_iff hγc).1 (e ▸ hv))
      have le₃ : V₂ ⊔ Submodule.span K {f₂ * g₂} ≤ V₂ ⊔ Submodule.span K {(dblX x n l : A K)} := by
        refine sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
        refine (Submodule.smul_mem_iff _ hs).1 (mem_step.2 ⟨γ * c ^ 2, -v, V₂.neg_mem hv, ?_⟩)
        rw [e]; abel
      obtain ⟨s', v', hv', e'⟩ := mem_step.1 hm'
      exact fin (not_N_L h2 h3 h₂ (le₃ hf) (le₃ hg) (le₃ hv') ((ec _ _ _).symm.trans e'))
    · obtain ⟨h1, h2, h3⟩ := three_of_nonconstant h2 h3 hd h₃ hm
      exact ⟨h2, h3, fun h => absurd h1 h⟩
  obtain ⟨s, v, hv, e⟩ := mem_step.1 hm
  obtain ⟨t, v', hv', e'⟩ := mem_step.1 hm'
  have hd : comb u (t * γ - s * γ') (t * α - s * α') (t * β - s * β') ∈ V₃ := by
    rw [← comb_sub, e, e']
    have : t • (s • (f * g) + v) - s • (t • (f * g) + v') = t • v - s • v' := by
      simp only [smul_add, smul_smul, mul_comm t s]; abel
    rw [this]
    exact V₃.sub_mem (V₃.smul_mem _ hv) (V₃.smul_mem _ hv')
  obtain ⟨ha, hb, hc⟩ := three hd
  by_cases hγ : t * γ - s * γ' = 0
  · by_cases hs : s = 0
    · by_cases ht : t = 0
      · rw [hs, zero_smul, zero_add] at e
        rw [ht, zero_smul, zero_add] at e'
        obtain ⟨rfl, rfl, -⟩ := three (e ▸ hv)
        obtain ⟨rfl, rfl, -⟩ := three (e' ▸ hv')
        simp
      · refine ⟨mul_left_cancel₀ ht ?_, mul_left_cancel₀ ht ?_, mul_left_cancel₀ ht ?_⟩
        · linear_combination β' * ha - α' * hb
        · linear_combination γ' * ha - α' * hγ
        · linear_combination γ' * hb - β' * hγ
    · refine ⟨mul_left_cancel₀ hs ?_, mul_left_cancel₀ hs ?_, mul_left_cancel₀ hs ?_⟩
      · linear_combination β * ha - α * hb
      · linear_combination γ * ha - α * hγ
      · linear_combination γ * hb - β * hγ
  · obtain ⟨rfl, rfl⟩ := hc hγ hm
    obtain ⟨rfl, rfl⟩ := hc hγ hm'
    simp

theorem five_le {u : A K} (hu : u ≠ 0) {k : ℕ} {V : Submodule K (A K)}
    (h : Reach (inputs K (Fin 3)) k V) (hX : u ^ 2 * dblX x n l ∈ V)
    (hN : u ^ 3 * dblN x n l ∈ V) : 5 ≤ k := by
  by_contra hk
  obtain ⟨W, hW, le⟩ := h.pad (j := 4) (by omega)
  have := four h2 h3 hu hW (γ := 1) (α := 0) (β := 0) (γ' := 0) (α' := 1) (β' := 0)
    (by simpa [comb] using le hX) (by simpa [comb] using le hN)
  simp at this

theorem six_le {u : A K} (hu : u ≠ 0) {k : ℕ} {V : Submodule K (A K)}
    (h : Reach (inputs K (Fin 3)) k V) (hX : u ^ 2 * dblX x n l ∈ V)
    (hN : u ^ 3 * dblN x n l ∈ V) (hL : u ^ 4 * dblL x n l ∈ V) : 6 ≤ k := by
  by_contra hk
  obtain ⟨W, hW, le⟩ := h.pad (j := 5) (by omega)
  obtain ⟨V₄, f, g, h₄, -, -, rfl⟩ := hW.succ_inv
  obtain ⟨a, v₁, m₁, e₁⟩ := mem_step.1 (le hX)
  obtain ⟨b, v₂, m₂, e₂⟩ := mem_step.1 (le hN)
  obtain ⟨c, v₃, m₃, e₃⟩ := mem_step.1 (le hL)
  have mem : ∀ γ α β : K, γ * a + α * b + β * c = 0 → comb u γ α β ∈ V₄ := fun γ α β h0 => by
    have : comb u γ α β = (γ * a + α * b + β * c) • (f * g) + (γ • v₁ + α • v₂ + β • v₃) := by
      simp only [comb, e₁, e₂, e₃, smul_add, add_smul, smul_smul]; abel
    rw [this, h0, zero_smul, zero_add]
    exact V₄.add_mem (V₄.add_mem (V₄.smul_mem _ m₁) (V₄.smul_mem _ m₂)) (V₄.smul_mem _ m₃)
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have := four h2 h3 hu h₄ (mem 1 0 0 (by simp [ha])) (mem 0 1 0 (by simp [hb]))
      simp at this
    · have := four h2 h3 hu h₄ (mem 1 0 0 (by simp [ha])) (mem 0 (-c) b (by ring))
      exact hb (by linear_combination -this.2.2)
  · have := four h2 h3 hu h₄ (mem (-b) a 0 (by ring)) (mem (-c) 0 a (by ring))
    simp [ha] at this

end NistP.LowerBound
