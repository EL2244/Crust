import Sylvanite.Proof.Math.Privacy.Lemma1
/-!
# The Gaussian core of the privacy of one attempt

A noise vector ν is Gaussian on a group G. A blind β is Gaussian on the coset π β = Λ (γ ν).
The observer sees ν + A β. Under a spectral budget on A, the law of ν + A β is almost
independent of Λ, the only place where the client's secret enters.
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Matrix

/-- The blind's space B, with π : B → Φ onto and ker π = T ℤ^D, and T' = p T⁻¹. -/
structure Coset (B Φ D : Type) [AddCommGroup B] [AddCommGroup Φ] where
  T : (D → ℤ) →+ B
  T' : B →+ (D → ℤ)
  p : ℕ
  p_pos : 0 < p
  T'_T : ∀ n, T' (T n) = p • n
  T_T' : ∀ β, T (T' β) = p • β
  π : B →+ Φ
  surj : Function.Surjective π
  ker : ∀ β, π β = 0 ↔ ∃ n, T n = β

namespace Coset
variable {B Φ D : Type} [AddCommGroup B] [AddCommGroup Φ] (C : Coset B Φ D)

theorem T_inj : Function.Injective C.T := by
  intro a b h
  have := congrArg C.T' h
  rw [C.T'_T, C.T'_T] at this
  funext i
  have hi := congrFun this i
  simp only [Pi.smul_apply, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by exact_mod_cast C.p_pos.ne') hi

/-- A sum over a coset, parametrised from any point of the coset. -/
theorem tsum_coset [DecidableEq Φ] {μ : Φ} {β₀ : B} (h : C.π β₀ = μ) (f : B → ℝ≥0∞) :
    ∑' β, (if C.π β = μ then f β else 0) = ∑' n, f (C.T n + β₀) := by
  have hi : Function.Injective fun n => C.T n + β₀ := fun a b hab => C.T_inj (add_right_cancel hab)
  have hπ : ∀ n, C.π (C.T n + β₀) = μ := fun n => by
    rw [map_add, (C.ker _).2 ⟨n, rfl⟩, zero_add, h]
  rw [← hi.tsum_eq (f := fun β => if C.π β = μ then f β else 0)]
  · simp [hπ]
  · intro β hβ
    have : C.π β = μ := by by_contra hc; simp [hc] at hβ
    obtain ⟨n, hn⟩ := (C.ker (β - β₀)).1 (by rw [map_sub, this, h, sub_self])
    exact ⟨n, by simp [hn]⟩

theorem T'_shift (n : D → ℤ) (β₀ : B) (i : D) :
    (C.T' (C.T n + β₀) i : ℝ) / C.p = n i + (C.T' β₀ i : ℝ) / C.p := by
  have : (C.p : ℝ) ≠ 0 := by exact_mod_cast C.p_pos.ne'
  rw [map_add, C.T'_T]; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul]; push_cast
  field_simp

variable [Fintype D]

/-- The Gaussian weight of β. -/
noncomputable def wt (s : ℝ) (δ : D → ℝ) (β : B) : ℝ≥0∞ :=
  rho (∑ i, ((C.T' β i : ℝ) / C.p - δ i) ^ 2 / s ^ 2)

/-- The coset Gaussian of width s and centre δ on π β = μ. -/
noncomputable def gauss (s : ℝ) (δ : D → ℝ) (μ : Φ) : PMF B := cosetGauss C.T' C.p C.π s δ μ

theorem wt_shift (s : ℝ) (δ : D → ℝ) (n : D → ℤ) (β₀ : B) :
    C.wt s δ (C.T n + β₀) = rho (∑ i, (n i - (δ i - (C.T' β₀ i : ℝ) / C.p)) ^ 2 / s ^ 2) := by
  simp only [wt, T'_shift]; congr 2; funext i; ring

open Classical in
theorem gauss_apply {s : ℝ} (hs : 0 < s) (δ : D → ℝ) {μ : Φ} {β₀ : B} (h : C.π β₀ = μ) (β : B) :
    C.gauss s δ μ β =
      (if C.π β = μ then C.wt s δ β else 0) * (∑' n, C.wt s δ (C.T n + β₀))⁻¹ := by
  have e := C.tsum_coset h (C.wt s δ)
  have h0 : ∑' n, C.wt s δ (C.T n + β₀) ≠ 0 := by
    simp only [wt_shift]; exact tsum_rho_ne_zero _
  have h1 : ∑' n, C.wt s δ (C.T n + β₀) ≠ ∞ := by
    simp only [wt_shift]; exact tsum_rho_vec_ne_top (s := fun _ => s) (fun _ => hs) _
  rw [← e] at h0 h1 ⊢
  exact weighted_apply h0 h1 β

/-- The coset Gaussian is T n + β₀ with n Gaussian on ℤ^D about δ - T' β₀ / p, for any point β₀
of the coset. -/
theorem gauss_eq_map {s : ℝ} (hs : 0 < s) (δ : D → ℝ) {μ : Φ} {β₀ : B} (h : C.π β₀ = μ) :
    C.gauss s δ μ = (dGaussVec (fun _ => s) fun i => δ i - (C.T' β₀ i : ℝ) / C.p).map
      fun n => C.T n + β₀ := by
  classical
  ext β
  rw [C.gauss_apply hs δ h, PMF.map_apply]
  simp only [dGaussVec_apply (s := fun _ => s) (fun _ => hs)]
  simp only [← wt_shift]
  have := C.tsum_coset h (fun β' => if β = β' then C.wt s δ β' else 0)
  simp only [← ite_zero_mul, ENNReal.tsum_mul_right]
  rw [← this, tsum_eq_single β (fun b hb => by simp [hb.symm])]
  simp

theorem π_of_mem_support {s : ℝ} (hs : 0 < s) (δ : D → ℝ) {μ : Φ} {β : B}
    (hβ : β ∈ (C.gauss s δ μ).support) : C.π β = μ := by
  classical
  obtain ⟨β₀, h⟩ := C.surj μ
  by_contra hc
  exact hβ (by rw [C.gauss_apply hs δ h]; simp [hc])

end Coset

section core
variable {B Φ D G I Γ : Type} [AddCommGroup B] [AddCommGroup Φ] [AddCommGroup G] [AddCommGroup Γ]
  [Fintype D] [Fintype I]
  (C : Coset B Φ D) (coord : G ≃+ (I → ℤ)) (s : I → ℝ) (sβ : ℝ) (δ : D → ℝ) (γ : G →+ Γ)

/-- The client's coins: noise ν, then β on the coset Λ (γ ν). -/
noncomputable def coins (Λ : Γ → Φ) : PMF (G × B) :=
  (gaussOn coord s).bind fun ν => (C.gauss sβ δ (Λ (γ ν))).map fun β => (ν, β)

/-- What the observer sees. -/
noncomputable def view (A : B →+ G) (Λ : Γ → Φ) : PMF G :=
  (coins C coord s sβ δ γ Λ).map fun ω => ω.1 + A ω.2

/-- The spectral budget for the privacy of one attempt, on integer vectors. -/
def Budget (A : B →+ G) (η : ℝ) : Prop :=
  ∀ n : D → ℤ, sqNorm n / sβ ^ 2 + ∑ i, (coord (A (C.T n)) i : ℝ) ^ 2 / s i ^ 2 ≤ sqNorm n / η ^ 2

variable {C coord s sβ δ γ}

theorem gaussOn_eq (hs : ∀ i, 0 < s i) (x : G) :
    gaussOn coord s x = rho (∑ i, (coord x i : ℝ) ^ 2 / s i ^ 2) *
      (∑' y : I → ℤ, rho (∑ i, ((y i : ℝ) - (0 : I → ℝ) i) ^ 2 / s i ^ 2))⁻¹ := by
  rw [gaussOn_apply, dGaussVec_apply hs]
  simp

theorem view_apply (hβ : 0 < sβ) {A : B →+ G} {κ : Φ → Γ}
    (hA : ∀ β, γ (A β) = κ (C.π β)) {Λ : Γ → Φ}
    (hΛ : Function.Injective fun g => g + κ (Λ g)) {v : G} {g : Γ} (hg : g + κ (Λ g) = γ v)
    {β₀ : B} (h : C.π β₀ = Λ g) :
    view C coord s sβ δ γ A Λ v =
      (∑' n, gaussOn coord s (v - A (C.T n + β₀)) * C.wt sβ δ (C.T n + β₀)) *
        (∑' n, C.wt sβ δ (C.T n + β₀))⁻¹ := by
  classical
  have e : view C coord s sβ δ γ A Λ v =
      ∑' β, gaussOn coord s (v - A β) * C.gauss sβ δ (Λ (γ (v - A β))) β := by
    simp only [view, coins, PMF.map_bind, PMF.map_comp, PMF.bind_apply, PMF.map_apply,
      Function.comp, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun β => ?_
    rw [tsum_eq_single (v - A β)]
    · simp
    · intro ν hν
      rw [if_neg, mul_zero]
      intro hv; exact hν (by rw [hv]; simp)
  rw [e, ← C.tsum_coset h (fun β => gaussOn coord s (v - A β) * C.wt sβ δ β),
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun β => ?_
  by_cases hb : C.π β = Λ g
  · have : γ (v - A β) = g := by rw [map_sub, hA, hb, ← hg]; simp
    rw [this, C.gauss_apply hβ δ h]; simp [hb, mul_assoc]
  · have : C.gauss sβ δ (Λ (γ (v - A β))) β = 0 := by
      by_contra hc
      have h1 := C.π_of_mem_support hβ δ hc
      apply hb
      rw [h1]; congr 1
      apply hΛ
      simp only
      rw [hg, ← h1, ← hA]; simp
    rw [this]; simp [hb]

/-- The real matrix of an additive map ℤ^D → ℤ^I. -/
noncomputable def realMat [DecidableEq D] (M : (D → ℤ) →+ (I → ℤ)) : Matrix I D ℝ :=
  Matrix.of fun i j => (M (Pi.single j 1) i : ℝ)

omit [Fintype I] in
theorem realMat_mulVec [DecidableEq D] (M : (D → ℤ) →+ (I → ℤ)) (n : D → ℤ) (i : I) :
    (realMat M *ᵥ fun j => (n j : ℝ)) i = M n i := by
  have : n = ∑ j, n j • (Pi.single j 1 : D → ℤ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [this]
  simp only [map_sum, map_zsmul]
  simp [realMat, mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Pointwise form of the Gaussian core. -/
theorem view_ratio (hs : ∀ i, 0 < s i) (hβ : 0 < sβ) {η : ℝ} (hη : 0 < η) (he : eps1 η ≤ 1)
    {A : B →+ G} (hb : Budget C coord s sβ A η) {κ : Φ → Γ}
    (hA : ∀ β, γ (A β) = κ (C.π β)) {Λ Λ' : Γ → Φ}
    (hΛ : Function.Bijective fun g => g + κ (Λ g))
    (hΛ' : Function.Bijective fun g => g + κ (Λ' g)) (v : G) :
    ENNReal.ofReal ((1 - eps1 η) ^ (2 * Fintype.card D)) * view C coord s sβ δ γ A Λ v ≤
      ENNReal.ofReal ((1 + eps1 η) ^ (2 * Fintype.card D)) * view C coord s sβ δ γ A Λ' v := by
  classical
  have hp : (C.p : ℝ) ≠ 0 := by exact_mod_cast C.p_pos.ne'
  let M : (D → ℤ) →+ (I → ℤ) := coord.toAddMonoidHom.comp (A.comp C.T)
  let L0 : Matrix D D ℝ := sβ⁻¹ • (1 : Matrix D D ℝ)
  let L1 : Matrix (D ⊕ I) D ℝ :=
    Matrix.fromRows L0 (Matrix.of fun i j => -(s i)⁻¹ * realMat M i j)
  have hL0 : ∀ x j, (L0 *ᵥ x) j = x j / sβ := fun x j => by
    simp [L0, smul_mulVec, div_eq_inv_mul]
  have hL1l : ∀ x j, (L1 *ᵥ x) (.inl j) = x j / sβ := fun x j => by simp [L1, hL0]
  have hL1r : ∀ x i, (L1 *ᵥ x) (.inr i) = -((realMat M *ᵥ x) i / s i) := fun x i => by
    simp only [L1, fromRows_mulVec, Sum.elim_inr]
    simp only [mulVec, dotProduct, of_apply, div_eq_inv_mul, Finset.mul_sum, mul_assoc, neg_mul,
      Finset.sum_neg_distrib]
  have hsq : ∀ n : D → ℤ, ∑ j, ((n j : ℝ) / sβ) ^ 2 = sqNorm n / sβ ^ 2 := fun n => by
    simp only [sqNorm, div_pow, Finset.sum_div]
  obtain ⟨C0, hC0, H0⟩ := lemma1_shift hη he L0
    (fun x hx => funext fun j => by
      have := congrFun hx j
      rw [hL0] at this; simpa [hβ.ne'] using this)
    (fun n => by
      simp only [hL0, hsq]
      refine le_trans (le_add_of_nonneg_right ?_) (hb n)
      positivity) (fun j => -(δ j / sβ))
  obtain ⟨C1, hC1, H1⟩ := lemma1_shift hη he L1
    (fun x hx => funext fun j => by
      have := congrFun hx (.inl j)
      rw [hL1l] at this; simpa [hβ.ne'] using this)
    (fun n => by
      simp only [Fintype.sum_sum_type, hL1l, hL1r, realMat_mulVec, neg_sq, div_pow]
      simpa [M, sqNorm, Finset.sum_div] using hb n)
    (Sum.elim (fun j => -(δ j / sβ)) fun i => coord v i / s i)
  set Z := (∑' y : I → ℤ, rho (∑ i, ((y i : ℝ) - (0 : I → ℝ) i) ^ 2 / s i ^ 2))⁻¹ with hZ
  -- the two sums of `view_apply` are sums of the smoothing lemma
  have key : ∀ Λ : Γ → Φ, (Function.Bijective fun g => g + κ (Λ g)) → ∃ c : D → ℝ,
      view C coord s sβ δ γ A Λ v =
        Z * (∑' n : D → ℤ, rho (∑ k, ((L1 *ᵥ ((fun i => (n i : ℝ)) + c)) k +
          Sum.elim (fun j => -(δ j / sβ)) (fun i => coord v i / s i) k) ^ 2)) *
        (∑' n : D → ℤ, rho (∑ k, ((L0 *ᵥ ((fun i => (n i : ℝ)) + c)) k + -(δ k / sβ)) ^ 2))⁻¹ := by
    intro Λ hΛ
    obtain ⟨g, hg⟩ := hΛ.2 (γ v)
    obtain ⟨β₀, h⟩ := C.surj (Λ g)
    refine ⟨fun i => (C.T' β₀ i : ℝ) / C.p, ?_⟩
    have w : ∀ n : D → ℤ, C.wt sβ δ (C.T n + β₀) =
        rho (∑ k, (((n k : ℝ) + (C.T' β₀ k : ℝ) / C.p) / sβ + -(δ k / sβ)) ^ 2) := fun n => by
      rw [C.wt_shift]; congr 2; funext i; rw [← div_pow]; ring
    have m : ∀ (n : D → ℤ) i, (realMat M *ᵥ ((fun i => (n i : ℝ)) + fun i => (C.T' β₀ i : ℝ) / C.p)) i
        = coord (A (C.T n + β₀)) i := fun n i => by
      have : (fun i => (C.T' β₀ i : ℝ) / C.p) = (C.p : ℝ)⁻¹ • fun i => (C.T' β₀ i : ℝ) := by
        funext i; simp [div_eq_inv_mul]
      rw [this, mulVec_add, mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, realMat_mulVec, smul_eq_mul]
      simp [M, C.T_T', hp]
    rw [view_apply hβ hA hΛ.1 hg h, ← ENNReal.tsum_mul_left]
    congr 1
    · refine tsum_congr fun n => ?_
      rw [gaussOn_eq hs, w, Fintype.sum_sum_type, rho_add, ← hZ]
      simp only [hL1l, hL1r, m, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
      have : ∑ i, ((coord (v - A (C.T n + β₀)) i : ℤ) : ℝ) ^ 2 / s i ^ 2 =
          ∑ i, (-((coord (A (C.T n + β₀)) i : ℝ) / s i) + coord v i / s i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          rw [map_sub, Pi.sub_apply, ← div_pow]; push_cast; ring
      rw [this]; ring
    · simp only [w, hL0, Pi.add_apply]
  obtain ⟨c, hc⟩ := key Λ hΛ
  obtain ⟨c', hc'⟩ := key Λ' hΛ'
  have e0 := eps1_nonneg η
  have e1 : 0 ≤ 1 - eps1 η := by linarith
  have split : ∀ x : ℝ, 0 ≤ x → ∀ y, ENNReal.ofReal (x ^ Fintype.card D * y) =
      ENNReal.ofReal (x ^ Fintype.card D) * ENNReal.ofReal y :=
    fun x hx y => ENNReal.ofReal_mul (by positivity)
  rw [hc, hc', two_mul, pow_add, pow_add, split _ e1, split _ (by linarith)]
  have a0 := H0 c; have a1 := H1 c; have b0 := H0 c'; have b1 := H1 c'
  rw [split _ e1, split _ (by linarith)] at a0 a1 b0 b1
  generalize ENNReal.ofReal ((1 - eps1 η) ^ Fintype.card D) = lo at *
  have hi0 : ENNReal.ofReal ((1 + eps1 η) ^ Fintype.card D) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hi1 : ENNReal.ofReal ((1 + eps1 η) ^ Fintype.card D) ≠ ∞ := ENNReal.ofReal_ne_top
  generalize ENNReal.ofReal ((1 + eps1 η) ^ Fintype.card D) = hi at *
  have c0 : ENNReal.ofReal C0 ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hC0
  have c1 : ENNReal.ofReal C0 ≠ ∞ := ENNReal.ofReal_ne_top
  generalize ENNReal.ofReal C0 = x0 at *
  generalize ENNReal.ofReal C1 = x1 at *
  generalize ∑' n : D → ℤ, rho (∑ k, ((L0 *ᵥ ((fun i => (n i : ℝ)) + c)) k + _) ^ 2) = S0 at *
  generalize ∑' n : D → ℤ, rho (∑ k, ((L0 *ᵥ ((fun i => (n i : ℝ)) + c')) k + _) ^ 2) = S0' at *
  generalize ∑' n : D → ℤ, rho (∑ k, ((L1 *ᵥ ((fun i => (n i : ℝ)) + c)) k + _) ^ 2) = S1 at *
  generalize ∑' n : D → ℤ, rho (∑ k, ((L1 *ᵥ ((fun i => (n i : ℝ)) + c')) k + _) ^ 2) = S1' at *
  have u : lo * S0⁻¹ ≤ x0⁻¹ := by
    calc lo * S0⁻¹ = lo * x0 * S0⁻¹ * x0⁻¹ := by
          rw [mul_assoc lo, mul_assoc lo, mul_comm x0, mul_assoc, ENNReal.mul_inv_cancel c0 c1,
            mul_one]
      _ ≤ S0 * S0⁻¹ * x0⁻¹ := by gcongr; exact a0.1
      _ ≤ 1 * x0⁻¹ := by gcongr; exact ENNReal.mul_inv_le_one S0
      _ = x0⁻¹ := one_mul _
  have u' : x0⁻¹ ≤ hi * S0'⁻¹ := by
    calc x0⁻¹ = hi * (hi * x0)⁻¹ := by
          rw [ENNReal.mul_inv (.inl hi0) (.inl hi1), ← mul_assoc, ENNReal.mul_inv_cancel hi0 hi1,
            one_mul]
      _ ≤ hi * S0'⁻¹ := by gcongr; exact b0.2
  calc lo * lo * (Z * S1 * S0⁻¹) = lo * Z * S1 * (lo * S0⁻¹) := by ring
    _ ≤ lo * Z * (hi * x1) * x0⁻¹ := by gcongr; exact a1.2
    _ = hi * Z * (lo * x1) * x0⁻¹ := by ring
    _ ≤ hi * Z * S1' * (hi * S0'⁻¹) := by gcongr; exact b1.1
    _ = hi * hi * (Z * S1' * S0'⁻¹) := by ring

/-- Distance form of the Gaussian core. -/
theorem view_close (hs : ∀ i, 0 < s i) (hβ : 0 < sβ) {η : ℝ} (hη : 0 < η) (he : eps1 η ≤ 1)
    {A : B →+ G} (hb : Budget C coord s sβ A η) {κ : Φ → Γ}
    (hA : ∀ β, γ (A β) = κ (C.π β)) {Λ Λ' : Γ → Φ}
    (hΛ : Function.Bijective fun g => g + κ (Λ g))
    (hΛ' : Function.Bijective fun g => g + κ (Λ' g)) :
    Close (ENNReal.ofReal (4 * Fintype.card D * eps1 η))
      (view C coord s sβ δ γ A Λ) (view C coord s sβ δ γ A Λ') := by
  have := Close.of_ratio_pow (eps1_nonneg η) he (view_ratio (δ := δ) hs hβ hη he hb hA hΛ hΛ')
  convert this using 2
  push_cast; ring

end core

end Sylvanite.Privacy
