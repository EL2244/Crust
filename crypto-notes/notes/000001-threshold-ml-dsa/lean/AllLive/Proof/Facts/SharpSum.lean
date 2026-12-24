import AllLive.Proof.Facts.SharpDamp
import AllLive.Statement.Rule
/-! # The masked sum with the sharper damping

The steps of the masked sum, joined as before, with the damping step for shorter directions. -/
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory
namespace AllLive.Proof
open MomentMatching MomentMatching.Proof

theorem sharpSum : SharpSum := by
  intro ι G κ _ _ _ _ _ _ Ab σ ϖ ε B η α ψ E X C x s o θ' w hsurj hσ hϖ0 hϖ1 hε0 hε1 hgood hB hα hκ hp
    hD0 hLL hXi hcls hsum hnear
  have RH : Premises Ab σ ϖ ε B η ψ E C x s o θ' :=
    ⟨hsurj, hσ, hϖ0, hϖ1, hε0, hε1, hgood, hB, hκ, hp, hD0, hcls, hsum, hnear⟩
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  set h := Fintype.card κ with hhdef
  set a : κ → ι → ℝ := fun i => aOf σ (cR C (x i)) B with hadef
  have haϖ : ∀ i, ∑ k, a i k ^ 2 ≤ 1 - ϖ ^ 2 := fun i => asm_aa σ _ hB hσ (hcls i)
  have ha1 : ∀ i, ∑ k, a i k ^ 2 ≤ 1 := fun i => (haϖ i).trans (by nlinarith)
  set W := ∑ i, w i + Ab (C *ᵥ s) with hWdef
  set P := lawP Ab σ ψ θ' w (C *ᵥ s) with hPdef
  set Q := lawQ Ab σ (h : ℝ) (cR C o) W with hQdef
  set Yv := Yof σ (h : ℝ) (cR C o) with hYdef
  set p := pr ψ.ψ with hpdef
  have hS := sand_holds ι G κ Ab σ ϖ ε B η ψ E C x s o θ' w RH
  simp only at hS
  have hQpos : ∀ Z, Ab Z = W → Q Z ≠ 0 := fun Z hZ => (hS Z hZ).1
  have hQoff : ∀ Z, Ab Z ≠ W → Q Z = 0 := distQ_off Ab hsurj σ (h : ℝ) (cR C o) W hQpos
  have hPoff : ∀ Z, Ab Z ≠ W → P Z = 0 := distPOff_holds ι G κ Ab σ ϖ ε B η ψ E C x s o θ' w RH
  have hPQfin : ∀ Z, P Z / Q Z ≠ ⊤ := fun Z => by
    by_cases hZ : Ab Z = W
    · exact ENNReal.div_ne_top (PMF.apply_ne_top P Z) (hQpos Z hZ)
    · rw [hPoff Z hZ, ENNReal.zero_div]; exact ENNReal.zero_ne_top
  set Lv : (ι → ℤ) → ℝ := fun Z => (P Z / Q Z).toReal with hLv
  have hLv0 : ∀ Z, 0 ≤ Lv Z := fun Z => ENNReal.toReal_nonneg
  have hLvE : ∀ Z, ENNReal.ofReal (Lv Z) = P Z / Q Z := fun Z => ENNReal.ofReal_toReal (hPQfin Z)
  have hPQ : ∀ Z, P Z = ENNReal.ofReal (Lv Z) * Q Z := fun Z => by
    rw [hLvE]
    by_cases hZ : Ab Z = W
    · rw [ENNReal.div_mul_cancel (hQpos Z hZ) (PMF.apply_ne_top Q Z)]
    · rw [hPoff Z hZ, hQoff Z hZ, mul_zero]
  have hsum1 : ∑' Z, Q Z * ENNReal.ofReal (Lv Z) = 1 := by
    rw [← PMF.tsum_coe P]; exact tsum_congr fun Z => by rw [hPQ Z, mul_comm]
  have hα1 : 1 < α := by linarith
  rw [SR_eq_Q P Q hα1 Lv hLv0 hPQ, sum_rpow_eq Q hα1 Lv hLv0 hsum1]
  gcongr
  have hη : 0 ≤ η := by
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    exact (abs_nonneg _).trans ((hnear i).2 0 0)
  have hmle : ∀ u, E.ψm u ≤ ψ.ψ u := fun u => (E.le u u (by simpa using hη)).1
  have hple : ∀ u, ψ.ψ u ≤ E.ψp u := fun u => (E.le u u (by simpa using hη)).2
  have hψ : ∀ u, 0 ≤ ψ.ψ u ∧ ψ.ψ u ≤ 1 := ψ.mem
  have hψp : ∀ u, 0 ≤ E.ψp u ∧ E.ψp u ≤ 1 := fun u => ⟨(hψ u).1.trans (hple u), (E.bd u).2⟩
  have hψm : ∀ u, 0 ≤ E.ψm u ∧ E.ψm u ≤ 1 := fun u => ⟨(E.bd u).1, (hmle u).trans (hψ u).2⟩
  set R := Rf B p ψ.ψ with hR
  set Rp := Rf B p E.ψp with hRp
  set Rm := Rf B p E.ψm with hRm
  have hR0 : ∀ u, 0 ≤ R u := asm_Rf_nonneg hp fun x => (hψ x).1
  have hRp0 : ∀ u, 0 ≤ Rp u := asm_Rf_nonneg hp fun x => (hψp x).1
  have hRm0 : ∀ u, 0 ≤ Rm u := asm_Rf_nonneg hp fun x => (hψm x).1
  have hRle : ∀ u, Rm u ≤ R u ∧ R u ≤ Rp u := fun u => ⟨asm_Rf_mono hp hmle u, asm_Rf_mono hp hple u⟩
  have mR : Measurable R := asm_Rf_meas ψ.meas
  have mRp : Measurable Rp := asm_Rf_meas E.mp
  have mRm : Measurable Rm := asm_Rf_meas E.mm
  have hF : ∀ Y, Fg a (prodE R) Y = ENNReal.ofReal (FgR a (prodR R) Y) :=
    Fg_eq_ofReal a ha1 R hR0 mR (1 / p) |B| (abs_nonneg B) (asm_Rf_le hp hψ)
  have hFp : ∀ Y, Fg a (prodE Rp) Y = ENNReal.ofReal (FgR a (prodR Rp) Y) :=
    Fg_eq_ofReal a ha1 Rp hRp0 mRp (1 / p) |B| (abs_nonneg B) (asm_Rf_le hp hψp)
  have hFm : ∀ Y, Fg a (prodE Rm) Y = ENNReal.ofReal (FgR a (prodR Rm) Y) :=
    Fg_eq_ofReal a ha1 Rm hRm0 mRm (1 / p) |B| (abs_nonneg B) (asm_Rf_le hp hψm)
  have mF : Measurable (FgR a (prodR R)) := (sm_EJ a Finset.univ (fun _ => R) fun _ => mR).measurable
  have mFp : Measurable (FgR a (prodR Rp)) := (sm_EJ a Finset.univ (fun _ => Rp) fun _ => mRp).measurable
  have mFm : Measurable (FgR a (prodR Rm)) := (sm_EJ a Finset.univ (fun _ => Rm) fun _ => mRm).measurable
  have hFr0 : ∀ f : ℝ → ℝ, (∀ u, 0 ≤ f u) → ∀ Y, 0 ≤ FgR a (prodR f) Y := fun f hf Y =>
    integral_nonneg fun q => Finset.prod_nonneg fun i _ => hf _
  have hFle : ∀ Y, FgR a (prodR Rm) Y ≤ FgR a (prodR R) Y ∧ FgR a (prodR R) Y ≤ FgR a (prodR Rp) Y := by
    intro Y
    have key : ∀ f g : ℝ → ℝ, (∀ u, 0 ≤ f u) → (∀ u, f u ≤ g u) → Measurable g →
        (∀ u, |g u| ≤ (1 / p) * Real.exp (|B| * |u|)) → FgR a (prodR f) Y ≤ FgR a (prodR g) Y := by
      intro f g hf hfg mg hg
      refine integral_mono_of_nonneg (ae_of_all _ fun q => Finset.prod_nonneg fun i _ => hf _) ?_
        (ae_of_all _ fun q => Finset.prod_le_prod₀ (fun i _ => hf _) fun i _ => hfg _)
      exact integrable_prod_uOf a ha1 Y Finset.univ (fun _ => g) (1 / p) |B| (abs_nonneg B) (fun _ u => hg u)
        fun _ => mg
    exact ⟨key Rm R hRm0 (fun u => (hRle u).1) mR (asm_Rf_le hp hψ),
      key R Rp hR0 (fun u => (hRle u).2) mRp (asm_Rf_le hp hψp)⟩
  have eδ : (fun u => 1 + δf B ψ u) = R := by
    funext u; show 1 + (Rf B (pr ψ.ψ) ψ.ψ u - 1) = Rf B (pr ψ.ψ) ψ.ψ u; ring
  have eδp : (fun u => 1 + δp B ψ E u) = Rp := by
    funext u; show 1 + (Rf B (pr ψ.ψ) E.ψp u - 1) = Rf B (pr ψ.ψ) E.ψp u; ring
  have eδm : (fun u => 1 + δm B ψ E u) = Rm := by
    funext u; show 1 + (Rf B (pr ψ.ψ) E.ψm u - 1) = Rf B (pr ψ.ψ) E.ψm u; ring
  have eδd : (fun u => δp B ψ E u - δm B ψ E u) = fun u => Rf B (pr ψ.ψ) E.ψp u - Rf B (pr ψ.ψ) E.ψm u := by
    funext u; show (Rf B (pr ψ.ψ) E.ψp u - 1) - (Rf B (pr ψ.ψ) E.ψm u - 1) = _; ring
  have hDa := Sharp.damp a (δf B ψ) (δp B ψ E) (δm B ψ E) (γ := 1 - ϖ ^ 2) (by nlinarith) (by nlinarith) haϖ (mR.sub_const 1) (mRp.sub_const 1)
    (mRm.sub_const 1) (expB_Rf B p hp ψ.ψ hψ) (expB_Rf B p hp E.ψp hψp) (expB_Rf B p hp E.ψm hψm)
    (fun u => ⟨sub_le_sub_right (hRle u).1 1, sub_le_sub_right (hRle u).2 1⟩)
    (fun u => by show -1 ≤ Rm u - 1; linarith [hRm0 u])
  simp only [eδ, eδp, eδm, eδd] at hDa
  obtain ⟨hD1, hD2, hD3⟩ := hDa
  set Xd : ℝ≥0∞ := ∑ r ∈ Finset.Icc 1 h, (h.choose r : ℝ≥0∞) * ((sharpN (1 - ϖ ^ 2) h B ψ r + sharpD (1 - ϖ ^ 2) h B ψ E r) ^ r - sharpN (1 - ϖ ^ 2) h B ψ r ^ r)
    with hXd
  have hLD : sharpLD (1 - ϖ ^ 2) h B ψ E = 2 * Xd := rfl
  have hLsum : sharpL (1 - ϖ ^ 2) h B ψ = ∑ r ∈ Finset.Icc 1 h, (h.choose r : ℝ≥0∞) * sharpN (1 - ϖ ^ 2) h B ψ r ^ r := rfl
  have hD1' : (∫⁻ Y, ENNReal.ofReal ((FgR a (prodR R) Y - 1) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤ sharpL (1 - ϖ ^ 2) h B ψ :=
    le_of_le_of_eq hD1 hLsum.symm
  have hD2' : (∫⁻ Y, ENNReal.ofReal ((FgR a (prodR Rp) Y - FgR a (prodR R) Y) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤ Xd :=
    le_of_le_of_eq hD2 rfl
  have hD3' : (∫⁻ Y, ENNReal.ofReal ((FgR a (prodR R) Y - FgR a (prodR Rm) Y) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤ Xd :=
    le_of_le_of_eq hD3 rfl
  have mgR : Measurable (prodE (κ := κ) R) := by
    unfold prodE; exact Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (mR.comp (measurable_pi_apply i))
  have mgRp : Measurable (prodE (κ := κ) Rp) := by
    unfold prodE; exact Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (mRp.comp (measurable_pi_apply i))
  have mgRm : Measurable (prodE (κ := κ) Rm) := by
    unfold prodE; exact Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (mRm.comp (measurable_pi_apply i))
  obtain ⟨sR1, -, sR3⟩ := second_holds ι G κ Ab σ ϖ ε (cR C o) W a (prodE R) hsurj hσ hϖ0 hϖ1 hε0 hε1 hgood hκ haϖ mgR
  obtain ⟨-, -, sP3⟩ := second_holds ι G κ Ab σ ϖ ε (cR C o) W a (prodE Rp) hsurj hσ hϖ0 hϖ1 hε0 hε1 hgood hκ haϖ mgRp
  obtain ⟨-, -, sD3⟩ := second_holds ι G κ Ab σ ϖ ε (cR C o) W a (prodE Rp - prodE Rm) hsurj hσ hϖ0 hϖ1 hε0 hε1 hgood
    hκ haϖ (mgRp.sub mgRm)
  simp only [hF] at sR1 sR3
  simp only [hFp] at sP3
  have hN1 : ∫⁻ y, ENNReal.ofReal (FgR a (prodR R) y) ∂Hermite.γ ι = 1 := by
    have := asm_EN a ha1 B ψ hp; rw [← this]; exact lintegral_congr fun y => (hF y).symm
  have c1 := comp1 Q (Hermite.γ ι) Yv (FgR a (prodR R)) (hFr0 R hR0) mF ε hε0 hε1 (sharpL (1 - ϖ ^ 2) h B ψ) sR1 sR3 hN1 hD1'
  have hFd : ∀ Y, Fg a (prodE Rp - prodE Rm) Y = ENNReal.ofReal (FgR a (prodR Rp) Y - FgR a (prodR Rm) Y) :=
    Fg_sub a ha1 Rp Rm hRm0 (fun u => (hRle u).1.trans (hRle u).2) mRp mRm (1 / p) |B| (abs_nonneg B)
      (asm_Rf_le hp hψp) (asm_Rf_le hp hψm)
  have c2 := comp2 Q (Hermite.γ ι) Yv (FgR a (prodR Rp)) (FgR a (prodR R)) (FgR a (prodR Rm)) mFp mF mFm
    (fun Y => (hFle Y).1.trans (hFle Y).2) (e1r ε) Xd (Fg a (prodE Rp - prodE Rm)) hFd sD3 hD2' hD3'
  have hsumX : sharpL (1 - ϖ ^ 2) h B ψ + Xd ≤ 1 := by
    have : sharpLD (1 - ϖ ^ 2) h B ψ E / 2 = Xd := by
      rw [hLD, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    rw [← this]; exact hLL
  have c3 := comp3 Q (Hermite.γ ι) Yv (FgR a (prodR Rp)) (FgR a (prodR R)) mFp mF (hFr0 Rp hRp0) (e1r ε) Xd (sharpL (1 - ϖ ^ 2) h B ψ)
    sP3 hD2' hD1' hsumX
  have hD0nn : 0 ≤ D0 B ψ E := integral_nonneg fun u => sub_nonneg.2 ((hRle u).1.trans (hRle u).2)
  set l1r : ℝ := e1r ε ^ h / (1 - D0 B ψ E) ^ h with hl1rdef
  have hl1E : l1 h ε B ψ E = ENNReal.ofReal l1r := rfl
  have he1 := one_le_e1r hε0 hε1
  have hl1r : 1 ≤ l1r := by
    have h06 : 0 < 1 - D0 B ψ E := by linarith
    have hpow1 : (1 - D0 B ψ E) ^ h ≤ 1 := pow_le_one₀ h06.le (by linarith)
    have hpow2 : 1 ≤ e1r ε ^ h := one_le_pow₀ he1
    rw [hl1rdef, le_div_iff₀ (pow_pos h06 h)]; linarith
  have hupZ : ∀ Z, Q Z ≠ 0 → Lv Z ≤ l1r * FgR a (prodR Rp) (Yv Z) := by
    intro Z hQZ
    have hZ : Ab Z = W := by by_contra hc; exact hQZ (hQoff Z hc)
    have h3 := (hS Z hZ).2.2
    rw [← hLvE Z, hFp, hl1E, ← ENNReal.ofReal_mul (by linarith)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (hFr0 Rp hRp0 _))).1 h3
  have hloZ : ∀ Z, Q Z ≠ 0 → FgR a (prodR Rm) (Yv Z) / l1r ≤ Lv Z := by
    intro Z hQZ
    have hZ : Ab Z = W := by by_contra hc; exact hQZ (hQoff Z hc)
    have h3 := (hS Z hZ).2.1
    rw [← hLvE Z, hFm, hl1E, ← ENNReal.ofReal_mul (by linarith)] at h3
    have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (hLv0 Z))).1 h3
    rw [div_le_iff₀ (by linarith)]; linarith
  have hL2 := l2boundQ Q Lv (fun Z => FgR a (prodR R) (Yv Z)) (fun Z => FgR a (prodR Rp) (Yv Z))
    (fun Z => FgR a (prodR Rm) (Yv Z)) l1r hl1r (fun Z => hFr0 Rm hRm0 _) (fun Z => (hFle _).1)
    (fun Z => (hFle _).2) hupZ hloZ _ _ _ c1 c2 c3
  rw [lp_rhs (by linarith) hl1r] at hL2
  have hS2 : ∑' Z, Q Z * ENNReal.ofReal ((Lv Z - 1) ^ 2) ≤
      ((ENNReal.ofReal (e1r ε) * sharpL (1 - ϖ ^ 2) h B ψ ^ 2 + ENNReal.ofReal (6.1 * ε)) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal √(e1r ε) * (sharpLD (1 - ϖ ^ 2) h B ψ E + 2 * (l1 h ε B ψ E - 1))) ^ 2 :=
    sq_of_rpow_half (le_of_le_of_eq hL2 (by rw [hLD, hl1E]))
  set yv : (ι → ℤ) → ℝ := fun Z => Finset.univ.sup' Finset.univ_nonempty fun i => |∑ k, a i k * Yv Z k|
    with hyvdef
  have hyv : ∀ Z i, |∑ k, a i k * Yv Z k| ≤ yv Z := fun Z i =>
    Finset.le_sup' (fun i => |∑ k, a i k * Yv Z k|) (Finset.mem_univ i)
  have hyv0 : ∀ Z, 0 ≤ yv Z := fun Z => (abs_nonneg _).trans (hyv Z (Classical.arbitrary κ))
  have hRpbar : ∀ z, ENNReal.ofReal (1 + δp B ψ E z) ≤ X.Rbar |z| := fun z => by
    have e : 1 + δp B ψ E z = Rp z := congrFun eδp z
    rw [e]; exact hXi.rbar z
  have hRmbar : ∀ z, ENNReal.ofReal (1 + δm B ψ E z) ≤ X.Rbar |z| := fun z => by
    have e : 1 + δm B ψ E z = Rm z := congrFun eδm z
    rw [e]; exact (ENNReal.ofReal_le_ofReal ((hRle z).1.trans (hRle z).2)).trans (hXi.rbar z)
  have hpt : ∀ Z (y : ℝ), Q Z ≠ 0 → yv Z ≤ y →
      ENNReal.ofReal (Lv Z) ≤ 1 + Dp h ε B ψ E X y ∧ 1 ≤ ENNReal.ofReal (Lv Z) + Dm h ε B ψ E X y := by
    intro Z y hQZ hy
    have hZ : Ab Z = W := by by_contra hc; exact hQZ (hQoff Z hc)
    have hy0 : 0 ≤ y := (hyv0 Z).trans hy
    have hYy : ∀ i, |∑ k, a i k * Yv Z k| ≤ y := fun i => (hyv Z i).trans hy
    obtain ⟨hPp1, hPp2⟩ := pointE_holds ι κ a (δp B ψ E) X.Dbar X.Rbar y (Yv Z) inferInstance ha1 (mRp.sub_const 1)
      (expB_Rf B p hp E.ψp hψp) (fun u => by show -1 ≤ Rp u - 1; linarith [hRp0 u]) hXi.dmono hXi.rmono
      (fun r hr z => (hXi.dbar r hr z).1) hRpbar hy0 hYy
    obtain ⟨hPm1, -⟩ := pointE_holds ι κ a (δm B ψ E) X.Dbar X.Rbar y (Yv Z) inferInstance ha1 (mRm.sub_const 1)
      (expB_Rf B p hp E.ψm hψm) (fun u => by show -1 ≤ Rm u - 1; linarith [hRm0 u]) hXi.dmono hXi.rmono
      (fun r hr z => (hXi.dbar r hr z).2) hRmbar hy0 hYy
    simp only [eδp, eδm] at hPp1 hPp2 hPm1
    have hT1 : T1 h X y = ∑ r ∈ Finset.Icc 1 h, (h.choose r : ℝ≥0∞) *
        ∫⁻ ξ, X.Dbar r (y / √(h : ℝ) + ρr h r * |ξ|) ^ r ∂γ1 := rfl
    constructor
    · have h1 := (hS Z hZ).2.2
      rw [← hLvE Z] at h1
      refine pt_upper h1 ?_ (le_of_le_of_eq hPp2 rfl)
      rw [hFp]
      calc ENNReal.ofReal (FgR a (prodR Rp) (Yv Z))
          ≤ ENNReal.ofReal (1 + |FgR a (prodR Rp) (Yv Z) - 1|) := ENNReal.ofReal_le_ofReal (by
            linarith [le_abs_self (FgR a (prodR Rp) (Yv Z) - 1)])
        _ = 1 + ENNReal.ofReal |FgR a (prodR Rp) (Yv Z) - 1| := by
            rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
        _ ≤ 1 + T1 h X y := by rw [hT1]; gcongr
    · by_cases hT : T1 h X y = ⊤
      · have hDm1 : Dm h ε B ψ E X y = 1 := by
          unfold Dm; rw [hT, top_add, ENNReal.top_sub ENNReal.one_ne_top, min_top_right]
        rw [hDm1]; exact le_add_self
      · set t := (T1 h X y).toReal with htdef
        have htE : T1 h X y = ENNReal.ofReal t := (ENNReal.ofReal_toReal hT).symm
        have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
        have hFmT : |FgR a (prodR Rm) (Yv Z) - 1| ≤ t := by
          have h5 : ENNReal.ofReal |FgR a (prodR Rm) (Yv Z) - 1| ≤ ENNReal.ofReal t := by
            rw [← htE, hT1]; exact hPm1
          exact (ENNReal.ofReal_le_ofReal_iff ht0).1 h5
        have hM : 1 ≤ FgR a (prodR Rm) (Yv Z) + t := by
          have := neg_abs_le (FgR a (prodR Rm) (Yv Z) - 1); linarith
        have hS1 : FgR a (prodR Rm) (Yv Z) ≤ l1r * Lv Z := by
          have := hloZ Z hQZ
          rw [div_le_iff₀ (by linarith)] at this; linarith
        have hlow := pt_lower hl1r ht0 (hFr0 Rm hRm0 _) hS1 hM
        have hm0 : 0 ≤ min 1 (t + l1r - 1) := le_min zero_le_one (by linarith)
        have hDm : Dm h ε B ψ E X y = ENNReal.ofReal (min 1 (t + l1r - 1)) := by
          unfold Dm
          rw [htE, hl1E, ← ENNReal.ofReal_add ht0 (by linarith), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub _ zero_le_one, ← Monotone.map_min ENNReal.ofReal_mono]
        rw [hDm, ← ENNReal.ofReal_add (hLv0 Z) hm0]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ ENNReal.ofReal (Lv Z + min 1 (t + l1r - 1)) := ENNReal.ofReal_le_ofReal (by linarith)
  set c0 : ℝ≥0∞ := ENNReal.ofReal (α ^ 2 / 2) * expE (ENNReal.ofReal α * Dp h ε B ψ E X (X.y 0)) with hc0
  set Ψv : (ι → ℤ) → ℝ≥0∞ := fun Z => if Q Z = 0 then 0 else ENNReal.ofReal (Renyi.Psi α (Lv Z)) with hΨv
  set S2 : (ι → ℤ) → ℝ≥0∞ := fun Z => ENNReal.ofReal ((Lv Z - 1) ^ 2) with hS2def
  have eΨ : ∑' Z, Q Z * ENNReal.ofReal (Renyi.Psi α (Lv Z)) = ∑' Z, Q Z * Ψv Z := tsum_congr fun Z => by
    by_cases hz : Q Z = 0
    · simp [hz]
    · simp [Ψv, hz]
  rw [eΨ]
  have hpsi1 : Renyi.Psi α 1 = 0 := by simp [Renyi.Psi]
  have h0 : ∀ Z, yv Z ≤ X.y 0 → Ψv Z ≤ c0 * S2 Z := by
    intro Z hy
    by_cases hQZ : Q Z = 0
    · simp [Ψv, hQZ]
    simp only [Ψv, hQZ, if_false]
    have hup := (hpt Z (X.y 0) hQZ hy).1
    by_cases hDt : Dp h ε B ψ E X (X.y 0) = ⊤
    · by_cases hS : S2 Z = 0
      · have hL1 : Lv Z = 1 := by
          have h6 : (Lv Z - 1) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hS
          nlinarith [sq_nonneg (Lv Z - 1)]
        rw [hL1, hpsi1, ENNReal.ofReal_zero]; exact bot_le
      · have hα0 : 0 < α := by linarith
        have hc0t : c0 = ⊤ := by
          simp only [hc0, hDt, expE, ENNReal.mul_top (ENNReal.ofReal_pos.2 hα0).ne', if_true]
          exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'
        rw [hc0t, ENNReal.top_mul hS]; exact le_top
    · set d := (Dp h ε B ψ E X (X.y 0)).toReal with hd
      have hdE : Dp h ε B ψ E X (X.y 0) = ENNReal.ofReal d := (ENNReal.ofReal_toReal hDt).symm
      have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
      have hLd : Lv Z - 1 ≤ d := by
        rw [hdE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hd0] at hup
        have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hup; linarith
      have hpsi := psi_zero psiT_holds hα (hLv0 Z) hLd hd0
      have hexp : expE (ENNReal.ofReal α * Dp h ε B ψ E X (X.y 0)) = ENNReal.ofReal (Real.exp (α * d)) := by
        rw [hdE, ← ENNReal.ofReal_mul (by linarith)]
        have hαd : (0 : ℝ) ≤ α * d := mul_nonneg (by linarith) hd0
        simp only [expE, ENNReal.ofReal_ne_top, if_false, ENNReal.toReal_ofReal hαd]
      calc ENNReal.ofReal (Renyi.Psi α (Lv Z)) ≤ ENNReal.ofReal (α ^ 2 / 2 * Real.exp (α * d) * (Lv Z - 1) ^ 2) :=
            ENNReal.ofReal_le_ofReal hpsi
        _ = c0 * S2 Z := by
            rw [hc0, hexp, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hi : ∀ Z n, X.y n < yv Z → yv Z ≤ X.y (n + 1) → Ψv Z ≤ MomentMatching.Proof.gg h ε α B ψ E X (X.y (n + 1)) := by
    intro Z n _ h2
    by_cases hQZ : Q Z = 0
    · simp [Ψv, hQZ]
    simp only [Ψv, hQZ, if_false]
    obtain ⟨hup, hlo⟩ := hpt Z (X.y (n + 1)) hQZ h2
    by_cases hDt : Dp h ε B ψ E X (X.y (n + 1)) = ⊤
    · have : MomentMatching.Proof.gg h ε α B ψ E X (X.y (n + 1)) = ⊤ := by
        unfold MomentMatching.Proof.gg MomentMatching.Proof.PsiE; rw [hDt, add_top]; simp
      rw [this]; exact le_top
    · set d := (Dp h ε B ψ E X (X.y (n + 1))).toReal with hd
      have hdE : Dp h ε B ψ E X (X.y (n + 1)) = ENNReal.ofReal d := (ENNReal.ofReal_toReal hDt).symm
      have hDm1 : Dm h ε B ψ E X (X.y (n + 1)) ≤ 1 := min_le_left _ _
      have hDmt : Dm h ε B ψ E X (X.y (n + 1)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hDm1
      set m := (Dm h ε B ψ E X (X.y (n + 1))).toReal with hm
      have hmE : Dm h ε B ψ E X (X.y (n + 1)) = ENNReal.ofReal m := (ENNReal.ofReal_toReal hDmt).symm
      have hm1 : m ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top hDm1; simpa [hm] using this
      have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
      have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
      have hLup : Lv Z ≤ 1 + d := by
        rw [hdE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hd0] at hup
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hup
      have hLlo : 1 - m ≤ Lv Z := by
        rw [hmE, ← ENNReal.ofReal_add (hLv0 Z) hm0, ← ENNReal.ofReal_one] at hlo
        have := (ENNReal.ofReal_le_ofReal_iff (by linarith [hLv0 Z])).1 hlo; linarith
      have hmax := psi_le_max hα1.le (by linarith) hLlo hLup
      have e1 : MomentMatching.Proof.PsiE α (1 + Dp h ε B ψ E X (X.y (n + 1))) = ENNReal.ofReal (Renyi.Psi α (1 + d)) := by
        rw [hdE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hd0]
        simp [MomentMatching.Proof.PsiE, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + d)]
      have e2 : MomentMatching.Proof.PsiE α (1 - Dm h ε B ψ E X (X.y (n + 1))) = ENNReal.ofReal (Renyi.Psi α (1 - m)) := by
        rw [hmE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hm0]
        simp [MomentMatching.Proof.PsiE, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - m)]
      unfold MomentMatching.Proof.gg
      rw [e1, e2, ← Monotone.map_max ENNReal.ofReal_mono]
      exact ENNReal.ofReal_le_ofReal (hmax.trans (le_of_eq (max_comm _ _)))
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have ht : ∀ n, ∑' Z, (if X.y n < yv Z then Q Z else 0) ≤
      4 * (h : ℝ≥0∞) * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n)) := by
    intro n
    have hT : ∀ b : ι → ℝ, ∑ k, b k ^ 2 ≤ 1 - ϖ ^ 2 / 2 →
        ∑' Z, (if X.y n < ∑ k, b k * Yv Z k then Q Z else 0) ≤
          2 * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n)) :=
      fun b hb => tail_holds ι G Ab σ ϖ ε (h : ℝ) (cR C o) W b (X.y n) hsurj hσ hϖ0 hϖ1 hε0 hε1 hh1 hgood hb
    have hb1 : ∀ i, ∑ k, a i k ^ 2 ≤ 1 - ϖ ^ 2 / 2 := fun i => (haϖ i).trans (by nlinarith)
    have hb2 : ∀ i, ∑ k, (-a i k) ^ 2 ≤ 1 - ϖ ^ 2 / 2 := fun i => by simpa [neg_sq] using hb1 i
    have hpw : ∀ Z, (if X.y n < yv Z then Q Z else 0) ≤
        ∑ i, ((if X.y n < ∑ k, a i k * Yv Z k then Q Z else 0) +
          (if X.y n < ∑ k, (-a i k) * Yv Z k then Q Z else 0)) := by
      intro Z
      by_cases hz : X.y n < yv Z
      · rw [if_pos hz]
        obtain ⟨i, -, hi⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).1 hz
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => (if X.y n < ∑ k, a i k * Yv Z k then Q Z else 0) +
          (if X.y n < ∑ k, (-a i k) * Yv Z k then Q Z else 0)) (fun i _ => bot_le) (Finset.mem_univ i))
        rcases lt_abs.1 hi with h3 | h3
        · simp only [if_pos h3]; exact le_self_add
        · have e3 : ∑ k, (-a i k) * Yv Z k = -∑ k, a i k * Yv Z k := by
            simp only [neg_mul, Finset.sum_neg_distrib]
          simp only [e3, if_pos h3]; exact le_add_self
      · rw [if_neg hz]; exact bot_le
    calc ∑' Z, (if X.y n < yv Z then Q Z else 0)
        ≤ ∑' Z, ∑ i, ((if X.y n < ∑ k, a i k * Yv Z k then Q Z else 0) +
            (if X.y n < ∑ k, (-a i k) * Yv Z k then Q Z else 0)) := ENNReal.tsum_le_tsum hpw
      _ = ∑ i, (∑' Z, (if X.y n < ∑ k, a i k * Yv Z k then Q Z else 0) +
            ∑' Z, (if X.y n < ∑ k, (-a i k) * Yv Z k then Q Z else 0)) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact Finset.sum_congr rfl fun i _ => ENNReal.tsum_add
      _ ≤ ∑ _i : κ, (2 * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n)) +
            2 * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n))) :=
          Finset.sum_le_sum fun i _ => add_le_add (hT _ (hb1 i)) (hT _ (hb2 i))
      _ = 4 * (h : ℝ≥0∞) * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hreg := regions Q Ψv yv X.y hXi.ytop c0 S2 (fun n => MomentMatching.Proof.gg h ε α B ψ E X (X.y n))
    (fun n => 4 * (h : ℝ≥0∞) * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n))) h0 hi ht
  refine hreg.trans ?_
  unfold Xi
  refine add_le_add (by gcongr) (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => mul_assoc _ _ _

end AllLive.Proof
