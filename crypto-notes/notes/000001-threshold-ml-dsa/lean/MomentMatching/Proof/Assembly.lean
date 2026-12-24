import MomentMatching.Proof.Cosets
import MomentMatching.Proof.Moments
import MomentMatching.Proof.Pointwise
/-! # The steps give the bound on the masked sum -/

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof

theorem asm_aa {ι : Type} [Fintype ι] (σ v : ι → ℝ) {B ϖ : ℝ} (hB : 0 < B) (hσ : ∀ k, 0 < σ k)
    (hv : nsq σ v ≤ (1 - ϖ ^ 2) * B ^ 2) : ∑ k, aOf σ v B k ^ 2 ≤ 1 - ϖ ^ 2 := by
  have e : ∑ k, aOf σ v B k ^ 2 = nsq σ v / B ^ 2 := by
    unfold aOf nsq
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hσ k).ne'
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  exact hv

theorem asm_Rf_mono {B p : ℝ} (hp : 0 < p) {f g : ℝ → ℝ} (hfg : ∀ x, f x ≤ g x) (u : ℝ) :
    Rf B p f u ≤ Rf B p g u := by
  unfold Rf
  gcongr
  exact hfg _

theorem asm_Rf_nonneg {B p : ℝ} (hp : 0 < p) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (u : ℝ) : 0 ≤ Rf B p f u := by
  unfold Rf; have := hf (u - B); positivity

theorem asm_Rf_le {B p : ℝ} (hp : 0 < p) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (u : ℝ) :
    |Rf B p f u| ≤ (1 / p) * Real.exp (|B| * |u|) := by
  rw [abs_of_nonneg (asm_Rf_nonneg hp (fun x => (hf x).1) u)]
  unfold Rf
  have hE : Real.exp (B * u - B ^ 2 / 2) ≤ Real.exp (|B| * |u|) := by
    refine Real.exp_le_exp.2 ?_
    have : B * u ≤ |B| * |u| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [sq_nonneg B]
  calc f (u - B) * Real.exp (B * u - B ^ 2 / 2) / p ≤ 1 * Real.exp (|B| * |u|) / p :=
        div_le_div_of_nonneg_right (mul_le_mul (hf _).2 hE (Real.exp_pos _).le zero_le_one) hp.le
    _ = (1 / p) * Real.exp (|B| * |u|) := by ring

theorem asm_Rf_meas {B p : ℝ} {f : ℝ → ℝ} (hf : Measurable f) : Measurable (Rf B p f) := by
  unfold Rf; fun_prop

theorem asm_Rf_int {B p : ℝ} (hp : 0 < p) {f : ℝ → ℝ} (hfm : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (Rf B p f) γ1 := by
  refine ((Hermite.integrable_exp_abs |B|).const_mul (1 / p)).mono'
    (asm_Rf_meas hfm).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]; exact asm_Rf_le hp hf u

theorem asm_ER (B : ℝ) (ψ : Rule) (hp : 0 < pr ψ.ψ) : ∫ u, Rf B (pr ψ.ψ) ψ.ψ u ∂γ1 = 1 := by
  rw [integral_Rf]; unfold pr; exact div_self hp.ne'

theorem asm_EN {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (B : ℝ) (ψ : Rule) (hp : 0 < pr ψ.ψ) :
    ∫⁻ Y, Fg a (prodE (Rf B (pr ψ.ψ) ψ.ψ)) Y ∂Hermite.γ ι = 1 := by
  have hm : Measurable (Rf B (pr ψ.ψ) ψ.ψ) := asm_Rf_meas ψ.meas
  have hg : Measurable (prodE (κ := κ) (Rf B (pr ψ.ψ) ψ.ψ)) := by
    unfold prodE
    exact Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (hm.comp (measurable_pi_apply i))
  rw [marg_holds ι κ a _ inferInstance ha hg]
  unfold prodE
  rw [lintegral_pi_prod (fun _ u => ENNReal.ofReal (Rf B (pr ψ.ψ) ψ.ψ u))
    fun _ => ENNReal.measurable_ofReal.comp hm]
  have h1 : ∫⁻ t, ENNReal.ofReal (Rf B (pr ψ.ψ) ψ.ψ t) ∂γ1 = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (asm_Rf_int hp ψ.meas ψ.mem)
      (ae_of_all _ fun u => asm_Rf_nonneg hp (fun x => (ψ.mem x).1) u), asm_ER B ψ hp, ENNReal.ofReal_one]
  simp [h1]

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators Classical
open MeasureTheory
namespace MomentMatching.Proof

theorem distQ_off {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (hsurj : Function.Surjective Ab) (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (W : G)
    (hpos : ∀ Z, Ab Z = W → lawQ Ab σ hh co W Z ≠ 0) (Z : ι → ℤ) (hZ : Ab Z ≠ W) :
    lawQ Ab σ hh co W Z = 0 := by
  unfold lawQ
  by_cases h0 : ∑' a, (if Ab a = W then DG (fun k => √hh * σ k) (-co) a else 0) ≠ 0
  · rw [Discrete.cond_apply _ _ h0, if_neg hZ, zero_mul]
  · push Not at h0
    obtain ⟨Z0, hZ0⟩ := hsurj W
    have h1 := hpos Z0 hZ0
    have hdeg : ¬ (∑' a, (if Ab a = W then DG (fun k => √hh * σ k) (-co) a else 0) ≠ 0 ∧
        ∑' a, (if Ab a = W then DG (fun k => √hh * σ k) (-co) a else 0) ≠ ⊤) := fun h => h.1 h0
    have e : ∀ Y, lawQ Ab σ hh co W Y = (PMF.pure default : PMF (ι → ℤ)) Y := fun Y => by
      unfold lawQ cond wP
      split_ifs with hc
      · exact absurd hc hdeg
      · rfl
    unfold lawQ at h1
    rw [show cond (DG (fun k => √hh * σ k) (-co)) (fun Z => Ab Z = W) Z0 =
      (PMF.pure default : PMF (ι → ℤ)) Z0 from e Z0, PMF.pure_apply] at h1
    have hZ0d : Z0 = default := by by_contra hc; exact h1 (if_neg hc)
    show cond (DG (fun k => √hh * σ k) (-co)) (fun Z => Ab Z = W) Z = 0
    rw [show cond (DG (fun k => √hh * σ k) (-co)) (fun Z => Ab Z = W) Z =
      (PMF.pure default : PMF (ι → ℤ)) Z from e Z, PMF.pure_apply, if_neg]
    intro hZd; exact hZ (hZd ▸ hZ0d ▸ hZ0)

theorem pt_upper {Lr Fpe l1 T1 I : ℝ≥0∞} (h1 : Lr ≤ l1 * Fpe) (h2 : Fpe ≤ 1 + T1) (h3 : Fpe ≤ I) :
    Lr ≤ 1 + (l1 * (1 + min T1 (I - 1)) - 1) := by
  refine le_trans ?_ le_add_tsub
  refine h1.trans ?_
  have : Fpe ≤ 1 + min T1 (I - 1) := by
    rcases le_total T1 (I - 1) with h | h
    · rw [min_eq_left h]; exact h2
    · rw [min_eq_right h]; exact h3.trans le_add_tsub
  gcongr

theorem pt_lower {L Fm l1 t : ℝ} (hl1 : 1 ≤ l1) (ht : 0 ≤ t) (hFm0 : 0 ≤ Fm) (hS1 : Fm ≤ l1 * L)
    (hM : 1 ≤ Fm + t) : 1 - min 1 (t + l1 - 1) ≤ L := by
  have hl0 : 0 < l1 := by linarith
  rcases le_total 1 (t + l1 - 1) with h | h
  · rw [min_eq_left h]
    have : 0 ≤ L := by
      by_contra hc; push Not at hc; nlinarith
    linarith
  · rw [min_eq_right h]
    have hL : Fm / l1 ≤ L := by rw [div_le_iff₀ hl0]; linarith
    have hq : (1 - t) / l1 ≥ 2 - t - l1 := by
      rw [ge_iff_le, le_div_iff₀ hl0]
      nlinarith
    have : (1 - t) / l1 ≤ Fm / l1 := by gcongr; linarith
    linarith

theorem psi_zero (hPsi : PsiT) {α L D : ℝ} (hα : 2 ≤ α) (hL : 0 ≤ L) (hD : L - 1 ≤ D) (hD0 : 0 ≤ D) :
    Renyi.Psi α L ≤ α ^ 2 / 2 * Real.exp (α * D) * (L - 1) ^ 2 := by
  have h := hPsi α (L - 1) hα (by linarith)
  rw [show 1 + (L - 1) = L by ring] at h
  refine h.trans ?_
  have : Real.exp (α * max (L - 1) 0) ≤ Real.exp (α * D) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (max_le hD hD0) (by linarith))
  have h2 : 0 ≤ α ^ 2 / 2 * (L - 1) ^ 2 := by positivity
  nlinarith

theorem Fg_sub {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (f g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u) (hgf : ∀ u, g u ≤ f u)
    (mf : Measurable f) (mg : Measurable g) (K k : ℝ) (hk : 0 ≤ k) (hf : ∀ u, |f u| ≤ K * Real.exp (k * |u|))
    (hg : ∀ u, |g u| ≤ K * Real.exp (k * |u|)) (Y : ι → ℝ) :
    Fg a (prodE f - prodE g) Y = ENNReal.ofReal (FgR a (prodR f) Y - FgR a (prodR g) Y) := by
  have hf0 : ∀ u, 0 ≤ f u := fun u => (hg0 u).trans (hgf u)
  have mu : Measurable fun q : (κ → ι → ℝ) × (κ → ℝ) => uOf a Y q.1 q.2 :=
    Measurable.of_eval fun i => meas_uOf a Y i
  have mgE : Measurable (prodE (κ := κ) g) := by
    unfold prodE; exact Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (mg.comp (measurable_pi_apply i))
  have mG : Measurable fun q : (κ → ι → ℝ) × (κ → ℝ) => prodE g (uOf a Y q.1 q.2) := mgE.comp mu
  have hle : ∀ u : κ → ℝ, prodE g u ≤ prodE f u := fun u =>
    Finset.prod_le_prod' fun i _ => ENNReal.ofReal_le_ofReal (hgf (u i))
  have eg := Fg_eq_ofReal a ha g hg0 mg K k hk hg Y
  have ef := Fg_eq_ofReal a ha f hf0 mf K k hk hf Y
  unfold Fg at eg ef ⊢
  have hfin : ∫⁻ q, prodE g (uOf a Y q.1 q.2) ∂cpl ι κ ≠ ⊤ := by rw [eg]; exact ENNReal.ofReal_ne_top
  simp only [Pi.sub_apply]
  rw [lintegral_sub mG hfin (ae_of_all _ fun q => hle _), ef, eg]
  exact (ENNReal.ofReal_sub _ (integral_nonneg fun q => Finset.prod_nonneg fun i _ => hg0 _)).symm

theorem l2boundQ {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω] (Q : PMF Ω)
    (Lv F Fp Fm : Ω → ℝ) (l1 : ℝ) (hl1 : 1 ≤ l1) (hm0 : ∀ z, 0 ≤ Fm z) (h1 : ∀ z, Fm z ≤ F z)
    (h2 : ∀ z, F z ≤ Fp z) (hup : ∀ z, Q z ≠ 0 → Lv z ≤ l1 * Fp z) (hlo : ∀ z, Q z ≠ 0 → Fm z / l1 ≤ Lv z)
    (c1 c2 c3 : ℝ≥0∞)
    (hc1 : ∑' z, Q z * ENNReal.ofReal ((F z - 1) ^ 2) ≤ c1)
    (hc2 : ∑' z, Q z * ENNReal.ofReal ((Fp z - Fm z) ^ 2) ≤ c2)
    (hc3 : ∑' z, Q z * ENNReal.ofReal (Fp z ^ 2) ≤ c3) :
    (∑' z, Q z * ENNReal.ofReal ((Lv z - 1) ^ 2)) ^ (1 / 2 : ℝ) ≤
      c1 ^ (1 / 2 : ℝ) + c2 ^ (1 / 2 : ℝ) + ENNReal.ofReal (l1 - 1) * c3 ^ (1 / 2 : ℝ) := by
  classical
  have hl0 : 0 < l1 := by linarith
  set Lv' : Ω → ℝ := fun z => if Q z = 0 then Fm z / l1 else Lv z
  have e : ∑' z, Q z * ENNReal.ofReal ((Lv z - 1) ^ 2) = ∑' z, Q z * ENNReal.ofReal ((Lv' z - 1) ^ 2) := by
    refine tsum_congr fun z => ?_
    by_cases hz : Q z = 0
    · simp [hz]
    · simp [Lv', hz]
  rw [e]
  refine l2bound Q Lv' F Fp Fm l1 hl1 hm0 h1 h2 (fun z => ?_) (fun z => ?_) c1 c2 c3 hc1 hc2 hc3
  · by_cases hz : Q z = 0
    · simp only [Lv', hz, if_true]
      have hp0 : 0 ≤ Fp z := (hm0 z).trans ((h1 z).trans (h2 z))
      calc Fm z / l1 ≤ Fm z := div_le_self (hm0 z) hl1
        _ ≤ Fp z := (h1 z).trans (h2 z)
        _ ≤ l1 * Fp z := le_mul_of_one_le_left hp0 hl1
    · simp only [Lv', hz, if_false]; exact hup z hz
  · by_cases hz : Q z = 0
    · simp only [Lv', hz, if_true]; exact le_rfl
    · simp only [Lv', hz, if_false]; exact hlo z hz

theorem lp_rhs {e : ℝ} (he : 0 ≤ e) {l1 : ℝ} (hl1 : 1 ≤ l1) (Ls Xd εt : ℝ≥0∞) :
    (ENNReal.ofReal e * Ls ^ 2 + εt) ^ (1 / 2 : ℝ) + (ENNReal.ofReal e * (2 * Xd) ^ 2) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (l1 - 1) * (ENNReal.ofReal e * 4) ^ (1 / 2 : ℝ) =
      (ENNReal.ofReal e * Ls ^ 2 + εt) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (√e) * (2 * Xd + 2 * (ENNReal.ofReal l1 - 1)) := by
  have hs : ENNReal.ofReal e ^ (1 / 2 : ℝ) = ENNReal.ofReal (√e) := by
    rw [ENNReal.ofReal_rpow_of_nonneg he (by norm_num), Real.sqrt_eq_rpow]
  have hsq : ∀ y : ℝ≥0∞, (y ^ 2) ^ (1 / 2 : ℝ) = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h4 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, hsq]
  have hl : ENNReal.ofReal l1 - 1 = ENNReal.ofReal (l1 - 1) := by
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hs, hsq, h4, hl,
    add_assoc]
  ring

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory Filter
namespace MomentMatching.Proof

def DistPOff : Prop :=
  ∀ (ι G κ : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε B η : ℝ) (ψ : Rule) (E : Env ψ.ψ η)
    (C : Matrix ι ι ℤ) (x : κ → ι → ℝ) (s : ι → ℤ) (o : ι → ℝ) (θ' : κ → (ι → ℤ) → ℝ → ℝ) (w : κ → G),
    Premises Ab σ ϖ ε B η ψ E C x s o θ' → ∀ Z, Ab Z ≠ ∑ i, w i + Ab (C *ᵥ s) →
      lawP Ab σ ψ θ' w (C *ᵥ s) Z = 0

theorem release_of (hSand : Sandwich) (hSec : Second) (hTail : Tail) (hDamp : DampE) (hPt : PointE)
    (hPsi : PsiT) (hOff : DistPOff) : MaskedSumForm := by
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
  have hS := hSand ι G κ Ab σ ϖ ε B η ψ E C x s o θ' w RH
  simp only at hS
  have hQpos : ∀ Z, Ab Z = W → Q Z ≠ 0 := fun Z hZ => (hS Z hZ).1
  have hQoff : ∀ Z, Ab Z ≠ W → Q Z = 0 := distQ_off Ab hsurj σ (h : ℝ) (cR C o) W hQpos
  have hPoff : ∀ Z, Ab Z ≠ W → P Z = 0 := hOff ι G κ Ab σ ϖ ε B η ψ E C x s o θ' w RH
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
  have hDa := hDamp ι κ a (δf B ψ) (δp B ψ E) (δm B ψ E) inferInstance ha1 (mR.sub_const 1) (mRp.sub_const 1)
    (mRm.sub_const 1) (expB_Rf B p hp ψ.ψ hψ) (expB_Rf B p hp E.ψp hψp) (expB_Rf B p hp E.ψm hψm)
    (fun u => ⟨sub_le_sub_right (hRle u).1 1, sub_le_sub_right (hRle u).2 1⟩)
    (fun u => by show -1 ≤ Rm u - 1; linarith [hRm0 u])
  simp only [eδ, eδp, eδm, eδd] at hDa
  obtain ⟨hD1, hD2, hD3⟩ := hDa
  set Xd : ℝ≥0∞ := ∑ r ∈ Finset.Icc 1 h, (h.choose r : ℝ≥0∞) * ((Nr h B ψ r + dr h B ψ E r) ^ r - Nr h B ψ r ^ r)
    with hXd
  have hLD : LD h B ψ E = 2 * Xd := rfl
  have hLsum : Lsum h B ψ = ∑ r ∈ Finset.Icc 1 h, (h.choose r : ℝ≥0∞) * Nr h B ψ r ^ r := rfl
  have hD1' : (∫⁻ Y, ENNReal.ofReal ((FgR a (prodR R) Y - 1) ^ 2) ∂Hermite.γ ι) ^ (1 / 2 : ℝ) ≤ Lsum h B ψ :=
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
  obtain ⟨sR1, -, sR3⟩ := hSec ι G κ Ab σ ϖ ε (cR C o) W a (prodE R) hsurj hσ hϖ0 hϖ1 hε0 hε1 hgood hκ haϖ mgR
  obtain ⟨-, -, sP3⟩ := hSec ι G κ Ab σ ϖ ε (cR C o) W a (prodE Rp) hsurj hσ hϖ0 hϖ1 hε0 hε1 hgood hκ haϖ mgRp
  obtain ⟨-, -, sD3⟩ := hSec ι G κ Ab σ ϖ ε (cR C o) W a (prodE Rp - prodE Rm) hsurj hσ hϖ0 hϖ1 hε0 hε1 hgood
    hκ haϖ (mgRp.sub mgRm)
  simp only [hF] at sR1 sR3
  simp only [hFp] at sP3
  have hN1 : ∫⁻ y, ENNReal.ofReal (FgR a (prodR R) y) ∂Hermite.γ ι = 1 := by
    have := asm_EN a ha1 B ψ hp; rw [← this]; exact lintegral_congr fun y => (hF y).symm
  have c1 := comp1 Q (Hermite.γ ι) Yv (FgR a (prodR R)) (hFr0 R hR0) mF ε hε0 hε1 (Lsum h B ψ) sR1 sR3 hN1 hD1'
  have hFd : ∀ Y, Fg a (prodE Rp - prodE Rm) Y = ENNReal.ofReal (FgR a (prodR Rp) Y - FgR a (prodR Rm) Y) :=
    Fg_sub a ha1 Rp Rm hRm0 (fun u => (hRle u).1.trans (hRle u).2) mRp mRm (1 / p) |B| (abs_nonneg B)
      (asm_Rf_le hp hψp) (asm_Rf_le hp hψm)
  have c2 := comp2 Q (Hermite.γ ι) Yv (FgR a (prodR Rp)) (FgR a (prodR R)) (FgR a (prodR Rm)) mFp mF mFm
    (fun Y => (hFle Y).1.trans (hFle Y).2) (e1r ε) Xd (Fg a (prodE Rp - prodE Rm)) hFd sD3 hD2' hD3'
  have hsumX : Lsum h B ψ + Xd ≤ 1 := by
    have : LD h B ψ E / 2 = Xd := by
      rw [hLD, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    rw [← this]; exact hLL
  have c3 := comp3 Q (Hermite.γ ι) Yv (FgR a (prodR Rp)) (FgR a (prodR R)) mFp mF (hFr0 Rp hRp0) (e1r ε) Xd (Lsum h B ψ)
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
  have hS2 : ∑' Z, Q Z * ENNReal.ofReal ((Lv Z - 1) ^ 2) ≤ Lp h ε B ψ E ^ 2 :=
    sq_of_rpow_half (le_of_le_of_eq hL2 (by rw [Lp, hLD, hl1E]))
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
    obtain ⟨hPp1, hPp2⟩ := hPt ι κ a (δp B ψ E) X.Dbar X.Rbar y (Yv Z) inferInstance ha1 (mRp.sub_const 1)
      (expB_Rf B p hp E.ψp hψp) (fun u => by show -1 ≤ Rp u - 1; linarith [hRp0 u]) hXi.dmono hXi.rmono
      (fun r hr z => (hXi.dbar r hr z).1) hRpbar hy0 hYy
    obtain ⟨hPm1, -⟩ := hPt ι κ a (δm B ψ E) X.Dbar X.Rbar y (Yv Z) inferInstance ha1 (mRm.sub_const 1)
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
      have hpsi := psi_zero hPsi hα (hLv0 Z) hLd hd0
      have hexp : expE (ENNReal.ofReal α * Dp h ε B ψ E X (X.y 0)) = ENNReal.ofReal (Real.exp (α * d)) := by
        rw [hdE, ← ENNReal.ofReal_mul (by linarith)]
        have hαd : (0 : ℝ) ≤ α * d := mul_nonneg (by linarith) hd0
        simp only [expE, ENNReal.ofReal_ne_top, if_false, ENNReal.toReal_ofReal hαd]
      calc ENNReal.ofReal (Renyi.Psi α (Lv Z)) ≤ ENNReal.ofReal (α ^ 2 / 2 * Real.exp (α * d) * (Lv Z - 1) ^ 2) :=
            ENNReal.ofReal_le_ofReal hpsi
        _ = c0 * S2 Z := by
            rw [hc0, hexp, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hi : ∀ Z n, X.y n < yv Z → yv Z ≤ X.y (n + 1) → Ψv Z ≤ gg h ε α B ψ E X (X.y (n + 1)) := by
    intro Z n _ h2
    by_cases hQZ : Q Z = 0
    · simp [Ψv, hQZ]
    simp only [Ψv, hQZ, if_false]
    obtain ⟨hup, hlo⟩ := hpt Z (X.y (n + 1)) hQZ h2
    by_cases hDt : Dp h ε B ψ E X (X.y (n + 1)) = ⊤
    · have : gg h ε α B ψ E X (X.y (n + 1)) = ⊤ := by
        unfold gg PsiE; rw [hDt, add_top]; simp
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
      have e1 : PsiE α (1 + Dp h ε B ψ E X (X.y (n + 1))) = ENNReal.ofReal (Renyi.Psi α (1 + d)) := by
        rw [hdE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hd0]
        simp [PsiE, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + d)]
      have e2 : PsiE α (1 - Dm h ε B ψ E X (X.y (n + 1))) = ENNReal.ofReal (Renyi.Psi α (1 - m)) := by
        rw [hmE, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hm0]
        simp [PsiE, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - m)]
      unfold gg
      rw [e1, e2, ← Monotone.map_max ENNReal.ofReal_mono]
      exact ENNReal.ofReal_le_ofReal (hmax.trans (le_of_eq (max_comm _ _)))
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have ht : ∀ n, ∑' Z, (if X.y n < yv Z then Q Z else 0) ≤
      4 * (h : ℝ≥0∞) * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n)) := by
    intro n
    have hT : ∀ b : ι → ℝ, ∑ k, b k ^ 2 ≤ 1 - ϖ ^ 2 / 2 →
        ∑' Z, (if X.y n < ∑ k, b k * Yv Z k then Q Z else 0) ≤
          2 * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n)) :=
      fun b hb => hTail ι G Ab σ ϖ ε (h : ℝ) (cR C o) W b (X.y n) hsurj hσ hϖ0 hϖ1 hε0 hε1 hh1 hgood hb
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
  have hreg := regions Q Ψv yv X.y hXi.ytop c0 S2 (fun n => gg h ε α B ψ E X (X.y n))
    (fun n => 4 * (h : ℝ≥0∞) * ENNReal.ofReal (e1r ε) * γ1 (Set.Ioi (X.y n))) h0 hi ht
  refine hreg.trans ?_
  unfold XiB
  refine add_le_add (by gcongr) (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => by ring

end MomentMatching.Proof
end
