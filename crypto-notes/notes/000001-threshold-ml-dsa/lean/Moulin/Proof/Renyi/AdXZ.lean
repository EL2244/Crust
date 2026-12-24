import Moulin.Proof.Renyi.AdXLik

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

structure Ctx (S : Src Ξ ι) (ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ) (A : Acts Y V) (c : StepC)
    (P : Type) [Fintype P] (nc : NormC P) (G : P → (ι → ℝ) → ℝ) (tc tt : P → ℝ) : Prop where
  hL : SpecLik ι J V
  hI : SpecIdealA Ξ ι J V
  hP : SpecPot ι J V
  hT : SpecTame Ξ ι J V
  hPr : SpecPrim ι J V
  hPa : SpecPair ι J V
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  gb_lt : gb < 1
  cb_lt : cb < 1
  ρ0_nn : 0 ≤ ρ0
  gate : Gate ρ bb Smax cap gb cb ρ0 A
  step : StepOK ρ Smax cap gb ρ0 A c
  tame : ∀ π, Tame (G π)
  F_eq : ∀ y, S.F ρ y = 1 + ∑ π, G π y
  q_pos : ∀ π, 1 ≤ nc.q π
  N_pos : ∀ π, 0 < nc.N π
  GN : ∀ π, ∫ y, G π y ^ (2 * nc.q π) ∂(γ ι) ≤ nc.N π ^ (2 * nc.q π)
  η1a : ρ0 ≤ η1
  η1b : ρ0 * cb ≤ η1 * (1 - cb)
  η1c : (1 + η1) ^ Fintype.card J ≤ 1 + η
  η_lt : η < 1
  μ1_nn : 0 ≤ c.μ1
  hμ : (1 + c.μ1) ^ Fintype.card J ≤ 1 + μ
  hω : c.ω1 ^ Fintype.card J ≤ ω
  β_nn : 0 ≤ c.β
  heb : Real.exp (Fintype.card J * c.β) ≤ eb
  m1c : 0 ≤ c.m1c
  m2c : 0 ≤ c.m2c
  m1r : 0 ≤ c.m1r
  m2r : 0 ≤ c.m2r
  m1t : 0 ≤ c.m1t
  m2t : 0 ≤ c.m2t
  tc_pos : ∀ π, 0 < tc π
  tt_pos : ∀ π, 0 < tt π
  tc_lt : ∑ π, tc π < 1
  mc_nn : 0 ≤ mc
  hmc : c.m1c * (1 + η) * (1 + ∑ π, tc π) ≤ mc * (1 - η) * (1 - ∑ π, tc π)

lemma σb_eq (β : ℝ) : Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * β / 2) = Real.exp β := by
  congr 1; push_cast; ring

section C

variable {S : Src Ξ ι} {ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ} {A : Acts Y V} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P nc G tc tt)
include C

lemma hg0 : ∀ j b, 0 < A.g j b := C.gate.g_pos
lemma hg1 : ∀ j b, A.g j b < 1 := fun j b => (C.gate.g_le j b).trans_lt C.gb_lt
lemma hρ2 : ρ ^ 2 < 1 := by nlinarith [C.ρ_pos, C.ρ_lt]

lemma base : Base ρ Smax gb A :=
  ⟨C.ρ_pos, C.ρ_lt, C.gate.g_pos, C.gate.g_le, C.gb_lt,
    fun j b => (C.gate.c_le j b).trans C.cb_lt.le⟩

lemma ideal :
    (∀ s, Dens S ρ A (aI ρ A) (bI ρ Smax gb A) s = PP ρ Smax gb A (S.F ρ) s) ∧
    (∀ s, Rp S ρ A.sim s = QQ Y (S.F ρ) s) ∧ (∀ s, 0 < Rp S ρ A.sim s) ∧
    (∀ (s : St ι J V) j Φ, s.1 j = none → Tame Φ → Dep (Y.I j) Φ →
      S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x) =
        mg (Unt Y s.1) (fun z => Φ z * TP ρ Smax gb A s.1 (S.F ρ) z) s.2) ∧
    (∀ j b x, aI ρ A j b x + bI ρ Smax gb A j b x = 1 + gb * sm ρ (psi1 Smax (A.vt ρ j b)) x) ∧
    (∀ j b x, max (Real.exp (A.S ρ j b x) - Real.exp Smax) 0 ≤ sm ρ (psi1 Smax (A.vt ρ j b)) x) :=
  C.hI Y S ρ Smax gb A C.ρ_pos C.ρ_lt C.hg0 C.hg1

lemma W : IdealW ρ Smax gb A := ⟨C.ideal.2.2.2.2.1, C.ideal.2.2.2.2.2⟩

lemma hn : ∀ j b y x, 0 < nI ρ A j b y x := (C.hL Y ρ A C.hρ2 C.hg0 C.hg1).1

lemma η1_nn : 0 ≤ η1 := C.ρ0_nn.trans C.η1a

lemma η_nn : 0 ≤ η := by
  have h1 : (1 : ℝ) ≤ (1 + η1) ^ Fintype.card J := one_le_pow₀ (by linarith [C.η1_nn])
  linarith [C.η1c]

lemma μ_nn : 0 ≤ μ := by
  have h1 : (1 : ℝ) ≤ (1 + c.μ1) ^ Fintype.card J := one_le_pow₀ (by linarith [C.μ1_nn])
  linarith [C.hμ]

lemma ω_ge : 1 ≤ ω := (one_le_pow₀ C.step.one_le).trans C.hω

lemma EW (d : Dst J V) : 1 ≤ EWd ρ Smax gb A d ∧ EWd ρ Smax gb A d ≤ 1 + μ := by
  obtain ⟨h1, h2⟩ := (C.hT.2.2.2 Y ρ Smax gb A C.base).2.2.2.2.2 c.μ1 C.μ1_nn C.step.W_mean d
  exact ⟨h1, h2.trans C.hμ⟩

lemma F_fun : S.F ρ = fun y => 1 + ∑ π, G π y := funext C.F_eq

lemma Pf_eq (s : St ι J V) :
    PP ρ Smax gb A (S.F ρ) s = S.Ex (lik ρ A (aI ρ A) (bI ρ Smax gb A) s) :=
  (C.ideal.1 s).symm

lemma Pf_pos (s : St ι J V) : 0 < PP ρ Smax gb A (S.F ρ) s := by
  rw [C.Pf_eq]
  exact ex_pos S fun x => lik_i_pos C.gate C.W C.cb_lt C.gb_lt C.hn s x

lemma lik_bounds (s : St ι J V) (x : ι → ℝ) :
    (1 - η) * lik ρ A (aI ρ A) (bI ρ Smax gb A) s x ≤
        lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x ∧
      lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x ≤
        (1 + η) * lik ρ A (aI ρ A) (bI ρ Smax gb A) s x :=
  lik_r_bounds C.gate C.W C.cb_lt C.gb_lt C.ρ0_nn C.hn C.η1a C.η1b C.η1c C.η_lt s x

lemma R_bounds (s : St ι J V) :
    (1 - η) * PP ρ Smax gb A (S.F ρ) s ≤ RR S ρ Smax cap gb ρ0 A s ∧
      RR S ρ Smax cap gb ρ0 A s ≤ (1 + η) * PP ρ Smax gb A (S.F ρ) s := by
  rw [C.Pf_eq, RR_eq]
  constructor
  · rw [← ex_mul]; exact ex_mono S fun x => (C.lik_bounds s x).1
  · rw [← ex_mul]; exact ex_mono S fun x => (C.lik_bounds s x).2

lemma lik_p_nn (s : St ι J V) (x : ι → ℝ) : 0 ≤ lik ρ A A.p (fun j b x => 1 - A.p j b x) s x := by
  rw [lik_fac]
  refine prod_nonneg fun j _ => ?_
  rcases s.1 j with _ | ⟨a, _ | _⟩
  · simp [fac]
  · exact div_nonneg (by linarith [C.gate.le_one j a x]) (by linarith [C.hg1 j a])
  · exact mul_nonneg (div_nonneg (C.gate.nonneg j a x) (C.hg0 j a).le) (C.hn j a s.2 x).le

lemma lik_r_nn (s : St ι J V) (x : ι → ℝ) :
    0 ≤ lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x := by
  rw [lik_fac]
  exact prod_nonneg fun j _ => fac_r_nn C.gate C.W C.cb_lt C.gb_lt C.ρ0_nn C.hn s.2 j (s.1 j) x

lemma sm_nn {Φ : (ι → ℝ) → ℝ} (h : ∀ y, 0 ≤ Φ y) (x : ι → ℝ) : 0 ≤ sm ρ Φ x :=
  integral_nonneg fun _ => h _

lemma potZ1 (t : P → ℝ) (ht : ∀ π, 0 < t π) (π : P) :
    Pot A (fun s => √(NP ρ Smax gb A (nc.q π) (G π) s) / t π ^ (nc.q π - 1))
      ((ω * nc.N π) ^ nc.q π * ((1 + eb) / 2) / t π ^ (nc.q π - 1)) := by
  have hq := C.q_pos π
  obtain ⟨hθ, hell0, hG⟩ := C.hPr Y ρ Smax gb c.β c.ω1 A C.base C.step.vt_le C.step.one_le C.step.W_l2
  obtain ⟨hPa', -, hNPi, -, hNPnn, -⟩ := hG (G π) (nc.q π) (C.tame π) hq
  have hPot := C.hP Y A (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  have hω1 := C.step.one_le
  have σa0 : 0 < c.ω1 ^ (2 * nc.q π) := by positivity
  have σb0 : 0 < Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2) := Real.exp_pos _
  have ell_pos : ∀ s : St ι J V, 0 < ell ρ A s := fun s => Real.exp_pos _
  have f1nn : ∀ s : St ι J V, 0 ≤ ell ρ A s * NP ρ Smax gb A (nc.q π) (G π) s :=
    fun s => mul_nonneg (ell_pos s).le (hNPnn s).1
  have f2nn : ∀ s : St ι J V, 0 ≤ (ell ρ A s)⁻¹ ^ 1 := fun s => pow_nonneg (inv_nonneg.2 (ell_pos s).le) _
  have s1 := hPot.2.2.2.1 _ _ σa0 hPa' f1nn
  have s2 := hPot.2.2.2.1 _ _ σb0 (hθ 1) f2nn
  set la := (ω * nc.N π) ^ nc.q π with hla
  have hla0 : 0 < la := pow_pos (mul_pos (by linarith [C.ω_ge]) (C.N_pos π)) _
  have htq : 0 < t π ^ (nc.q π - 1) := pow_pos (ht π) _
  set k1 := 1 / (2 * la * t π ^ (nc.q π - 1)) with hk1
  set k2 := la / (2 * t π ^ (nc.q π - 1)) with hk2
  have hk10 : 0 ≤ k1 := by
    rw [hk1]; exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two hla0.le) htq.le)
  have hk20 : 0 ≤ k2 := by
    rw [hk2]; exact div_nonneg hla0.le (mul_nonneg zero_le_two htq.le)
  refine ⟨fun s => k1 * ((c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 * (ell ρ A s * NP ρ Smax gb A (nc.q π) (G π) s)) +
      k2 * ((Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 * (ell ρ A s)⁻¹ ^ 1),
    hPot.2.1 _ _ _ (hPot.2.2.1 _ _ _ hk10 s1) (hPot.2.2.1 _ _ _ hk20 s2), fun s => ?_, fun s => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hk10 (mul_nonneg (pow_nonneg σa0.le _) (f1nn s)))
      (mul_nonneg hk20 (mul_nonneg (pow_nonneg σb0.le _) (f2nn s)))
  · have hs1 : 1 ≤ (c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 := one_le_pow₀ (one_le_pow₀ hω1)
    have hs2 : 1 ≤ (Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 := by
      rw [σb_eq c.β]; exact one_le_pow₀ (Real.one_le_exp C.β_nn)
    have am := amgm (ell_pos s) (hNPnn s).1 hla0
    have e1 : ell ρ A s * NP ρ Smax gb A (nc.q π) (G π) s / (2 * la) ≤
        (c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 * (ell ρ A s * NP ρ Smax gb A (nc.q π) (G π) s) / (2 * la) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (f1nn s) hs1) (by positivity)
    have e2 : la * (ell ρ A s)⁻¹ / 2 ≤
        la * ((Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 *
          (ell ρ A s)⁻¹ ^ 1) / 2 := by
      rw [pow_one]
      have := le_mul_of_one_le_left (inv_nonneg.2 (ell_pos s).le) hs2
      have := mul_le_mul_of_nonneg_left this hla0.le
      linarith
    rw [div_le_iff₀ htq]
    have ex : (k1 * ((c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 * (ell ρ A s * NP ρ Smax gb A (nc.q π) (G π) s)) +
        k2 * ((Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 * (ell ρ A s)⁻¹ ^ 1)) *
          t π ^ (nc.q π - 1) =
        (c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 * (ell ρ A s * NP ρ Smax gb A (nc.q π) (G π) s) / (2 * la) +
        la * ((Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 *
          (ell ρ A s)⁻¹ ^ 1) / 2 := by
      rw [hk1, hk2]; field_simp
    rw [ex]; linarith
  · have hn0 := (hPot.2.2.2.2.2.2.2.2.2.2.2).1
    simp only [hn0, hell0, one_mul, pow_one, inv_one, mul_one]
    rw [σb_eq, ← Real.exp_nat_mul]
    have hE : Real.exp (Fintype.card J * c.β) ≤ eb := C.heb
    have hA : (c.ω1 ^ (2 * nc.q π)) ^ Fintype.card J * NP ρ Smax gb A (nc.q π) (G π) (init ι J V) ≤
        (ω * nc.N π) ^ (2 * nc.q π) := by
      have h1 : (c.ω1 ^ (2 * nc.q π)) ^ Fintype.card J ≤ ω ^ (2 * nc.q π) := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) C.hω _
      have h2 : NP ρ Smax gb A (nc.q π) (G π) (init ι J V) ≤ nc.N π ^ (2 * nc.q π) := hNPi ▸ C.GN π
      have h3 : (0 : ℝ) ≤ ω ^ (2 * nc.q π) := pow_nonneg (by linarith [C.ω_ge]) _
      calc _ ≤ ω ^ (2 * nc.q π) * nc.N π ^ (2 * nc.q π) := mul_le_mul h1 h2 (hNPnn _).1 h3
        _ = _ := (mul_pow _ _ _).symm
    have key : k1 * ((ω * nc.N π) ^ (2 * nc.q π)) + k2 * eb =
        (ω * nc.N π) ^ nc.q π * ((1 + eb) / 2) / t π ^ (nc.q π - 1) := by
      rw [hk1, hk2, hla, show (ω * nc.N π) ^ (2 * nc.q π) = ((ω * nc.N π) ^ nc.q π) ^ 2 by
        rw [← pow_mul, mul_comm (nc.q π) 2]]
      field_simp
      try ring
    rw [← key]
    gcongr

end Ctx

end C

end Moulin.Proof.Renyi.Ad.XL
