import Graupel.Proof.GLawGLXBase
import Graupel.Proof.Rejection.AdPot
import Graupel.Proof.Rejection.AdXBase
import Graupel.Proof.Rejection.AdXZ
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Lb.XL
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep Tame Test Unt RejC QQ NQ ell aI nI StepC NormC NormOK zOf)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

noncomputable def LZt {P : Type} [Fintype P] (ρ : ℝ) (B : Acts Y (V × Λ))
    (W : J → V × Λ → (ι → ℝ) → ℝ) (q : P → ℕ) (G : P → (ι → ℝ) → ℝ) (t : P → ℝ)
    (s : St ι J (V × Λ)) : ℝ :=
  ∑ π, √(NP ρ B W (q π) (G π) s) / t π ^ (q π - 1)

lemma lik_freeze {U : Type} (ρ : ℝ) (B : Acts Y U) (al be : J → U → (ι → ℝ) → ℝ) (s : St ι J U)
    (x : ι → ℝ) : Ad.lik ρ B (fun j b _ => al j b x) (fun j b _ => be j b x) s x = Ad.lik ρ B al be s x := by
  unfold Ad.lik
  refine prod_congr rfl fun j _ => ?_
  rcases s.1 j with _ | ⟨b, _ | _⟩ <;> rfl

lemma estepL_eq (A : Tests Y V Λ Ξ) (f : St ι J (V × Λ) → ℝ) (s : St ι J (V × Λ)) (j : J) (a : V) :
    EstepL A f s j a = ∑ l, A.P0 j a l * (A.g j a l * ∫ z, f (accU Y s j (a, l) z) ∂(gaussian ι) +
      (1 - A.g j a l) * f (rejU s j (a, l))) := rfl

section C

variable {S : Source Ξ ι} {ρ cap gb η1 m0 v0 η μ ω eb mc : ℝ} {A : Tests Y V Λ Ξ}
  {W : J → V × Λ → (ι → ℝ) → ℝ} {e e' : J → V × Λ → Ξ → ℝ} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ cap gb η1 m0 v0 η μ ω eb mc A W e e' c P nc G tc tt)
include C

lemma estep_core (al be : J → V × Λ → Ξ → ℝ) (s : St ι J (V × Λ)) (j : J) (b : V × Λ)
    (hs : s.1 j = none) (h1 h2 : Ξ → ℝ) :
    Integrable (fun z => EX S (fun ξ => lik S ρ A al be (accU Y s j b z) ξ * h1 ξ)) (gaussian ι) ∧
    A.g j b.1 b.2 * ∫ z, EX S (fun ξ => lik S ρ A al be (accU Y s j b z) ξ * h1 ξ) ∂(gaussian ι) +
        (1 - A.g j b.1 b.2) * EX S (fun ξ => lik S ρ A al be (rejU s j b) ξ * h2 ξ) =
      EX S (fun ξ => lik S ρ A al be s ξ * (al j b ξ * h1 ξ + be j b ξ * h2 ξ)) := by
  have hg := C.hg0' j b.1 b.2
  have hg' : 0 < 1 - A.g j b.1 b.2 := by linarith [C.hg1' j b.1 b.2]
  have hacc : ∀ z ξ, lik S ρ A al be (accU Y s j b z) ξ * h1 ξ =
      (lik S ρ A al be s ξ * (al j b ξ / A.g j b.1 b.2) * h1 ξ) *
        nI ρ A.act j b (accU Y s j b z).2 (S.x ξ) :=
    fun z ξ => by rw [C.lik_acc al be s j b hs z ξ]; ring
  have hint : ∀ ξ, Integrable (fun z => lik S ρ A al be (accU Y s j b z) ξ * h1 ξ) (gaussian ι) :=
    fun ξ => by simp_rw [hacc]; exact (C.hnI s j b (S.x ξ)).1.const_mul _
  refine ⟨EX_integrable S hint, ?_⟩
  rw [EX_integral S hint]
  have hI : ∀ ξ, ∫ z, lik S ρ A al be (accU Y s j b z) ξ * h1 ξ ∂(gaussian ι) =
      lik S ρ A al be s ξ * (al j b ξ / A.g j b.1 b.2) * h1 ξ := fun ξ => by
    simp_rw [hacc]; rw [integral_const_mul, (C.hnI s j b (S.x ξ)).2, mul_one]
  simp_rw [hI, C.lik_rej al be s j b hs]
  rw [← EX_mul, ← EX_mul, ← EX_add]
  refine EX_congr S fun ξ => ?_
  field_simp
  try ring

lemma estepL_core (al be : J → V × Λ → Ξ → ℝ) (s : St ι J (V × Λ)) (j : J) (a : V)
    (hs : s.1 j = none) (h1 h2 : Λ → Ξ → ℝ)
    (f : St ι J (V × Λ) → ℝ)
    (hfa : ∀ l z, f (accU Y s j (a, l) z) = EX S (fun ξ => lik S ρ A al be (accU Y s j (a, l) z) ξ * h1 l ξ))
    (hfr : ∀ l, f (rejU s j (a, l)) = EX S (fun ξ => lik S ρ A al be (rejU s j (a, l)) ξ * h2 l ξ)) :
    EstepL A f s j a = EX S (fun ξ => lik S ρ A al be s ξ *
      ∑ l, A.P0 j a l * (al j (a, l) ξ * h1 l ξ + be j (a, l) ξ * h2 l ξ)) := by
  rw [estepL_eq]
  have : ∀ l, A.g j a l * ∫ z, f (accU Y s j (a, l) z) ∂(gaussian ι) + (1 - A.g j a l) * f (rejU s j (a, l)) =
      EX S (fun ξ => lik S ρ A al be s ξ * (al j (a, l) ξ * h1 l ξ + be j (a, l) ξ * h2 l ξ)) :=
    fun l => by
      simp_rw [hfa l, hfr l]
      exact (C.estep_core al be s j (a, l) hs (h1 l) (h2 l)).2
  simp_rw [this]
  simp only [EX, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun ξ _ => sum_congr rfl fun l _ => by ring

lemma Pf_eq (s : St ι J (V × Λ)) :
    PP ρ A.act W (S.F ρ) s = EX S (lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
      (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s) := by
  rw [← (C.hI Y S ρ A.act W C.D.fam).1 s]
  unfold Ad.Dens Source.Ex EX
  refine sum_congr rfl fun ξ _ => ?_
  rw [lik_eq, lik_freeze]

lemma Pf_pos (s : St ι J (V × Λ)) : 0 < PP ρ A.act W (S.F ρ) s := by
  rw [C.Pf_eq]; exact EX_pos S fun ξ => C.lik_i_pos s ξ

lemma pair_eq (s : St ι J (V × Λ)) (j : J) (hs : s.1 j = none) {Φ : (ι → ℝ) → ℝ}
    (hΦt : Tame Φ) (hΦd : Reads (Y.I j) Φ) :
    EX S (fun ξ => lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
        (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ * smooth ρ Φ (S.x ξ)) =
      mg (Unt Y s.1) (fun z => Φ z * TP ρ A.act W s.1 (S.F ρ) z) s.2 := by
  rw [← (C.hI Y S ρ A.act W C.D.fam).2 s j Φ hs hΦt hΦd]
  unfold Source.Ex EX
  refine sum_congr rfl fun ξ _ => ?_
  simp only []
  rw [lik_eq, lik_freeze]

lemma Zt_nn (t : P → ℝ) (ht : ∀ π, 0 < t π) (s : St ι J (V × Λ)) :
    0 ≤ LZt ρ A.act W nc.q G t s :=
  sum_nonneg fun π _ => div_nonneg (Real.sqrt_nonneg _) (pow_pos (ht π) _).le

lemma pair_le (s : St ι J (V × Λ)) (j : J) (hs : s.1 j = none) {Φ : (ι → ℝ) → ℝ} {m1 m2 : ℝ}
    (hΦ : Test Y j Φ m1 m2) (t : P → ℝ) (ht : ∀ π, 0 < t π) :
    EX S (fun ξ => lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
        (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ * smooth ρ Φ (S.x ξ)) ≤
      m1 * (EWd W s.1 + ∑ π, t π) + m2 * LZt ρ A.act W nc.q G t s := by
  rw [C.pair_eq s j hs hΦ.tame hΦ.dep, C.F_fun]
  rw [((C.hLin Y ρ A.act W C.D.fam).1 univ G (fun π _ => C.tame π) s).2 j Φ hs hΦ.tame hΦ.dep]
  have hprim : ∀ π, mg (Unt Y s.1) (fun z => Φ z * TP ρ A.act W s.1 (G π) z) s.2 ≤
      t π * m1 + m2 * √(NP ρ A.act W (nc.q π) (G π) s) / t π ^ (nc.q π - 1) := fun π =>
    ((C.hPr Y ρ c.β c.ω1 A.act W C.D.fam C.D.vt_le C.D.one_le C.D.W_l2).2.2 (G π) (nc.q π) (C.tame π) (C.q_pos π)).2.2.2.2.2 s j Φ m1 m2 (t π) hs hΦ (ht π)
  have hEW : 0 ≤ EWd W s.1 := by linarith [C.EW_lo s.1, C.μ_lt]
  have e : ∑ π, (t π * m1 + m2 * √(NP ρ A.act W (nc.q π) (G π) s) / t π ^ (nc.q π - 1)) =
      m1 * ∑ π, t π + m2 * LZt ρ A.act W nc.q G t s := by
    rw [sum_add_distrib, LZt, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun π _ => by ring
    · exact sum_congr rfl fun π _ => by ring
  calc _ ≤ EWd W s.1 * m1 +
        ∑ π, (t π * m1 + m2 * √(NP ρ A.act W (nc.q π) (G π) s) / t π ^ (nc.q π - 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hΦ.mean hEW) (sum_le_sum fun π _ => hprim π)
    _ = _ := by rw [e]; ring

lemma Pf_ge (t : P → ℝ) (ht : ∀ π, 0 < t π) (s : St ι J (V × Λ)) :
    EWd W s.1 - ∑ π, t π - LZt ρ A.act W nc.q G t s ≤ PP ρ A.act W (S.F ρ) s := by
  rw [C.F_fun, ((C.hLin Y ρ A.act W C.D.fam).1 univ G (fun π _ => C.tame π) s).1]
  have h : ∀ π, -(t π + √(NP ρ A.act W (nc.q π) (G π) s) / t π ^ (nc.q π - 1)) ≤
      PP ρ A.act W (G π) s := fun π => by
    have h1 := Ad.XL.abs_le_t (PP ρ A.act W (G π) s) (t π) (nc.q π) (ht π) (C.q_pos π)
    have h2 : √(PP ρ A.act W (G π) s ^ (2 * nc.q π)) ≤ √(NP ρ A.act W (nc.q π) (G π) s) :=
      Real.sqrt_le_sqrt (((C.hPr Y ρ c.β c.ω1 A.act W C.D.fam C.D.vt_le C.D.one_le C.D.W_l2).2.2 (G π) (nc.q π) (C.tame π) (C.q_pos π)).2.2.2.2.1 s).2.2.1
    have h3 : √(PP ρ A.act W (G π) s ^ (2 * nc.q π)) / t π ^ (nc.q π - 1) ≤
        √(NP ρ A.act W (nc.q π) (G π) s) / t π ^ (nc.q π - 1) :=
      div_le_div_of_nonneg_right h2 (pow_pos (ht π) _).le
    have := neg_abs_le (PP ρ A.act W (G π) s)
    linarith
  have hs := sum_le_sum fun π (_ : π ∈ univ) => h π
  rw [sum_neg_distrib, sum_add_distrib] at hs
  unfold LZt
  linarith

lemma potZ1 (t : P → ℝ) (ht : ∀ π, 0 < t π) (π : P) :
    Ad.Pot A.act (fun s => √(NP ρ A.act W (nc.q π) (G π) s) / t π ^ (nc.q π - 1))
      ((ω * nc.N π) ^ nc.q π * ((1 + eb) / 2) / t π ^ (nc.q π - 1)) := by
  have hq := C.q_pos π
  obtain ⟨hθ, hell0, hG⟩ := (C.hPr Y ρ c.β c.ω1 A.act W C.D.fam C.D.vt_le C.D.one_le C.D.W_l2)
  obtain ⟨hPa', -, hNPi, -, hNPnn, -⟩ := hG (G π) (nc.q π) (C.tame π) hq
  have hPot := Ad.specPot Y A.act (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  have hω1 := C.D.one_le
  have σa0 : 0 < c.ω1 ^ (2 * nc.q π) := by positivity
  have σb0 : 0 < Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2) := Real.exp_pos _
  have ell_pos : ∀ s : St ι J (V × Λ), 0 < ell ρ A.act s := fun s => Real.exp_pos _
  have f1nn : ∀ s : St ι J (V × Λ), 0 ≤ ell ρ A.act s * NP ρ A.act W (nc.q π) (G π) s :=
    fun s => mul_nonneg (ell_pos s).le (hNPnn s).1
  have f2nn : ∀ s : St ι J (V × Λ), 0 ≤ (ell ρ A.act s)⁻¹ ^ 1 :=
    fun s => pow_nonneg (inv_nonneg.2 (ell_pos s).le) _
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
  refine ⟨fun s => k1 * ((c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 * (ell ρ A.act s * NP ρ A.act W (nc.q π) (G π) s)) +
      k2 * ((Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 * (ell ρ A.act s)⁻¹ ^ 1),
    hPot.2.1 _ _ _ (hPot.2.2.1 _ _ _ hk10 s1) (hPot.2.2.1 _ _ _ hk20 s2), fun s => ?_, fun s => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hk10 (mul_nonneg (pow_nonneg σa0.le _) (f1nn s)))
      (mul_nonneg hk20 (mul_nonneg (pow_nonneg σb0.le _) (f2nn s)))
  · have hs1 : 1 ≤ (c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 := one_le_pow₀ (one_le_pow₀ hω1)
    have hs2 : 1 ≤ (Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 := by
      rw [Ad.XL.σb_eq c.β]; exact one_le_pow₀ (Real.one_le_exp C.β_nn)
    have am := Ad.XL.amgm (ell_pos s) (hNPnn s).1 hla0
    have e1 : ell ρ A.act s * NP ρ A.act W (nc.q π) (G π) s / (2 * la) ≤
        (c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 * (ell ρ A.act s * NP ρ A.act W (nc.q π) (G π) s) / (2 * la) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (f1nn s) hs1) (by positivity)
    have e2 : la * (ell ρ A.act s)⁻¹ / 2 ≤
        la * ((Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 *
          (ell ρ A.act s)⁻¹ ^ 1) / 2 := by
      rw [pow_one]
      have := le_mul_of_one_le_left (inv_nonneg.2 (ell_pos s).le) hs2
      have := mul_le_mul_of_nonneg_left this hla0.le
      linarith
    rw [div_le_iff₀ htq]
    have ex : (k1 * ((c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 * (ell ρ A.act s * NP ρ A.act W (nc.q π) (G π) s)) +
        k2 * ((Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 * (ell ρ A.act s)⁻¹ ^ 1)) *
          t π ^ (nc.q π - 1) =
        (c.ω1 ^ (2 * nc.q π)) ^ nfree s.1 * (ell ρ A.act s * NP ρ A.act W (nc.q π) (G π) s) / (2 * la) +
        la * ((Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * c.β / 2)) ^ nfree s.1 *
          (ell ρ A.act s)⁻¹ ^ 1) / 2 := by
      rw [hk1, hk2]; field_simp
    rw [ex]; linarith
  · have hn0 := (hPot.2.2.2.2.2.2.2.2.2.2.2).1
    simp only [hn0, hell0, one_mul, pow_one, inv_one, mul_one]
    rw [Ad.XL.σb_eq, ← Real.exp_nat_mul]
    have hE : Real.exp (Fintype.card J * c.β) ≤ eb := C.heb
    have hA : (c.ω1 ^ (2 * nc.q π)) ^ Fintype.card J * NP ρ A.act W (nc.q π) (G π) (init ι J (V × Λ)) ≤
        (ω * nc.N π) ^ (2 * nc.q π) := by
      have h1 : (c.ω1 ^ (2 * nc.q π)) ^ Fintype.card J ≤ ω ^ (2 * nc.q π) := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) C.hω _
      have h2 : NP ρ A.act W (nc.q π) (G π) (init ι J (V × Λ)) ≤ nc.N π ^ (2 * nc.q π) := hNPi ▸ C.GN π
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

lemma potZ (t : P → ℝ) (ht : ∀ π, 0 < t π) :
    Pot A (LZt ρ A.act W nc.q G t) (zOf nc ω eb t) := by
  have hPot := Ad.specPot Y A.act (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  have h := hPot.2.2.2.2.2.2.2.2.2.1 univ _ _ fun π _ => C.potZ1 t ht π
  exact (C.hP Y A (fun j a l => (C.hg0' j a l).le) (fun j a l => (C.hg1' j a l).le)
    (fun j a l => (C.D.P0_pos j a l).le) C.D.P0_sum).2.1 _ _ h

end Ctx

end C

end Mldsa.LawG.Lb.XL
