import Graupel.Proof.Rejection.AdLik
import Graupel.Proof.Rejection.AdXLik
import Graupel.Proof.Rejection.LSpec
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

section EX
variable (S : Source Ξ ι)

noncomputable def EX (f : Ξ → ℝ) : ℝ := ∑ ξ, S.w ξ * f ξ

lemma EX_add (f g : Ξ → ℝ) : EX S (fun ξ => f ξ + g ξ) = EX S f + EX S g := by
  simp only [EX, mul_add, sum_add_distrib]
lemma EX_sub (f g : Ξ → ℝ) : EX S (fun ξ => f ξ - g ξ) = EX S f - EX S g := by
  simp only [EX, mul_sub, sum_sub_distrib]
lemma EX_mul (c : ℝ) (f : Ξ → ℝ) : EX S (fun ξ => c * f ξ) = c * EX S f := by
  simp only [EX, mul_sum]; exact sum_congr rfl fun ξ _ => by ring
lemma EX_const (c : ℝ) : EX S (fun _ => c) = c := by
  simp only [EX, ← sum_mul, S.sum_w, one_mul]
lemma EX_mono {f g : Ξ → ℝ} (h : ∀ ξ, f ξ ≤ g ξ) : EX S f ≤ EX S g :=
  sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (h _) (S.w_nonneg ξ)
lemma EX_nonneg {f : Ξ → ℝ} (h : ∀ ξ, 0 ≤ f ξ) : 0 ≤ EX S f :=
  sum_nonneg fun ξ _ => mul_nonneg (S.w_nonneg ξ) (h _)
lemma EX_pos {f : Ξ → ℝ} (h : ∀ ξ, 0 < f ξ) : 0 < EX S f := by
  obtain ⟨ξ, -, hξ⟩ : ∃ ξ ∈ (univ : Finset Ξ), 0 < S.w ξ := by
    by_contra hc
    push_neg at hc
    have := sum_nonpos hc
    rw [S.sum_w] at this
    linarith
  exact sum_pos' (fun ξ _ => mul_nonneg (S.w_nonneg ξ) (h _).le) ⟨ξ, mem_univ _, mul_pos hξ (h _)⟩
lemma EX_congr {f g : Ξ → ℝ} (h : ∀ ξ, f ξ = g ξ) : EX S f = EX S g := by
  simp only [EX, h]
lemma EX_meas {f : (ι → ℝ) → Ξ → ℝ} (h : ∀ ξ, Measurable fun y => f y ξ) :
    Measurable fun y => EX S (f y) :=
  Finset.measurable_sum _ fun ξ _ => (h _).const_mul _
lemma EX_integrable {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → Ξ → ℝ}
    (h : ∀ ξ, Integrable (fun t => f t ξ) μ) : Integrable (fun t => EX S (f t)) μ :=
  integrable_finsetSum _ fun ξ _ => (h _).const_mul _
lemma EX_integral {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → Ξ → ℝ}
    (h : ∀ ξ, Integrable (fun t => f t ξ) μ) :
    ∫ t, EX S (f t) ∂μ = EX S fun ξ => ∫ t, f t ξ ∂μ := by
  simp only [EX]
  rw [integral_finsetSum _ fun ξ _ => (h _).const_mul _]
  exact sum_congr rfl fun ξ _ => integral_const_mul _ _

lemma EX_cs {a b : Ξ → ℝ} (hb : ∀ ξ, 0 < b ξ) :
    (EX S a - EX S b) ^ 2 ≤ EX S b * EX S (fun ξ => (a ξ - b ξ) ^ 2 / b ξ) := by
  rw [← EX_sub]
  unfold EX
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ξ _ => mul_nonneg (S.w_nonneg ξ) (hb _).le)
    (fun ξ _ => mul_nonneg (S.w_nonneg ξ) (div_nonneg (sq_nonneg _) (hb _).le)) fun ξ _ => ?_
  have h0 := hb ξ
  apply le_of_eq
  field_simp
  try ring

end EX

lemma lik_eq (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (al be : J → V × Λ → Ξ → ℝ)
    (s : St ι J (V × Λ)) (ξ : Ξ) :
    lik S ρ A al be s ξ =
      Ad.lik ρ A.act (fun j b _ => al j b ξ) (fun j b _ => be j b ξ) s (S.x ξ) := by
  unfold lik Ad.lik
  refine prod_congr rfl fun j _ => ?_
  rcases s.1 j with _ | ⟨b, _ | _⟩ <;> rfl

noncomputable def fac (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (al be : J → V × Λ → Ξ → ℝ)
    (y : ι → ℝ) (j : J) (o : Option ((V × Λ) × Bool)) (ξ : Ξ) : ℝ :=
  match o with
  | none => 1
  | some (b, true) => al j b ξ / A.g j b.1 b.2 * nI ρ A.act j b y (S.x ξ)
  | some (b, false) => be j b ξ / (1 - A.g j b.1 b.2)

lemma lik_fac (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (al be : J → V × Λ → Ξ → ℝ)
    (s : St ι J (V × Λ)) (ξ : Ξ) : lik S ρ A al be s ξ = ∏ j, fac S ρ A al be s.2 j (s.1 j) ξ := rfl

structure Ctx (S : Source Ξ ι) (ρ cap gb η1 m0 v0 η μ ω eb mc : ℝ) (A : Tests Y V Λ Ξ)
    (W : J → V × Λ → (ι → ℝ) → ℝ) (e e' : J → V × Λ → Ξ → ℝ) (c : StepC) (P : Type) [Fintype P]
    (nc : NormC P) (G : P → (ι → ℝ) → ℝ) (tc tt : P → ℝ) : Prop where
  hP : Lb.SpecPot Ξ ι J V Λ
  hLin : SpecLin ι J (V × Λ)
  hPr : Lb.SpecPrim ι J (V × Λ)
  hI : Lb.SpecIdeal Ξ ι J (V × Λ)
  D : Dom S ρ cap gb η1 m0 v0 A W e e' c
  tame : ∀ π, Tame (G π)
  F_eq : ∀ y, S.F ρ y = 1 + ∑ π, G π y
  q_pos : ∀ π, 1 ≤ nc.q π
  N_pos : ∀ π, 0 < nc.N π
  GN : ∀ π, ∫ y, G π y ^ (2 * nc.q π) ∂(gaussian ι) ≤ nc.N π ^ (2 * nc.q π)
  η1_nn : 0 ≤ η1
  η1c : (1 + η1) ^ Fintype.card J ≤ 1 + η
  η_lt : η < 1
  μ1_nn : 0 ≤ c.μ1
  hμ : (1 + c.μ1) ^ Fintype.card J ≤ 1 + μ
  hω : c.ω1 ^ Fintype.card J ≤ ω
  β_nn : 0 ≤ c.β
  heb : Real.exp (Fintype.card J * c.β) ≤ eb
  m0_nn : 0 ≤ m0
  v0_nn : 0 ≤ v0
  m1c : 0 ≤ c.m1c
  m2c : 0 ≤ c.m2c
  m1r : 0 ≤ c.m1r
  m2r : 0 ≤ c.m2r
  m1t : 0 ≤ c.m1t
  m2t : 0 ≤ c.m2t
  tc_pos : ∀ π, 0 < tc π
  tt_pos : ∀ π, 0 < tt π
  tc_lt : μ + ∑ π, tc π < 1
  mc_nn : 0 ≤ mc
  hmc : c.m1c * (1 + η) * (1 - μ + ∑ π, tc π) ≤ mc * (1 - η) * (1 - μ - ∑ π, tc π)

section C

variable {S : Source Ξ ι} {ρ cap gb η1 m0 v0 η μ ω eb mc : ℝ} {A : Tests Y V Λ Ξ}
  {W : J → V × Λ → (ι → ℝ) → ℝ} {e e' : J → V × Λ → Ξ → ℝ} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ cap gb η1 m0 v0 η μ ω eb mc A W e e' c P nc G tc tt)
include C

lemma ρ_pos : 0 < ρ := C.D.fam.ρ_pos
lemma ρ_lt : ρ < 1 := C.D.fam.ρ_lt
lemma hρ2 : ρ ^ 2 < 1 := by nlinarith [C.ρ_pos, C.ρ_lt]
lemma hg0 : ∀ j b, 0 < A.act.g j b := C.D.fam.g_pos
lemma hg1 : ∀ j b, A.act.g j b < 1 := C.D.fam.g_lt
lemma hg0' : ∀ j a l, 0 < A.g j a l := fun j a l => C.D.fam.g_pos j (a, l)
lemma hg1' : ∀ j a l, A.g j a l < 1 := fun j a l => C.D.fam.g_lt j (a, l)

lemma hn : ∀ j b y x, 0 < nI ρ A.act j b y x := (Ad.specLik Y ρ A.act C.hρ2 C.hg0 C.hg1).1

lemma hnI : ∀ (s : St ι J (V × Λ)) j b x,
    Integrable (fun z => nI ρ A.act j b (accU Y s j b z).2 x) (gaussian ι) ∧
      ∫ z, nI ρ A.act j b (accU Y s j b z).2 x ∂(gaussian ι) = 1 :=
  (Ad.specLik Y ρ A.act C.hρ2 C.hg0 C.hg1).2.2.1

lemma lik_meas (al be : J → V × Λ → Ξ → ℝ) (d : Dst J (V × Λ)) (ξ : Ξ) :
    Measurable fun y => lik S ρ A al be (d, y) ξ := by
  simp only [lik_eq]
  exact ((Ad.specLik Y ρ A.act C.hρ2 C.hg0 C.hg1).2.2.2 (fun j b _ => al j b ξ)
    (fun j b _ => be j b ξ)).2.1 d (S.x ξ)

lemma lik_init (al be : J → V × Λ → Ξ → ℝ) (ξ : Ξ) : lik S ρ A al be (init ι J (V × Λ)) ξ = 1 := by
  rw [lik_eq]
  exact ((Ad.specLik Y ρ A.act C.hρ2 C.hg0 C.hg1).2.2.2 (fun j b _ => al j b ξ)
    (fun j b _ => be j b ξ)).1 (S.x ξ)

lemma lik_acc (al be : J → V × Λ → Ξ → ℝ) (s : St ι J (V × Λ)) (j : J) (b : V × Λ)
    (hs : s.1 j = none) (z : ι → ℝ) (ξ : Ξ) : lik S ρ A al be (accU Y s j b z) ξ =
      lik S ρ A al be s ξ * (al j b ξ / A.g j b.1 b.2 * nI ρ A.act j b (accU Y s j b z).2 (S.x ξ)) := by
  simp only [lik_eq]
  exact (((Ad.specLik Y ρ A.act C.hρ2 C.hg0 C.hg1).2.2.2 (fun j b _ => al j b ξ)
    (fun j b _ => be j b ξ)).2.2 s j b hs (S.x ξ)).1 z

lemma lik_rej (al be : J → V × Λ → Ξ → ℝ) (s : St ι J (V × Λ)) (j : J) (b : V × Λ)
    (hs : s.1 j = none) (ξ : Ξ) : lik S ρ A al be (rejU s j b) ξ =
      lik S ρ A al be s ξ * (be j b ξ / (1 - A.g j b.1 b.2)) := by
  simp only [lik_eq]
  exact (((Ad.specLik Y ρ A.act C.hρ2 C.hg0 C.hg1).2.2.2 (fun j b _ => al j b ξ)
    (fun j b _ => be j b ξ)).2.2 s j b hs (S.x ξ)).2

lemma η_nn : 0 ≤ η := by
  have h1 : (1 : ℝ) ≤ (1 + η1) ^ Fintype.card J := one_le_pow₀ (by linarith [C.η1_nn])
  linarith [C.η1c]

lemma μ_nn : 0 ≤ μ := by
  have h1 : (1 : ℝ) ≤ (1 + c.μ1) ^ Fintype.card J := one_le_pow₀ (by linarith [C.μ1_nn])
  linarith [C.hμ]

lemma ω_ge : 1 ≤ ω := (one_le_pow₀ C.D.one_le).trans C.hω

lemma μ_lt : μ < 1 := by
  have : 0 ≤ ∑ π, tc π := sum_nonneg fun π _ => (C.tc_pos π).le
  linarith [C.tc_lt]

lemma EW (d : Dst J (V × Λ)) : |EWd W d - 1| ≤ μ := by
  have h := (C.hLin Y ρ A.act W C.D.fam).2.2.2.2 c.μ1 C.μ1_nn C.D.W_mean d
  linarith [C.hμ]

lemma EW_lo (d : Dst J (V × Λ)) : 1 - μ ≤ EWd W d := by linarith [(abs_le.1 (C.EW d)).1]
lemma EW_hi (d : Dst J (V × Λ)) : EWd W d ≤ 1 + μ := by linarith [(abs_le.1 (C.EW d)).2]

lemma F_fun : S.F ρ = fun y => 1 + ∑ π, G π y := funext C.F_eq

lemma aI_pos (j : J) (b : V × Λ) (x : ι → ℝ) : 0 < aI ρ A.act j b x :=
  mul_pos (C.hg0 j b) (Real.exp_pos _)

lemma fac_i_pos (y : ι → ℝ) (j : J) (o : Option ((V × Λ) × Bool)) (ξ : Ξ) :
    0 < fac S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ)) (fun j b ξ => bW ρ A.act W j b (S.x ξ))
      y j o ξ := by
  rcases o with _ | ⟨b, _ | _⟩
  · simp [fac]
  · exact div_pos (C.D.b_pos j b ξ) (by linarith [C.hg1' j b.1 b.2])
  · exact mul_pos (div_pos (C.aI_pos j b _) (C.hg0' j b.1 b.2)) (C.hn j b y _)

lemma lik_i_pos (s : St ι J (V × Λ)) (ξ : Ξ) :
    0 < lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ)) (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ :=
  prod_pos fun j _ => C.fac_i_pos s.2 j (s.1 j) ξ

lemma η1_le : η1 * Fintype.card J ≤ η := by
  have := one_add_mul_le_pow (by linarith [C.η1_nn] : (-2 : ℝ) ≤ η1) (Fintype.card J)
  linarith [C.η1c]

lemma fac_r_bounds (y : ι → ℝ) (j : J) (o : Option ((V × Λ) × Bool)) (ξ : Ξ) :
    (1 - η1) * fac S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
        (fun j b ξ => bW ρ A.act W j b (S.x ξ)) y j o ξ ≤
      fac S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ)
        (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) y j o ξ ∧
    fac S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ)
        (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) y j o ξ ≤
      (1 + η1) * fac S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
        (fun j b ξ => bW ρ A.act W j b (S.x ξ)) y j o ξ := by
  rcases o with _ | ⟨b, _ | _⟩
  · simp only [fac]; constructor <;> linarith [C.η1_nn]
  · have hg : 0 < 1 - A.g j b.1 b.2 := by linarith [C.hg1' j b.1 b.2]
    have h := abs_le.1 (C.D.rel_r j b ξ)
    simp only [fac]
    constructor
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hg.le
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hg.le
  · have hg := C.hg0' j b.1 b.2
    have hnn := C.hn j b y (S.x ξ)
    have h := abs_le.1 (C.D.rel_a j b ξ)
    have hk : 0 < nI ρ A.act j b y (S.x ξ) / A.g j b.1 b.2 := div_pos hnn hg
    simp only [fac]
    constructor
    · have e1 : (1 - η1) * (aI ρ A.act j b (S.x ξ) / A.g j b.1 b.2 * nI ρ A.act j b y (S.x ξ)) =
          ((1 - η1) * aI ρ A.act j b (S.x ξ)) * (nI ρ A.act j b y (S.x ξ) / A.g j b.1 b.2) := by ring
      have e2 : (aI ρ A.act j b (S.x ξ) + e j b ξ) / A.g j b.1 b.2 * nI ρ A.act j b y (S.x ξ) =
          (aI ρ A.act j b (S.x ξ) + e j b ξ) * (nI ρ A.act j b y (S.x ξ) / A.g j b.1 b.2) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by linarith) hk.le
    · have e1 : (1 + η1) * (aI ρ A.act j b (S.x ξ) / A.g j b.1 b.2 * nI ρ A.act j b y (S.x ξ)) =
          ((1 + η1) * aI ρ A.act j b (S.x ξ)) * (nI ρ A.act j b y (S.x ξ) / A.g j b.1 b.2) := by ring
      have e2 : (aI ρ A.act j b (S.x ξ) + e j b ξ) / A.g j b.1 b.2 * nI ρ A.act j b y (S.x ξ) =
          (aI ρ A.act j b (S.x ξ) + e j b ξ) * (nI ρ A.act j b y (S.x ξ) / A.g j b.1 b.2) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by linarith) hk.le

lemma lik_bounds (s : St ι J (V × Λ)) (ξ : Ξ) :
    (1 - η) * lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
        (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ ≤
      lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ)
        (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) s ξ ∧
    lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ)
        (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) s ξ ≤
      (1 + η) * lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ))
        (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ := by
  have hpos := C.lik_i_pos s ξ
  have fb := fun j => C.fac_r_bounds s.2 j (s.1 j) ξ
  have fi := fun j => C.fac_i_pos s.2 j (s.1 j) ξ
  rw [lik_fac, lik_fac] at *
  have hnη := C.η1_le
  have hη0 := C.η_nn
  by_cases hJ : Fintype.card J = 0
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 hJ
    simp only [univ_eq_empty, prod_empty]
    constructor <;> linarith
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hJ
  have hη1'' : η1 ≤ 1 := by nlinarith [C.η_lt]
  constructor
  · · have hn1' : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hJ
      have hη1' : η1 ≤ 1 := by nlinarith [C.η_lt]
      have hlow := Ad.XL.pow_mul_le_prod (fun j => mul_nonneg (by linarith) (fi j).le)
        fun j => (fb j).1
      have hb2 : 1 + (Fintype.card J : ℝ) * (-η1) ≤ (1 + -η1) ^ Fintype.card J :=
        one_add_mul_le_pow (by linarith) _
      have : 1 - η ≤ (1 - η1) ^ Fintype.card J := by
        rw [← sub_eq_add_neg] at hb2; nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right this hpos.le) hlow
  · have hr : ∀ j, 0 ≤ fac S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ)
        (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) s.2 j (s.1 j) ξ := fun j => by
      have := (fb j).1
      have := fi j
      have : 0 ≤ 1 - η1 := by linarith
      nlinarith
    have hup := Ad.XL.prod_le_pow_mul hr fun j => (fb j).2
    exact hup.trans (mul_le_mul_of_nonneg_right C.η1c hpos.le)

end Ctx

end C

end Mldsa.LawG.Lb.XL
