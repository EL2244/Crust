import Graupel.Proof.GLawGLXPair
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Lb.XL
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep Tame Test Unt RejC QQ NQ ell aI nI StepC NormC NormOK zOf Good)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

lemma sq_ratio (a b : ℝ) (hb : b ≠ 0) : (a - b) ^ 2 / b = b * (a / b - 1) ^ 2 := by
  field_simp
  try ring

lemma rho_algL {T : Type} (s : Finset T) (w a b e e' : T → ℝ) {Δ η K E : ℝ}
    (hw : ∀ t ∈ s, 0 ≤ w t) (ha : ∀ t ∈ s, 0 < a t) (hb : ∀ t ∈ s, 0 < b t) (hΔ : |Δ| ≤ η) (hη : η ≤ 1)
    (hm : 1 ≤ ∑ t ∈ s, w t * (a t + b t)) (hee : 0 ≤ ∑ t ∈ s, w t * (e t + e' t))
    (hE : ∑ t ∈ s, w t * (a t + e t + (b t + e' t)) - 1 ≤ E)
    (hK : ∑ t ∈ s, w t * (e t ^ 2 / a t + e' t ^ 2 / b t) ≤ K) :
    ∑ t ∈ s, w t * (a t * ((1 + Δ) * ((a t + e t) / a t) - 1) ^ 2 +
        b t * ((1 + Δ) * ((b t + e' t) / b t) - 1) ^ 2) ≤ Δ ^ 2 + (1 + η) ^ 2 * K + 4 * η * E := by
  have e0 : ∀ t ∈ s, w t * (a t * ((1 + Δ) * ((a t + e t) / a t) - 1) ^ 2 +
        b t * ((1 + Δ) * ((b t + e' t) / b t) - 1) ^ 2) =
      Δ ^ 2 * (w t * (a t + b t)) + 2 * Δ * (1 + Δ) * (w t * (e t + e' t)) +
        (1 + Δ) ^ 2 * (w t * (e t ^ 2 / a t + e' t ^ 2 / b t)) := fun t ht => by
    have := (ha t ht).ne'; have := (hb t ht).ne'
    field_simp; ring
  rw [sum_congr rfl e0, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  set M := ∑ t ∈ s, w t * (a t + b t)
  set E1 := ∑ t ∈ s, w t * (e t + e' t)
  set κ := ∑ t ∈ s, w t * (e t ^ 2 / a t + e' t ^ 2 / b t)
  have hκ0 : 0 ≤ κ := sum_nonneg fun t ht => mul_nonneg (hw t ht)
    (add_nonneg (div_nonneg (sq_nonneg _) (ha t ht).le) (div_nonneg (sq_nonneg _) (hb t ht).le))
  have hX : M + E1 - 1 ≤ E := by
    have : ∑ t ∈ s, w t * (a t + e t + (b t + e' t)) = M + E1 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
    linarith
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hΔ
  obtain ⟨h1, h2⟩ := abs_le.1 hΔ
  have hΔ2 : Δ ^ 2 ≤ η ^ 2 := by nlinarith
  have hA : Δ ^ 2 * M ≤ Δ ^ 2 + η ^ 2 * (M - 1) := by nlinarith [sq_nonneg Δ]
  have hB : 2 * Δ * (1 + Δ) * E1 ≤ 2 * η * (1 + η) * E1 := by
    have : Δ * (1 + Δ) ≤ η * (1 + η) := by nlinarith
    nlinarith
  have hC : (1 + Δ) ^ 2 * κ ≤ (1 + η) ^ 2 * K := by
    have : (1 + Δ) ^ 2 ≤ (1 + η) ^ 2 := by nlinarith
    nlinarith
  have hD : η ^ 2 * (M - 1) + 2 * η * (1 + η) * E1 ≤ 4 * η * E := by
    have : η ^ 2 ≤ 4 * η := by nlinarith
    have : 2 * η * (1 + η) ≤ 4 * η := by nlinarith
    nlinarith
  linarith

noncomputable def Xf (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (W : J → V × Λ → (ι → ℝ) → ℝ)
    (e e' : J → V × Λ → Ξ → ℝ) (s : St ι J (V × Λ)) : ℝ :=
  EX S fun ξ => lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ)) (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ *
    (lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ)
        (fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ) s ξ /
      lik S ρ A (fun j b ξ => aI ρ A.act j b (S.x ξ)) (fun j b ξ => bW ρ A.act W j b (S.x ξ)) s ξ - 1) ^ 2

section C

variable {S : Source Ξ ι} {ρ cap gb η1 m0 v0 η μ ω eb mc : ℝ} {A : Tests Y V Λ Ξ}
  {W : J → V × Λ → (ι → ℝ) → ℝ} {e e' : J → V × Λ → Ξ → ℝ} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ cap gb η1 m0 v0 η μ ω eb mc A W e e' c P nc G tc tt)
include C

set_option maxHeartbeats 1000000 in
theorem rhoInc :
    Inc A (fun s => (RR S ρ A W e e' s - PP ρ A.act W (S.F ρ) s) ^ 2 / PP ρ A.act W (S.F ρ) s)
      (Fintype.card J * (((1 + η) ^ 2 * c.m2r + 4 * η * c.m2c) * zOf nc ω eb tc))
      (((1 + η) ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π)) := by
  obtain ⟨ΛZ, hZs, hZn, hZd, hZi⟩ := C.potZ tc C.tc_pos
  have hAd := Ad.specPot Y A.act (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  have hη0 := C.η_nn
  have hμ0 := C.μ_nn
  set ai : J → V × Λ → Ξ → ℝ := fun j b ξ => aI ρ A.act j b (S.x ξ) with hai
  set bi : J → V × Λ → Ξ → ℝ := fun j b ξ => bW ρ A.act W j b (S.x ξ) with hbi
  set ar : J → V × Λ → Ξ → ℝ := fun j b ξ => aI ρ A.act j b (S.x ξ) + e j b ξ with har
  set br : J → V × Λ → Ξ → ℝ := fun j b ξ => bW ρ A.act W j b (S.x ξ) + e' j b ξ with hbr
  set k1 := (1 + η) ^ 2 * c.m1r + 4 * η * c.m1c with hk1
  set k2 := (1 + η) ^ 2 * c.m2r + 4 * η * c.m2c with hk2
  have hk10 : 0 ≤ k1 := by rw [hk1]; have := C.m1r; have := C.m1c; positivity
  have hk20 : 0 ≤ k2 := by rw [hk2]; have := C.m2r; have := C.m2c; positivity
  set T := ∑ π, tc π with hT
  have hT0 : 0 ≤ T := sum_nonneg fun π _ => (C.tc_pos π).le
  have hip : ∀ s ξ, 0 < lik S ρ A ai bi s ξ := fun s ξ => C.lik_i_pos s ξ
  have ratio_acc : ∀ s j b, s.1 j = none → ∀ z ξ,
      lik S ρ A ar br (accU Y s j b z) ξ / lik S ρ A ai bi (accU Y s j b z) ξ =
        lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (ar j b ξ / ai j b ξ) := by
    intro s j b hs z ξ
    rw [C.lik_acc ar br s j b hs z ξ, C.lik_acc ai bi s j b hs z ξ]
    have := hip s ξ
    have := C.aI_pos j b (S.x ξ)
    have := C.hg0' j b.1 b.2
    have := C.hn j b (accU Y s j b z).2 (S.x ξ)
    simp only [hai, har]
    field_simp
  have ratio_rej : ∀ s j b, s.1 j = none → ∀ ξ,
      lik S ρ A ar br (rejU s j b) ξ / lik S ρ A ai bi (rejU s j b) ξ =
        lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (br j b ξ / bi j b ξ) := by
    intro s j b hs ξ
    rw [C.lik_rej ar br s j b hs ξ, C.lik_rej ai bi s j b hs ξ]
    have := hip s ξ
    have := C.D.b_pos j b ξ
    have : 0 < 1 - A.g j b.1 b.2 := by linarith [C.hg1' j b.1 b.2]
    simp only [hbi, hbr]
    field_simp
  have hXacc : ∀ s j b, s.1 j = none → ∀ z, Xf S ρ A W e e' (accU Y s j b z) =
      EX S (fun ξ => lik S ρ A ai bi (accU Y s j b z) ξ *
        (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (ar j b ξ / ai j b ξ) - 1) ^ 2) :=
    fun s j b hs z => EX_congr S fun ξ => by rw [ratio_acc s j b hs z ξ]
  have hXrej : ∀ s j b, s.1 j = none → Xf S ρ A W e e' (rejU s j b) =
      EX S (fun ξ => lik S ρ A ai bi (rejU s j b) ξ *
        (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (br j b ξ / bi j b ξ) - 1) ^ 2) :=
    fun s j b hs => EX_congr S fun ξ => by rw [ratio_rej s j b hs ξ]
  have hXm : ∀ d, Measurable fun y => Xf S ρ A W e e' (d, y) := fun d => by
    unfold Xf
    refine EX_meas S fun ξ => ?_
    have h1 := C.lik_meas ai bi d ξ
    have h2 := C.lik_meas ar br d ξ
    exact h1.mul (((h2.div h1).sub measurable_const).pow_const 2)
  have hXi : ∀ s j b, s.1 j = none → Integrable (fun z => Xf S ρ A W e e' (accU Y s j b z)) (gaussian ι) := by
    intro s j b hs
    simp_rw [hXacc s j b hs]
    exact (C.estep_core ai bi s j b hs _ (fun _ => 0)).1
  have hstepX : ∀ s j a, s.1 j = none → EstepL A (Xf S ρ A W e e') s j a ≤ Xf S ρ A W e e' s + k1 * (1 + μ + T) + k2 * ΛZ s := by
    intro s j a hs
    have core := C.estepL_core ai bi s j a hs
      (fun l ξ => (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (ar j (a, l) ξ / ai j (a, l) ξ) - 1) ^ 2)
      (fun l ξ => (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (br j (a, l) ξ / bi j (a, l) ξ) - 1) ^ 2)
      (Xf S ρ A W e e') (fun l z => hXacc s j (a, l) hs z) (fun l => hXrej s j (a, l) hs)
    rw [core]
    obtain ⟨Φr, hΦr, hΦrx⟩ := C.D.rho j a
    obtain ⟨Φc, hΦc, hΦcx⟩ := C.D.clip j a
    have hpt : ∀ ξ, ∑ l, A.P0 j a l *
        (ai j (a, l) ξ * (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (ar j (a, l) ξ / ai j (a, l) ξ) - 1) ^ 2 +
          bi j (a, l) ξ * (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (br j (a, l) ξ / bi j (a, l) ξ) - 1) ^ 2) ≤
        (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ - 1) ^ 2 + (1 + η) ^ 2 * smooth ρ Φr (S.x ξ) +
          4 * η * smooth ρ Φc (S.x ξ) := fun ξ => by
      have hΔ : |lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ - 1| ≤ η := by
        have hp := hip s ξ
        obtain ⟨b1, b2⟩ := C.lik_bounds s ξ
        rw [abs_le]
        constructor
        · have : 1 - η ≤ lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ := by rw [le_div_iff₀ hp]; linarith
          linarith
        · have : lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ ≤ 1 + η := by rw [div_le_iff₀ hp]; linarith
          linarith
      have key := rho_algL univ (fun l => A.P0 j a l) (fun l => ai j (a, l) ξ) (fun l => bi j (a, l) ξ)
        (fun l => e j (a, l) ξ) (fun l => e' j (a, l) ξ) (Δ := lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ - 1)
        (η := η) (K := smooth ρ Φr (S.x ξ)) (E := smooth ρ Φc (S.x ξ))
        (fun l _ => (C.D.P0_pos j a l).le) (fun l _ => C.aI_pos j (a, l) (S.x ξ))
        (fun l _ => C.D.b_pos j (a, l) ξ) hΔ C.η_lt.le (C.D.mass_ge j a ξ) (C.D.ee_nonneg j a ξ)
        (hΦcx ξ) (hΦrx ξ)
      simp only [add_sub_cancel] at key
      exact key
    have h1 : EX S (fun ξ => lik S ρ A ai bi s ξ * ∑ l, A.P0 j a l *
        (ai j (a, l) ξ * (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (ar j (a, l) ξ / ai j (a, l) ξ) - 1) ^ 2 +
          bi j (a, l) ξ * (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ * (br j (a, l) ξ / bi j (a, l) ξ) - 1) ^ 2)) ≤
        EX S (fun ξ => lik S ρ A ai bi s ξ * (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ - 1) ^ 2 +
          (1 + η) ^ 2 * (lik S ρ A ai bi s ξ * smooth ρ Φr (S.x ξ)) +
          4 * η * (lik S ρ A ai bi s ξ * smooth ρ Φc (S.x ξ))) := by
      refine EX_mono S fun ξ => ?_
      have := mul_le_mul_of_nonneg_left (hpt ξ) (hip s ξ).le
      nlinarith
    rw [EX_add, EX_add, EX_mul, EX_mul] at h1
    have p1 := C.pair_le s j hs hΦr tc C.tc_pos
    have p2 := C.pair_le s j hs hΦc tc C.tc_pos
    have hEW := C.EW_hi s.1
    have hZ := hZd s
    have q1 : EX S (fun ξ => lik S ρ A ai bi s ξ * smooth ρ Φr (S.x ξ)) ≤ c.m1r * (1 + μ + T) + c.m2r * ΛZ s := by
      have := mul_le_mul_of_nonneg_left hZ C.m2r
      have := mul_le_mul_of_nonneg_left (show EWd W s.1 + T ≤ 1 + μ + T by linarith) C.m1r
      linarith
    have q2 : EX S (fun ξ => lik S ρ A ai bi s ξ * smooth ρ Φc (S.x ξ)) ≤ c.m1c * (1 + μ + T) + c.m2c * ΛZ s := by
      have := mul_le_mul_of_nonneg_left hZ C.m2c
      have := mul_le_mul_of_nonneg_left (show EWd W s.1 + T ≤ 1 + μ + T by linarith) C.m1c
      linarith
    have r1 := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ (1 + η) ^ 2)
    have r2 := mul_le_mul_of_nonneg_left q2 (by positivity : (0 : ℝ) ≤ 4 * η)
    have eX : Xf S ρ A W e e' s = EX S (fun ξ => lik S ρ A ai bi s ξ * (lik S ρ A ar br s ξ / lik S ρ A ai bi s ξ - 1) ^ 2) := rfl
    rw [← eX] at h1
    rw [hk1, hk2]
    nlinarith
  have nfa : ∀ (s : St ι J (V × Λ)) (j : J) (b : V × Λ), s.1 j = none → ∀ z : ι → ℝ,
      ((nfree (accU Y s j b z).1 : ℕ) : ℝ) = nfree s.1 - 1 := fun s j b hs z => by
    have := Ad.Upd.nfree_upd s.1 j hs (b, true)
    simp only [accU]
    have e : (nfree (Function.update s.1 j (some (b, true))) : ℝ) + 1 = nfree s.1 := by exact_mod_cast this
    linarith
  have nfr : ∀ (s : St ι J (V × Λ)) (j : J) (b : V × Λ), s.1 j = none →
      ((nfree (rejU s j b).1 : ℕ) : ℝ) = nfree s.1 - 1 := fun s j b hs => by
    have := Ad.Upd.nfree_upd s.1 j hs (b, false)
    simp only [rejU]
    have e : (nfree (Function.update s.1 j (some (b, false))) : ℝ) + 1 = nfree s.1 := by exact_mod_cast this
    linarith
  refine ⟨fun s => Xf S ρ A W e e' s + (nfree s.1 : ℝ) * (k2 * ΛZ s), fun d => ?_, fun s j b hs => ?_,
    fun s j a hs => ?_, fun s => ?_, ?_⟩
  · exact (hXm d).add (((hZs.meas d).const_mul k2).const_mul ((nfree d : ℕ) : ℝ))
  · refine (hXi s j b hs).add ?_
    simp only [nfa s j b hs]
    exact ((hZs.int s j b hs).const_mul k2).const_mul _
  · have hm : 1 ≤ (nfree s.1 : ℝ) := by
      have : 0 < nfree s.1 := by
        unfold nfree
        exact card_pos.2 ⟨j, by simp [hs]⟩
      exact_mod_cast this
    have hZst := hZs.le s j a hs
    have hXst := hstepX s j a hs
    have e : EstepL A (fun s => Xf S ρ A W e e' s + (nfree s.1 : ℝ) * (k2 * ΛZ s)) s j a =
        EstepL A (Xf S ρ A W e e') s j a + ((nfree s.1 : ℝ) - 1) * k2 * EstepL A ΛZ s j a := by
      rw [estepL_eq, estepL_eq, estepL_eq, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      simp only [nfa s j (a, l) hs, nfr s j (a, l) hs]
      rw [integral_add (hXi s j (a, l) hs) (((hZs.int s j (a, l) hs).const_mul k2).const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [e]
    have h3 : ((nfree s.1 : ℝ) - 1) * k2 * EstepL A ΛZ s j a ≤ ((nfree s.1 : ℝ) - 1) * k2 * ΛZ s := by
      have : 0 ≤ ((nfree s.1 : ℝ) - 1) * k2 := mul_nonneg (by linarith) hk20
      simpa using mul_le_mul_of_nonneg_left (by simpa using hZst) this
    nlinarith
  · have := mul_nonneg (Nat.cast_nonneg (nfree s.1) : (0 : ℝ) ≤ nfree s.1)
      (mul_nonneg hk20 (hZn s))
    have hP := C.Pf_pos s
    have hcs := EX_cs S (a := lik S ρ A ar br s) (b := lik S ρ A ai bi s) fun ξ => hip s ξ
    have eq1 : EX S (fun ξ => (lik S ρ A ar br s ξ - lik S ρ A ai bi s ξ) ^ 2 / lik S ρ A ai bi s ξ) = Xf S ρ A W e e' s := by
      unfold Xf
      refine EX_congr S fun ξ => ?_
      exact sq_ratio _ _ (hip s ξ).ne'
    rw [eq1, ← C.Pf_eq s] at hcs
    have hR : RR S ρ A W e e' s = EX S (lik S ρ A ar br s) := rfl
    rw [← hR] at hcs
    have : (RR S ρ A W e e' s - PP ρ A.act W (S.F ρ) s) ^ 2 / PP ρ A.act W (S.F ρ) s ≤ Xf S ρ A W e e' s := by
      rw [div_le_iff₀ hP]; linarith
    linarith
  · have hX0 : Xf S ρ A W e e' (init ι J (V × Λ)) = 0 := by
      unfold Xf
      rw [EX_congr S (g := fun _ => (0 : ℝ)) fun ξ => by rw [C.lik_init, C.lik_init]; norm_num]
      exact EX_const S 0
    have hn0 := (hAd.2.2.2.2.2.2.2.2.2.2.2).1
    simp only [hX0, hn0, zero_add]
    have := mul_le_mul_of_nonneg_left hZi hk20
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hn]

end Ctx

end C

end Mldsa.LawG.Lb.XL
