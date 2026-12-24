import Moulin.Proof.Renyi.AdXPot

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

noncomputable def Xf (S : Src Ξ ι) (ρ Smax cap gb ρ0 : ℝ) (A : Acts Y V) (s : St ι J V) : ℝ :=
  S.Ex fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
    (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
      lik ρ A (aI ρ A) (bI ρ Smax gb A) s x - 1) ^ 2

section C

variable {S : Src Ξ ι} {ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ} {A : Acts Y V} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P nc G tc tt)
include C

lemma lik_i_pos' (s : St ι J V) (x : ι → ℝ) : 0 < lik ρ A (aI ρ A) (bI ρ Smax gb A) s x :=
  lik_i_pos C.gate C.W C.cb_lt C.gb_lt C.hn s x

lemma ratio_abs (s : St ι J V) (x : ι → ℝ) :
    |lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
      lik ρ A (aI ρ A) (bI ρ Smax gb A) s x - 1| ≤ η := by
  have hp := C.lik_i_pos' s x
  obtain ⟨h1, h2⟩ := C.lik_bounds s x
  rw [abs_le]
  constructor
  · have : 1 - η ≤ lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
        lik ρ A (aI ρ A) (bI ρ Smax gb A) s x := by rw [le_div_iff₀ hp]; linarith
    linarith
  · have : lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
        lik ρ A (aI ρ A) (bI ρ Smax gb A) s x ≤ 1 + η := by rw [div_le_iff₀ hp]; linarith
    linarith

lemma rho_dom (s : St ι J V) :
    (RR S ρ Smax cap gb ρ0 A s - PP ρ Smax gb A (S.F ρ) s) ^ 2 / PP ρ Smax gb A (S.F ρ) s ≤ Xf S ρ Smax cap gb ρ0 A s := by
  have hPf := C.Pf_pos s
  rw [C.Pf_eq] at hPf ⊢
  rw [RR_eq]
  unfold Dens
  have hcs := ex_cs S (a := lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s)
    (b := lik ρ A (aI ρ A) (bI ρ Smax gb A) s) fun x => C.lik_i_pos' s x
  rw [div_le_iff₀ hPf]
  have e : S.Ex (fun x => (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x -
      lik ρ A (aI ρ A) (bI ρ Smax gb A) s x) ^ 2 / lik ρ A (aI ρ A) (bI ρ Smax gb A) s x) = Xf S ρ Smax cap gb ρ0 A s := by
    unfold Xf
    refine ex_congr S fun x => ?_
    have := C.lik_i_pos' s x
    field_simp
  rw [e] at hcs
  linarith

lemma Xf_meas (d : Dst J V) : Measurable fun y => Xf S ρ Smax cap gb ρ0 A ((d, y) : St ι J V) := by
  unfold Xf
  refine ex_meas S fun x => ?_
  have h1 := C.lik_meas (aI ρ A) (bI ρ Smax gb A) d x
  have h2 := C.lik_meas (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) d x
  exact h1.mul (((h2.div h1).sub measurable_const).pow_const 2)

lemma Xf_nn (s : St ι J V) : 0 ≤ Xf S ρ Smax cap gb ρ0 A s :=
  ex_nonneg S fun x => mul_nonneg (C.lik_i_pos' s x).le (sq_nonneg _)

lemma Xf_init : Xf S ρ Smax cap gb ρ0 A (init ι J V) = 0 := by
  unfold Xf
  rw [ex_congr S (g := fun _ => (0 : ℝ)) fun x => by rw [C.lik_init, C.lik_init]; norm_num]
  exact ex_const S 0

lemma ratio_acc (s : St ι J V) (j : J) (b : V) (hs : s.1 j = none) (z x : ι → ℝ) :
    lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) (accU Y s j b z) x /
        lik ρ A (aI ρ A) (bI ρ Smax gb A) (accU Y s j b z) x =
      lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * (alR ρ Smax cap ρ0 A j b x / aI ρ A j b x) := by
  rw [C.lik_acc _ _ s j b hs, C.lik_acc _ _ s j b hs]
  have := C.lik_i_pos' s x
  have := aI_pos C.gate j b x
  have := C.hg0 j b
  have := C.hn j b (accU Y s j b z).2 x
  field_simp

lemma ratio_rej (s : St ι J V) (j : J) (b : V) (hs : s.1 j = none) (x : ι → ℝ) :
    lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) (rejU s j b) x /
        lik ρ A (aI ρ A) (bI ρ Smax gb A) (rejU s j b) x =
      lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * (beR ρ Smax cap gb ρ0 A j b x / bI ρ Smax gb A j b x) := by
  rw [C.lik_rej _ _ s j b hs, C.lik_rej _ _ s j b hs]
  have := C.lik_i_pos' s x
  have := bI_pos C.gate C.W C.cb_lt j b x
  have : 0 < 1 - A.g j b := by linarith [C.hg1 j b]
  field_simp

lemma rho_pt (s : St ι J V) (j : J) (b : V) (x : ι → ℝ) {Φr Φc : (ι → ℝ) → ℝ}
    (hr : ∀ x, aI ρ A j b x + min (aI ρ A j b x) (A.g j b * Real.exp Smax) ^ 2 /
      (1 - min (aI ρ A j b x) (A.g j b * Real.exp Smax)) ≤ sm ρ Φr x)
    (hc : ∀ x, gb * sm ρ (psi1 Smax (A.vt ρ j b)) x +
      (if Smax < A.S ρ j b x then ρ0 * (aI ρ A j b x + A.g j b * Real.exp Smax) else 0) ≤ sm ρ Φc x) :
    let r := lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
      lik ρ A (aI ρ A) (bI ρ Smax gb A) s x
    aI ρ A j b x * (r * (alR ρ Smax cap ρ0 A j b x / aI ρ A j b x) - 1) ^ 2 +
        bI ρ Smax gb A j b x * (r * (beR ρ Smax cap gb ρ0 A j b x / bI ρ Smax gb A j b x) - 1) ^ 2 ≤
      (r - 1) ^ 2 + (1 + η) ^ 2 * (ρ0 ^ 2 * sm ρ Φr x) + 4 * η * sm ρ Φc x := by
  intro r
  have ha := aI_pos C.gate j b x
  have hb := bI_pos C.gate C.W C.cb_lt j b x
  have hΔ : |r - 1| ≤ η := C.ratio_abs s x
  have key := rho_alg (ai := aI ρ A j b x) (bi := bI ρ Smax gb A j b x) (e := eA ρ Smax cap ρ0 A j b x)
    (e' := eR ρ Smax cap ρ0 A j b x) (Δ := r - 1) (η := η) (K := ρ0 ^ 2 * sm ρ Φr x)
    (E := sm ρ Φc x) ha hb hΔ C.η_lt.le (eAR_nn C.gate C.ρ0_nn j b x) (one_le_sum C.gate C.W j b x)
    (by have := exc_le C.gate C.W C.ρ0_nn j b x; have := hc x; unfold alR beR at *; linarith)
    ((kap_le C.gate C.W C.ρ0_nn C.cb_lt j b x).trans
      (mul_le_mul_of_nonneg_left (hr x) (sq_nonneg _)))
  have e : aI ρ A j b x * (r * (alR ρ Smax cap ρ0 A j b x / aI ρ A j b x) - 1) ^ 2 +
        bI ρ Smax gb A j b x * (r * (beR ρ Smax cap gb ρ0 A j b x / bI ρ Smax gb A j b x) - 1) ^ 2 =
      ((1 + (r - 1)) * (aI ρ A j b x + eA ρ Smax cap ρ0 A j b x) - aI ρ A j b x) ^ 2 / aI ρ A j b x +
        ((1 + (r - 1)) * (bI ρ Smax gb A j b x + eR ρ Smax cap ρ0 A j b x) - bI ρ Smax gb A j b x) ^ 2 /
          bI ρ Smax gb A j b x := by
    unfold alR beR
    field_simp
    ring
  rw [e]
  exact key

theorem potRho :
    Pot A (fun s => (RR S ρ Smax cap gb ρ0 A s - PP ρ Smax gb A (S.F ρ) s) ^ 2 /
        PP ρ Smax gb A (S.F ρ) s)
      (Fintype.card J * (((1 + η) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π) +
        ((1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c) * zOf nc ω eb tc)) := by
  obtain ⟨ΛZ, hZs, hZn, hZd, hZi⟩ := C.potZ tc C.tc_pos
  obtain ⟨pC, pSum, pScale, pFree, pUsed, qC, qSum, qScale, qMono, qFin, pInc, n0, u0, nf⟩ :=
    C.hP Y A (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  have hη0 := C.η_nn
  set k1 := (1 + η) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * η * c.m1c with hk1
  set k2 := (1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c with hk2
  have hk10 : 0 ≤ k1 := by rw [hk1]; have := C.m1r; have := C.m1c; positivity
  have hk20 : 0 ≤ k2 := by rw [hk2]; have := C.m2r; have := C.m2c; positivity
  set T := ∑ π, tc π with hT
  have hT0 : 0 ≤ T := sum_nonneg fun π _ => (C.tc_pos π).le
  have hμ0 := C.μ_nn
  set Λ : St ι J V → ℝ := fun s => k1 * (1 + μ + T) + k2 * ΛZ s with hΛd
  have hΛ : Sup A Λ := pSum 1 _ _ (pC _) (pScale 1 ΛZ k2 hk20 hZs)
  have hΛn : ∀ s, 0 ≤ Λ s := fun s => by
    simp only [hΛd]; have := hZn s; positivity
  have hacc : ∀ s j b, s.1 j = none → (fun z => Xf S ρ Smax cap gb ρ0 A (accU Y s j b z)) = fun z =>
      S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) (accU Y s j b z) x *
        (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * (alR ρ Smax cap ρ0 A j b x / aI ρ A j b x) - 1) ^ 2) :=
    fun s j b hs => funext fun z => by
      unfold Xf
      exact ex_congr S fun x => by rw [C.ratio_acc s j b hs z x]
  have hrej : ∀ s j b, s.1 j = none → Xf S ρ Smax cap gb ρ0 A (rejU s j b) =
      S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) (rejU s j b) x *
        (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
            (beR ρ Smax cap gb ρ0 A j b x / bI ρ Smax gb A j b x) - 1) ^ 2) :=
    fun s j b hs => by
      unfold Xf
      exact ex_congr S fun x => by rw [C.ratio_rej s j b hs x]
  have hXi : ∀ s j b, s.1 j = none → Integrable (fun z => Xf S ρ Smax cap gb ρ0 A (accU Y s j b z)) (γ ι) := by
    intro s j b hs
    rw [hacc s j b hs]
    exact (estep_core C.hL C.hρ2 C.hg0 C.hg1 S (aI ρ A) (bI ρ Smax gb A) s j b hs
      (fun x => (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * (alR ρ Smax cap ρ0 A j b x / aI ρ A j b x) - 1) ^ 2)
      (fun _ => 0)).1
  have hstep : ∀ s j b, s.1 j = none → Estep A (Xf S ρ Smax cap gb ρ0 A) s j b ≤ Xf S ρ Smax cap gb ρ0 A s + Λ s := by
    intro s j b hs
    have core := (estep_core C.hL C.hρ2 C.hg0 C.hg1 S (aI ρ A) (bI ρ Smax gb A) s j b hs
      (fun x => (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * (alR ρ Smax cap ρ0 A j b x / aI ρ A j b x) - 1) ^ 2)
      (fun x => (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
            (beR ρ Smax cap gb ρ0 A j b x / bI ρ Smax gb A j b x) - 1) ^ 2)).2
    have eE : Estep A (Xf S ρ Smax cap gb ρ0 A) s j b = S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
        (aI ρ A j b x * (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * (alR ρ Smax cap ρ0 A j b x / aI ρ A j b x) - 1) ^ 2 +
        bI ρ Smax gb A j b x * (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
            (beR ρ Smax cap gb ρ0 A j b x / bI ρ Smax gb A j b x) - 1) ^ 2)) := by
      unfold Estep
      rw [hacc s j b hs, hrej s j b hs]
      exact core
    rw [eE]
    obtain ⟨Φr, hΦr, hΦrx⟩ := C.step.rho j b
    obtain ⟨Φc, hΦc, hΦcx⟩ := C.step.clip j b
    have hpt := fun x => C.rho_pt s j b x hΦrx hΦcx
    have h1 : S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
        (aI ρ A j b x * (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * (alR ρ Smax cap ρ0 A j b x / aI ρ A j b x) - 1) ^ 2 +
        bI ρ Smax gb A j b x * (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
            (beR ρ Smax cap gb ρ0 A j b x / bI ρ Smax gb A j b x) - 1) ^ 2)) ≤
        S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
          (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
            lik ρ A (aI ρ A) (bI ρ Smax gb A) s x - 1) ^ 2 +
          (1 + η) ^ 2 * ρ0 ^ 2 * (lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φr x) +
          4 * η * (lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φc x)) := by
      refine ex_mono S fun x => ?_
      have := mul_le_mul_of_nonneg_left (hpt x) (C.lik_i_pos' s x).le
      nlinarith
    rw [ex_add, ex_add, ex_mul, ex_mul] at h1
    have p1 := C.pair_le s j hs hΦr tc C.tc_pos
    have p2 := C.pair_le s j hs hΦc tc C.tc_pos
    have hEW := C.EW_le s.1
    have hZ := hZd s
    have hZ0 := C.Zt_nn tc C.tc_pos s
    have q1 : S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φr x) ≤
        c.m1r * (1 + μ + T) + c.m2r * ΛZ s := by
      have := mul_le_mul_of_nonneg_left hZ C.m2r
      have := mul_le_mul_of_nonneg_left (show EWd ρ Smax gb A s.1 + T ≤ 1 + μ + T by linarith) C.m1r
      linarith
    have q2 : S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φc x) ≤
        c.m1c * (1 + μ + T) + c.m2c * ΛZ s := by
      have := mul_le_mul_of_nonneg_left hZ C.m2c
      have := mul_le_mul_of_nonneg_left (show EWd ρ Smax gb A s.1 + T ≤ 1 + μ + T by linarith) C.m1c
      linarith
    have r1 := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ (1 + η) ^ 2 * ρ0 ^ 2)
    have r2 := mul_le_mul_of_nonneg_left q2 (by positivity : (0 : ℝ) ≤ 4 * η)
    have eX : Xf S ρ Smax cap gb ρ0 A s = S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x *
        (lik ρ A (alR ρ Smax cap ρ0 A) (beR ρ Smax cap gb ρ0 A) s x /
          lik ρ A (aI ρ A) (bI ρ Smax gb A) s x - 1) ^ 2) := rfl
    rw [← eX] at h1
    have eL : Λ s = k1 * (1 + μ + T) + k2 * ΛZ s := rfl
    rw [eL, hk1, hk2]
    nlinarith
  have hInc := pInc (Xf S ρ Smax cap gb ρ0 A) Λ C.Xf_meas hXi hΛ hΛn hstep
  refine ⟨fun s => Xf S ρ Smax cap gb ρ0 A s + nfree s.1 * Λ s, hInc, fun s => ?_, fun s => ?_, ?_⟩
  · exact add_nonneg (C.Xf_nn s) (mul_nonneg (Nat.cast_nonneg _) (hΛn s))
  · have := mul_nonneg (Nat.cast_nonneg (nfree s.1) : (0 : ℝ) ≤ nfree s.1) (hΛn s)
    have := C.rho_dom s
    linarith
  · simp only [C.Xf_init, n0, zero_add]
    have eL : Λ (init ι J V) = k1 * (1 + μ + T) + k2 * ΛZ (init ι J V) := rfl
    rw [eL]
    have := mul_le_mul_of_nonneg_left hZi hk20
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (add_le_add_left this (k1 * (1 + μ + T))) hn
    linarith

end Ctx

end C

end Moulin.Proof.Renyi.Ad.XL
