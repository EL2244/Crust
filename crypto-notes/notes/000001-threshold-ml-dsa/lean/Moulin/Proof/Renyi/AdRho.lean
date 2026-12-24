import Moulin.Proof.Renyi.AdIdeal
import Moulin.Proof.Renyi.AdPot
import Moulin.Proof.Renyi.AdPrim
import Moulin.Proof.Renyi.AdSpec2
import Moulin.Proof.Renyi.AdXPot2

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

section C

variable {S : Src Ξ ι} {ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ} {A : Acts Y V} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P nc G tc tt)
include C

theorem rhoInc :
    Inc A (fun s => (RR S ρ Smax cap gb ρ0 A s - PP ρ Smax gb A (S.F ρ) s) ^ 2 /
        PP ρ Smax gb A (S.F ρ) s)
      (Fintype.card J * (((1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c) * zOf nc ω eb tc))
      (((1 + η) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * η * c.m1c) * (1 + μ + ∑ π, tc π)) := by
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
  have nfa : ∀ (s : St ι J V) (j : J) (b : V), s.1 j = none → ∀ z : ι → ℝ, ((nfree (accU Y s j b z).1 : ℕ) : ℝ) = nfree s.1 - 1 :=
    fun s j b hs z => by
      have := Upd.nfree_upd s.1 j hs (b, true)
      simp only [accU]
      have e : (nfree (Function.update s.1 j (some (b, true))) : ℝ) + 1 = nfree s.1 := by
        exact_mod_cast this
      linarith
  have nfr : ∀ (s : St ι J V) (j : J) (b : V), s.1 j = none → ((nfree (rejU s j b).1 : ℕ) : ℝ) = nfree s.1 - 1 :=
    fun s j b hs => by
      have := Upd.nfree_upd s.1 j hs (b, false)
      simp only [rejU]
      have e : (nfree (Function.update s.1 j (some (b, false))) : ℝ) + 1 = nfree s.1 := by
        exact_mod_cast this
      linarith
  refine ⟨fun s => Xf S ρ Smax cap gb ρ0 A s + (nfree s.1 : ℝ) * (k2 * ΛZ s), fun d => ?_,
    fun s j b hs => ?_, fun s j b hs => ?_, fun s => ?_, ?_⟩
  · exact (C.Xf_meas d).add (((hZs.meas d).const_mul k2).const_mul ((nfree d : ℕ) : ℝ))
  · refine (hXi s j b hs).add ?_
    simp only [nfa s j b hs]
    exact ((hZs.int s j b hs).const_mul k2).const_mul _
  · have hm : 1 ≤ (nfree s.1 : ℝ) := by
      have : 0 < nfree s.1 := by
        unfold nfree
        exact card_pos.2 ⟨j, by simp [hs]⟩
      exact_mod_cast this
    have hZst := hZs.le s j b hs
    have hXst := hstep s j b hs
    have e : Estep A (fun s => Xf S ρ Smax cap gb ρ0 A s + (nfree s.1 : ℝ) * (k2 * ΛZ s)) s j b =
        Estep A (Xf S ρ Smax cap gb ρ0 A) s j b + ((nfree s.1 : ℝ) - 1) * k2 * Estep A ΛZ s j b := by
      unfold Estep
      simp only [nfa s j b hs, nfr s j b hs]
      rw [integral_add (hXi s j b hs) (((hZs.int s j b hs).const_mul k2).const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [e]
    have eL : Λ s = k1 * (1 + μ + T) + k2 * ΛZ s := rfl
    rw [eL] at hXst
    have h3 : ((nfree s.1 : ℝ) - 1) * k2 * Estep A ΛZ s j b ≤ ((nfree s.1 : ℝ) - 1) * k2 * ΛZ s := by
      have : 0 ≤ ((nfree s.1 : ℝ) - 1) * k2 := mul_nonneg (by linarith) hk20
      simpa using mul_le_mul_of_nonneg_left (by simpa using hZst) this
    nlinarith
  · have := mul_nonneg (Nat.cast_nonneg (nfree s.1) : (0 : ℝ) ≤ nfree s.1)
      (mul_nonneg hk20 (hZn s))
    have := C.rho_dom s
    linarith
  · simp only [C.Xf_init, n0, zero_add]
    have := mul_le_mul_of_nonneg_left hZi hk20
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hn]

end Ctx

end C

end Moulin.Proof.Renyi.Ad.XL

namespace Moulin.Proof.Renyi.Ad

theorem specRhoInc {Ξ ι J V : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] : SpecRhoInc Ξ ι J V := by
  intro Y S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P _ nc G tc tt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32
  have C : XL.Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P nc G tc tt :=
    ⟨specLik, specIdealA, specPot, specTame Ξ ι J V, specPrim ι J V, specPair ι J V, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24,
      h25, h26, h27, h28, h29, h30, h31, h32⟩
  exact C.rhoInc

end Moulin.Proof.Renyi.Ad
