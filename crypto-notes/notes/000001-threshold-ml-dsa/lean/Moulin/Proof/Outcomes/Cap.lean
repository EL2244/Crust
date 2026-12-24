import Moulin.Proof.Outcomes.Spec
import Moulin.Proof.Renyi.AdTameUpd
import Moulin.Proof.Renyi.AdXPot2

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Outcomes
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V D : Type}
  [Fintype D] {Y : Layout ι J} {Ξ : Type} [Fintype Ξ]

lemma ex_wsum (S : Src Ξ ι) (c : D → ℝ) (F : D → (ι → ℝ) → ℝ) :
    ∑ d, c d * S.Ex (F d) = S.Ex (fun x => ∑ d, c d * F d x) := by
  unfold Src.Ex
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun ξ _ => sum_congr rfl fun d _ => by ring

open Classical in
noncomputable def BadL (S : Src Ξ ι) (ρ Smax cap : ℝ) (A : ActsD Y V D) (s : St ι J (V × D)) : ℝ :=
  S.Ex fun x => lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) s x *
    (if Good ρ cap (A.lab ρ Smax cap) s.1 x then 0 else 1)

section Cap

variable {S : Src Ξ ι} {ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ} {A : ActsD Y V D} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

variable (hG : GateD ρ bb Smax cap gb cb ρ0 A) (hcb : cb * (1 + ρ0) ≤ 1)
  (C : Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc (A.lab ρ Smax cap) c P nc G tc tt)
include hG hcb C

lemma likL_nn (s : St ι J (V × D)) (x : ι → ℝ) :
    0 ≤ lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) s x := by
  rw [lik_fac]
  refine prod_nonneg fun j _ => ?_
  rcases s.1 j with _ | ⟨b, _ | _⟩
  · simp [fac]
  · exact div_nonneg (beL_nonneg hG C.ρ0_nn hcb j b x) (by linarith [C.hg1 j b])
  · exact mul_nonneg (div_nonneg (alL_nonneg hG j b x) (C.hg0 j b).le) (C.hn j b s.2 x).le

lemma likL_good (s : St ι J (V × D)) (x : ι → ℝ) (hgd : Good ρ cap (A.lab ρ Smax cap) s.1 x) :
    lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) s x ≤
      lik ρ (A.lab ρ Smax cap) (alR ρ Smax cap ρ0 (A.lab ρ Smax cap))
        (beR ρ Smax cap gb ρ0 (A.lab ρ Smax cap)) s x := by
  rw [lik_fac, lik_fac]
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · rcases s.1 j with _ | ⟨b, _ | _⟩
    · simp [fac]
    · exact div_nonneg (beL_nonneg hG C.ρ0_nn hcb j b x) (by linarith [C.hg1 j b])
    · exact mul_nonneg (div_nonneg (alL_nonneg hG j b x) (C.hg0 j b).le) (C.hn j b s.2 x).le
  · rcases h : s.1 j with _ | ⟨b, _ | _⟩
    · simp [fac]
    · simp only [fac]
      exact div_le_div_of_nonneg_right (beL_le hG C.ρ0_nn hcb C.W j b x (hgd j b false h))
        (by linarith [C.hg1 j b])
    · simp only [fac]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (alL_le hG C.ρ0_nn j b x (hgd j b true h)) (C.hg0 j b).le)
        (C.hn j b s.2 x).le

lemma RgL_facts (s : St ι J (V × D)) :
    0 ≤ RgL S ρ Smax cap A s ∧ RgL S ρ Smax cap A s ≤ RR S ρ Smax cap gb ρ0 (A.lab ρ Smax cap) s ∧
      RgL S ρ Smax cap A s ≤ RpL S ρ Smax cap A s := by
  refine ⟨ex_nonneg S fun x => ?_, ?_, ex_mono S fun x => ?_⟩
  · split_ifs
    · exact likL_nn hG hcb C s x
    · exact le_rfl
  · rw [RR_eq]
    refine ex_mono S fun x => ?_
    split_ifs with h
    · exact likL_good hG hcb C s x h
    · exact C.lik_r_nn s x
  · split_ifs
    · exact le_rfl
    · exact likL_nn hG hcb C s x

lemma badL_eq (s : St ι J (V × D)) :
    RpL S ρ Smax cap A s - RgL S ρ Smax cap A s = BadL S ρ Smax cap A s := by
  unfold RpL Dens RgL BadL
  rw [← ex_sub]
  refine ex_congr S fun x => ?_
  split_ifs <;> ring

lemma badL_step (ΛZ : St ι J (V × D) → ℝ) (hZd : ∀ s, Zt ρ Smax gb (A.lab ρ Smax cap) nc.q G tt s ≤ ΛZ s)
    (s : St ι J (V × D)) (j : J) (a : V) (hs : s.1 j = none) :
    A.EstepD ρ Smax cap (BadL S ρ Smax cap A) s j a ≤
      BadL S ρ Smax cap A s + (1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * ΛZ s) := by
  classical
  set L := A.lab ρ Smax cap
  have hd0 : Nonempty D := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hG.g_pos j a
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact lt_irrefl 0 this
  obtain ⟨d0⟩ := hd0
  set h : (ι → ℝ) → ℝ := fun x => if Good ρ cap L s.1 x ∧ |L.S ρ j (a, d0) x| ≤ cap then 0 else 1
  have hgd : ∀ (d : D) (acc : Bool) x,
      (if Good ρ cap L (Function.update s.1 j (some ((a, d), acc))) x then (0 : ℝ) else 1) = h x :=
    fun d acc x => by simp only [good_update s.1 j hs (a, d) acc x, h]; rfl
  have step1 : ∀ d, Estep L (BadL S ρ Smax cap A) s j (a, d) =
      S.Ex (fun x => lik ρ L A.alL (A.beL ρ Smax cap) s x *
        (A.alL j (a, d) x * h x + A.beL ρ Smax cap j (a, d) x * h x)) := fun d => by
    have core := (estep_core C.hL C.hρ2 C.hg0 C.hg1 S A.alL (A.beL ρ Smax cap) s j (a, d) hs h h).2
    rw [← core]
    unfold Estep BadL
    congr 2
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      exact ex_congr S fun x => by rw [← hgd d true x]; rfl
    · exact ex_congr S fun x => by rw [← hgd d false x]; rfl
  have hsum : ∀ x, ∑ d, A.w j a d * (A.alL j (a, d) x + A.beL ρ Smax cap j (a, d) x) = 1 := fun x => by
    simp only [mul_add, sum_add_distrib, sum_w_al hG.g_pos hG.shut, sum_w_be hG.g_pos hG.shut]
    ring
  have e : A.EstepD ρ Smax cap (BadL S ρ Smax cap A) s j a =
      S.Ex (fun x => lik ρ L A.alL (A.beL ρ Smax cap) s x * h x) := by
    change ∑ d, A.w j a d * Estep L (BadL S ρ Smax cap A) s j (a, d) = _
    simp only [step1]
    rw [ex_wsum]
    refine ex_congr S fun x => ?_
    have := hsum x
    calc ∑ d, A.w j a d * (lik ρ L A.alL (A.beL ρ Smax cap) s x *
          (A.alL j (a, d) x * h x + A.beL ρ Smax cap j (a, d) x * h x))
        = lik ρ L A.alL (A.beL ρ Smax cap) s x * h x *
          ∑ d, A.w j a d * (A.alL j (a, d) x + A.beL ρ Smax cap j (a, d) x) := by
          rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
      _ = _ := by rw [this, mul_one]
  rw [e]
  obtain ⟨Φ, hΦ, hΦx⟩ := C.step.cap j (a, d0)
  have hsm : ∀ x, 0 ≤ sm ρ Φ x := C.sm_nn hΦ.nonneg
  have hη0 := C.η_nn
  have h1 : S.Ex (fun x => lik ρ L A.alL (A.beL ρ Smax cap) s x * h x) ≤
      S.Ex (fun x => lik ρ L A.alL (A.beL ρ Smax cap) s x * (if Good ρ cap L s.1 x then 0 else 1) +
        (1 + η) * (lik ρ L (aI ρ L) (bI ρ Smax gb L) s x * sm ρ Φ x)) := by
    refine ex_mono S fun x => ?_
    have hp := likL_nn hG hcb C s x
    have hi := C.lik_i_pos' s x
    have hnn : 0 ≤ (1 + η) * (lik ρ L (aI ρ L) (bI ρ Smax gb L) s x * sm ρ Φ x) :=
      mul_nonneg (by linarith) (mul_nonneg hi.le (hsm x))
    by_cases hg : Good ρ cap L s.1 x
    · by_cases hc : |L.S ρ j (a, d0) x| ≤ cap
      · simp only [h, hg, hc, and_self, if_true, mul_zero, zero_add]
        exact hnn
      · simp only [h, hg, hc, and_false, if_false, if_true, mul_one, mul_zero, zero_add]
        have hlt : cap < |L.S ρ j (a, d0) x| := not_le.1 hc
        have h2 := hΦx x
        rw [if_pos hlt] at h2
        have h3 := likL_good hG hcb C s x hg
        have h4 := (C.lik_bounds s x).2
        have h5 : lik ρ L (aI ρ L) (bI ρ Smax gb L) s x ≤
            lik ρ L (aI ρ L) (bI ρ Smax gb L) s x * sm ρ Φ x := le_mul_of_one_le_right hi.le h2
        nlinarith
    · simp only [h, hg, false_and, if_false, mul_one]
      linarith
  rw [ex_add, ex_mul] at h1
  have hpair := C.pair_le s j hs hΦ tt C.tt_pos
  have hEW := C.EW_le s.1
  have hZ := hZd s
  have q : S.Ex (fun x => lik ρ L (aI ρ L) (bI ρ Smax gb L) s x * sm ρ Φ x) ≤
      c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * ΛZ s := by
    have := mul_le_mul_of_nonneg_left hZ C.m2t
    have := mul_le_mul_of_nonneg_left
      (show EWd ρ Smax gb L s.1 + ∑ π, tt π ≤ 1 + μ + ∑ π, tt π by linarith) C.m1t
    linarith
  have := mul_le_mul_of_nonneg_left q (by linarith : (0 : ℝ) ≤ 1 + η)
  unfold BadL
  linarith

end Cap

lemma supGD_inc {ρ Smax cap : ℝ} {A : ActsD Y V D} (h0 : ∀ j a d, 0 ≤ A.g j a d)
    (hpos : ∀ j a, 0 < ∑ d, A.g j a d) (X Λ : St ι J (V × D) → ℝ)
    (hXm : ∀ dd, Measurable fun y => X (dd, y))
    (hXi : ∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (γ ι))
    (hΛ : Sup (A.lab ρ Smax cap) Λ)
    (hX : ∀ s j a, s.1 j = none → A.EstepD ρ Smax cap X s j a ≤ X s + Λ s) :
    SupGD ρ Smax cap A 1 (fun s => X s + nfree s.1 * Λ s) := by
  refine ⟨fun dd => (hXm dd).add ((hΛ.meas dd).const_mul (nfree dd : ℝ)), fun s j b hs =>
    (hXi s j b hs).add ((hΛ.int s j b hs).const_mul
      (nfree (Function.update s.1 j (some (b, true))) : ℝ)), fun s j a hs => ?_⟩
  have hn : ∀ o : (V × D) × Bool, (nfree (Function.update s.1 j (some o)) : ℝ) = nfree s.1 - 1 :=
    fun o => by
      have := Upd.nfree_upd s.1 j hs o
      rw [← this]; push_cast; ring
  have e : ∀ d, Estep (A.lab ρ Smax cap) (fun s => X s + nfree s.1 * Λ s) s j (a, d) =
      Estep (A.lab ρ Smax cap) X s j (a, d) +
        ((nfree s.1 : ℝ) - 1) * Estep (A.lab ρ Smax cap) Λ s j (a, d) := fun d => by
    have hacc : ∀ z, (nfree (accU Y s j (a, d) z).1 : ℝ) = nfree s.1 - 1 := fun z => hn ((a, d), true)
    have hrej : (nfree (rejU s j (a, d)).1 : ℝ) = nfree s.1 - 1 := hn ((a, d), false)
    unfold Estep
    simp only [hacc, hrej]
    rw [integral_add (hXi s j (a, d) hs) ((hΛ.int s j (a, d) hs).const_mul _), integral_const_mul]
    ring
  have hnf : ∀ d : D, (0 : ℝ) ≤ nfree s.1 - 1 := fun d => by
    rw [← hn ((a, d), true)]; exact Nat.cast_nonneg _
  have step : ∀ d, A.w j a d * Estep (A.lab ρ Smax cap) (fun s => X s + nfree s.1 * Λ s) s j (a, d) ≤
      A.w j a d * Estep (A.lab ρ Smax cap) X s j (a, d) + A.w j a d * (((nfree s.1 : ℝ) - 1) * Λ s) :=
    fun d => by
      have hle := hΛ.le s j (a, d) hs
      rw [one_mul] at hle
      rw [e d, mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hle (hnf d)) (w_nonneg h0 j a d))
  have hsum : ∑ d, (A.w j a d * Estep (A.lab ρ Smax cap) X s j (a, d) +
      A.w j a d * (((nfree s.1 : ℝ) - 1) * Λ s)) =
      A.EstepD ρ Smax cap X s j a + ((nfree s.1 : ℝ) - 1) * Λ s := by
    rw [sum_add_distrib, ← sum_mul, sum_w hpos, one_mul]
    rfl
  have h1 : A.EstepD ρ Smax cap (fun s => X s + nfree s.1 * Λ s) s j a ≤
      A.EstepD ρ Smax cap X s j a + ((nfree s.1 : ℝ) - 1) * Λ s :=
    (sum_le_sum fun d _ => step d).trans (le_of_eq hsum)
  have h2 := hX s j a hs
  linarith

theorem specCapD : SpecCapD Ξ ι J V D := by
  intro Y S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P _ nc G tc tt hG hcb C
  classical
  obtain ⟨ΛZ, hZs, hZn, hZd, hZi⟩ := C.potZ tt C.tt_pos
  obtain ⟨pC, pSum, pScale, -, -, -, -, -, -, -, -, n0, -, -⟩ :=
    C.hP Y (A.lab ρ Smax cap) (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)
  have hη0 := C.η_nn
  have hμ0 := C.μ_nn
  have hT0 : 0 ≤ ∑ π, tt π := sum_nonneg fun π _ => (C.tt_pos π).le
  let Λ : St ι J (V × D) → ℝ := fun s => (1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * ΛZ s)
  have hΛ : Sup (A.lab ρ Smax cap) Λ :=
    pScale 1 _ (1 + η) (by linarith) (pSum 1 _ _ (pC _) (pScale 1 ΛZ c.m2t C.m2t hZs))
  have hΛn : ∀ s, 0 ≤ Λ s := fun s => by
    have := hZn s; have := C.m1t; have := C.m2t
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg C.m1t (by linarith))
      (mul_nonneg C.m2t (hZn s)))
  have hXm : ∀ dd, Measurable fun y => BadL S ρ Smax cap A (dd, y) := fun dd => by
    unfold BadL
    exact ex_meas S fun x => (C.lik_meas A.alL (A.beL ρ Smax cap) dd x).mul_const
      (if Good ρ cap (A.lab ρ Smax cap) dd x then (0 : ℝ) else 1)
  have hXi : ∀ s j b, s.1 j = none →
      Integrable (fun z => BadL S ρ Smax cap A (accU Y s j b z)) (γ ι) := by
    intro s j b hs
    set hc : (ι → ℝ) → ℝ := fun x => if Good ρ cap (A.lab ρ Smax cap) s.1 x ∧
      |(A.lab ρ Smax cap).S ρ j b x| ≤ cap then 0 else 1
    have hgd : ∀ x, (if Good ρ cap (A.lab ρ Smax cap) (Function.update s.1 j (some (b, true))) x
        then (0 : ℝ) else 1) = hc x := fun x => by simp only [good_update s.1 j hs b true x, hc]
    have e : (fun z => BadL S ρ Smax cap A (accU Y s j b z)) = fun z =>
        S.Ex (fun x => lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) (accU Y s j b z) x * hc x) :=
      funext fun z => by
        unfold BadL
        exact ex_congr S fun x => by rw [← hgd x]; rfl
    rw [e]
    exact (estep_core C.hL C.hρ2 C.hg0 C.hg1 S A.alL (A.beL ρ Smax cap) s j b hs hc hc).1
  have hInc := supGD_inc hG.g_nonneg hG.g_pos (BadL S ρ Smax cap A) Λ hXm hXi hΛ
    fun s j a hs => badL_step hG hcb C ΛZ hZd s j a hs
  have hB0 : ∀ s, 0 ≤ BadL S ρ Smax cap A s := fun s => ex_nonneg S fun x =>
    mul_nonneg (likL_nn hG hcb C s x) (by split_ifs <;> norm_num)
  refine ⟨fun dd => ?_, fun dd => C.dens_meas _ _ dd, fun s => RgL_facts hG hcb C s,
    fun s => BadL S ρ Smax cap A s + nfree s.1 * Λ s, hInc, fun s => ?_, fun s => ?_, ?_⟩
  · unfold RgL
    refine ex_meas S fun x => ?_
    by_cases h : Good ρ cap (A.lab ρ Smax cap) dd x
    · simp only [if_pos h]; exact C.lik_meas _ _ dd x
    · simp only [if_neg h]; exact measurable_const
  · exact add_nonneg (hB0 s) (mul_nonneg (Nat.cast_nonneg _) (hΛn s))
  · rw [badL_eq hG hcb C s]
    have := mul_nonneg (Nat.cast_nonneg (nfree s.1) : (0 : ℝ) ≤ nfree s.1) (hΛn s)
    linarith
  · have hB : BadL S ρ Smax cap A (init ι J (V × D)) = 0 := by
      unfold BadL
      rw [ex_congr S (g := fun _ => (0 : ℝ)) fun x => by simp [good_init x]]
      exact ex_const S 0
    simp only [hB, n0, zero_add]
    have h2 : Λ (init ι J (V × D)) ≤
        (1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * zOf nc ω eb tt) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hZi C.m2t]) (by linarith)
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left h2 hn

end Moulin.Proof.Outcomes
