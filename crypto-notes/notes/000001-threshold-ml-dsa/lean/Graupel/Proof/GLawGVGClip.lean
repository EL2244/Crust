import Graupel.Proof.GLawGVGClipGap
import Graupel.Proof.GLawGVGSpec
open Graupel.Rejection Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

namespace VgclipP

lemma accSum_ge (P : TestPlan) (q : ℤ → ℝ) (hq : ∀ a, 0 ≤ q a) (w : Fin (2 ^ P.maskBits) → ℝ) {c : ℝ}
    (hw : ∀ lam, c * (1 / 2 ^ P.maskBits) ≤ w lam) (l : ℕ) (s : ℤ) :
    c * TestPlan.acceptedSum P q (TestPlan.uniformWeight P) l s ≤ TestPlan.acceptedSum P q w l s := by
  unfold TestPlan.acceptedSum TestPlan.uniformWeight
  rw [mul_sum]
  refine sum_le_sum fun lam _ => ?_
  split
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw lam) (hq _)
  · simp

lemma kept_le (P : TestPlan) (q : ℤ → ℝ) (hq : ∀ a, 0 ≤ q a) (w : Fin (2 ^ P.maskBits) → ℝ)
    (hw : ∀ lam, 0 ≤ w lam) (l : ℕ) (s k : ℤ) : keptSum P q w l s k ≤ TestPlan.acceptedSum P q w l s := by
  unfold keptSum TestPlan.acceptedSum
  refine sum_le_sum fun lam _ => ?_
  by_cases h1 : P.accepts l lam = true
  · by_cases h2 : k ≤ P.arg l lam - s
    · simp [h1, h2]
    · simp only [h1, h2, and_false, if_false, if_true]; exact mul_nonneg (hw lam) (hq _)
  · simp [h1]

noncomputable def Mst (P : TestPlan) (u : ℝ) (l : ℕ) (X : ℤ) : ℝ :=
  ∑ lam, if P.accepts l lam = true ∧ P.arg l lam < X then
    1 / 2 ^ P.maskBits * Real.exp (-(u * P.arg l lam)) else 0

lemma refSum_split (P : TestPlan) (hP : P.OK) (u : ℝ) {l : ℕ} (hl : l < P.modulus) (s k : ℤ) :
    refSum P u l s k = Real.exp (u * s) * (refSum P u l 0 P.low - Mst P u l (s + k)) := by
  unfold refSum Mst
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun lam _ => ?_
  by_cases h1 : P.accepts l lam = true
  · have hlo := (hP.range l hl lam h1).1
    have hlo' : (P.low : ℤ) ≤ P.arg l lam - 0 := by simpa using hlo
    by_cases h2 : k ≤ P.arg l lam - s
    · have h3 : ¬ P.arg l lam < s + k := by omega
      rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, hlo'⟩, if_neg (fun h => h3 h.2), sub_zero, mul_left_comm,
        ← Real.exp_add]
      congr 2
      push_cast
      ring
    · have h3 : P.arg l lam < s + k := by omega
      rw [if_neg (fun h => h2 h.2), if_pos ⟨h1, hlo'⟩, if_pos ⟨h1, h3⟩]
      simp
  · simp [h1]

lemma Mst_nonneg (P : TestPlan) (u : ℝ) (l : ℕ) (X : ℤ) : 0 ≤ Mst P u l X :=
  sum_nonneg fun lam _ => by split <;> positivity

lemma Mst_le (P : TestPlan) (hP : P.OK) {u : ℝ} (hu : 0 < u) {l : ℕ} (hl : l < P.modulus) (X : ℤ) :
    Mst P u l X ≤ 1 / 2 ^ P.maskBits * Real.exp (-(u * P.low)) *
      max 0 (1 - Real.exp (-(u * (X - P.low + P.gap)))) / (1 - Real.exp (-(u * P.gap))) := by
  classical
  set T := univ.filter fun lam => P.accepts l lam = true ∧ P.arg l lam < X with hT
  have hM : Mst P u l X = 1 / 2 ^ P.maskBits * ∑ lam ∈ T, Real.exp (-(u * P.arg l lam)) := by
    unfold Mst; rw [mul_sum, hT, sum_filter]
  have hsg : (0 : ℝ) < P.gap := by exact_mod_cast hP.sg_pos
  have hd : 0 < 1 - Real.exp (-(u * P.gap)) := by
    have : Real.exp (-(u * P.gap)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  rw [hM]
  rcases T.eq_empty_or_nonempty with he | he
  · rw [he, sum_empty, mul_zero]
    positivity
  · have hb := sep_bound (P.arg l) P.low X P.gap hu hP.sg_pos T he
      (fun x hx => (hP.range l hl x (mem_filter.1 hx).2.1).1)
      (fun x hx => (mem_filter.1 hx).2.2)
      (fun x hx y hy hxy => hP.gap l hl x y (mem_filter.1 hx).2.1 (mem_filter.1 hy).2.1 hxy)
    have hc : (0 : ℝ) ≤ 1 / 2 ^ P.maskBits := by positivity
    calc 1 / 2 ^ P.maskBits * ∑ lam ∈ T, Real.exp (-(u * P.arg l lam))
        ≤ 1 / 2 ^ P.maskBits * (Real.exp (-(u * P.low)) * (1 - Real.exp (-(u * (X - P.low + P.gap)))) /
            (1 - Real.exp (-(u * P.gap)))) := mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hc
      _ ≤ _ := by
        rw [mul_div_assoc', mul_assoc]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le) hc) hd.le

end VgclipP

set_option maxHeartbeats 1000000 in
open Mldsa.LawG.VG.VgclipP in
theorem above_ge_of {P : TestPlan} {q : ℤ → ℝ} {K : ℕ} {Z : Band K} {dS : Fin K → ℂ}
    {U : Use Y V Ξ P} {S : Source Ξ ι} {ρ nat eps bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ}
    {C : ℕ → ℝ} (hN : GateNumV P q Z dS U S ρ nat eps bb Smax cap C)
    (hA : Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C) :
    ∀ j a (l : Fin P.modulus) ξ, |(U.acts P q S).theta ρ j a (S.x ξ)| ≤ cap →
      Smax < (U.acts P q S).theta ρ j a (S.x ξ) →
      (U.acts P q S).P0 j a l * ((U.acts P q S).g j a l * Real.exp ((U.acts P q S).theta ρ j a (S.x ξ)) -
        gb * (Real.exp ((U.acts P q S).theta ρ j a (S.x ξ)) - Real.exp Smax) -
        ρ1 * ((U.acts P q S).g j a l * Real.exp Smax)) ≤ (U.acts P q S).pa j a l ξ := by
  intro j a l ξ hcap hS
  obtain ⟨hρ, hρ1, hnat, hbb, hSm0, hSmc⟩ := hA.pos
  obtain ⟨c0, c0', c1, c2, -, -, c7, -, -, c9, c10, c10', -, -, c14, c14'⟩ := hA.small
  have hP := hN.plan
  have hl := l.isLt
  have ht : (0 : ℝ) < P.modulus := by exact_mod_cast hP.t_pos
  have hSvdef : (U.acts P q S).theta ρ j a (S.x ξ) = logRatio (ρ ^ 2) (U.v j a) (S.x ξ) := rfl
  rw [hSvdef] at hcap hS ⊢
  have hstat := hN.stat j a ξ
  have hvle := hN.v_le j a
  have hmask := hN.mask j a ξ
  generalize hx : S.x ξ = x at hcap hS hstat ⊢
  generalize hv : U.v j a = v at hcap hS hstat hvle ⊢
  generalize hSv : logRatio (ρ ^ 2) v x = Sv at hcap hS ⊢
  generalize hS' : -(x ⬝ᵥ v) / ρ ^ 2 = S'
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hS'e : S' = Sv + normSq v / (2 * ρ ^ 2) := by
    rw [← hS', ← hSv]; unfold logRatio; field_simp; ring
  have hsqv : 0 ≤ normSq v / (2 * ρ ^ 2) := div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  have hsqv' : normSq v / (2 * ρ ^ 2) ≤ bb ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hvle]
  have hS'b : |S'| ≤ cap + bb ^ 2 / 2 := by
    rw [hS'e, abs_le]; constructor <;> linarith [(abs_le.1 hcap).1, (abs_le.1 hcap).2]
  generalize he1 : C 1 * (cap + bb ^ 2 / 2) = e1
  have he1n : 0 ≤ e1 := he1 ▸ mul_nonneg c1 (by have := sq_nonneg bb; linarith)
  have heS : |eps * S'| ≤ e1 := by
    rw [abs_mul, ← he1]; exact mul_le_mul hN.eps_le hS'b (abs_nonneg _) c1
  have hrb := hN.r_le j a
  generalize hr : U.r j a = r at hrb hstat ⊢
  have hsv : (U.Sint j a x : ℝ) = nat * (Sv + eps * S' - r) := by
    rw [hstat, ← hSv, ← hS']; unfold Lstat; rfl
  generalize hs : U.Sint j a x = s at hsv ⊢
  have hus : (s : ℝ) / nat = Sv + eps * S' - r := by rw [hsv]; field_simp
  have hus' : 1 / nat * (s : ℝ) = Sv + eps * S' - r := by rw [← hus]; ring
  have hs0 : (0 : ℤ) ≤ s := by
    have : (0 : ℝ) ≤ s := by
      rw [hsv]; refine mul_nonneg hnat.le ?_
      have := hA.s_lo; rw [he1] at this; linarith [(abs_le.1 heS).1, (abs_le.1 hrb).2]
    exact_mod_cast this
  have hsC : (s : ℝ) ≤ C 11 := by
    have h := hA.s_cap
    rw [he1] at h
    refine le_trans ?_ h
    rw [hsv]; refine mul_le_mul_of_nonneg_left ?_ hnat.le
    linarith [(abs_le.1 heS).2, (abs_le.1 hrb).1, (abs_le.1 hcap).2]
  have hq := hN.q_nonneg
  have hw : ∀ lam, (1 - C 0) * (1 / 2 ^ P.maskBits) ≤ U.Pm j a ξ lam := fun lam => by
    have := (abs_le.1 (hmask lam)).1
    have e : (1 - C 0) * (1 / 2 ^ P.maskBits) = 1 / 2 ^ P.maskBits - C 0 / 2 ^ P.maskBits := by ring
    linarith
  have k1 := accSum_ge P q hq (U.Pm j a ξ) hw l s
  have k2 := kept_le P q hq (TestPlan.uniformWeight P) (fun _ => by unfold TestPlan.uniformWeight; positivity) l s P.floor
  have k3 := hN.w1 l hl s hs0 hsC
  have k4 := refSum_split P hP (1 / nat) hl s P.floor
  have hEG := hN.w0_hi l hl
  have hMn := Mst_nonneg P (1 / nat) l (s + P.floor)
  have hu : (0 : ℝ) < 1 / nat := by positivity
  have hMb := Mst_le P hP hu hl (s + P.floor)
  generalize hE : refSum P (1 / nat) l 0 P.low = E at k4 hEG
  generalize hM : Mst P (1 / nat) l (s + P.floor) = M at k4 hMn hMb
  have hexpM : Real.exp (1 / nat * s) * M ≤
      K0 P nat * Real.exp (e1 + C 2) * (Real.exp Sv - Real.exp Smax) := by
    have hk0 : K0 P nat = 1 / 2 ^ P.maskBits * Real.exp (-(1 / nat * P.low)) /
        (1 - Real.exp (-(1 / nat * P.gap))) := by
      unfold K0; congr 3 <;> ring
    have hd : 0 < 1 - Real.exp (-(1 / nat * P.gap)) := by
      have hsg : (0 : ℝ) < P.gap := by exact_mod_cast hP.sg_pos
      have : Real.exp (-(1 / nat * P.gap)) < 1 := Real.exp_lt_one_iff.2 (by
        have := mul_pos hu hsg; linarith)
      linarith
    have hK0 : 0 ≤ K0 P nat := by rw [hk0]; exact div_nonneg (by positivity) hd.le
    have hm : Real.exp (1 / nat * s) * max 0 (1 - Real.exp (-(1 / nat * ((s + P.floor : ℤ) - P.low + P.gap))))
        ≤ Real.exp (e1 + C 2) * (Real.exp Sv - Real.exp Smax) := by
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero, mul_sub, mul_one]
      have hSS : 0 ≤ Real.exp Sv - Real.exp Smax := by
        linarith [Real.exp_lt_exp.2 hS]
      refine max_le (by positivity) ?_
      have a1 : Real.exp (1 / nat * s) ≤ Real.exp Sv * Real.exp (e1 + C 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by
          rw [hus']; linarith [(abs_le.1 heS).2, (abs_le.1 hrb).1])
      have a2 : Real.exp Smax * Real.exp (e1 + C 2) ≤
          Real.exp (1 / nat * s) * Real.exp (-(1 / nat * ((s + P.floor : ℤ) - P.low + P.gap))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by
          have := hA.smL
          rw [he1] at this
          push_cast
          have e : 1 / nat * (s : ℝ) + -(1 / nat * ((s : ℝ) + P.floor - P.low + P.gap)) =
              ((P.low : ℝ) - P.floor - P.gap) / nat := by field_simp; ring
          rw [e]; linarith)
      have e : Real.exp (e1 + C 2) * (Real.exp Sv - Real.exp Smax) =
          Real.exp Sv * Real.exp (e1 + C 2) - Real.exp Smax * Real.exp (e1 + C 2) := by ring
      rw [e]
      linarith [a1, a2]
    calc Real.exp (1 / nat * s) * M
        ≤ Real.exp (1 / nat * s) * (1 / 2 ^ P.maskBits * Real.exp (-(1 / nat * P.low)) *
            max 0 (1 - Real.exp (-(1 / nat * ((s + P.floor : ℤ) - P.low + P.gap)))) /
            (1 - Real.exp (-(1 / nat * P.gap)))) :=
          mul_le_mul_of_nonneg_left hMb (Real.exp_pos _).le
      _ = K0 P nat * (Real.exp (1 / nat * s) *
            max 0 (1 - Real.exp (-(1 / nat * ((s + P.floor : ℤ) - P.low + P.gap))))) := by
          rw [hk0]; field_simp
      _ ≤ K0 P nat * (Real.exp (e1 + C 2) * (Real.exp Sv - Real.exp Smax)) :=
          mul_le_mul_of_nonneg_left hm hK0
      _ = _ := by ring
  have hexpL : Real.exp (Sv - e1) * Real.exp (-r) ≤ Real.exp (1 / nat * s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by rw [hus']; linarith [(abs_le.1 heS).1])
  have hG0 : 0 ≤ TestPlan.acceptedMass P q l := by
    unfold TestPlan.acceptedMass TestPlan.acceptedSum; exact sum_nonneg fun lam _ => by
      split
      · exact mul_nonneg (by unfold TestPlan.uniformWeight; positivity) (hq _)
      · exact le_rfl
  have hP0 : (1 - C 14) / P.modulus ≤ U.P0 l := by
    rw [hN.P0_eq l]; unfold bandDensity
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.1 (hN.zstar l)).1]) ht.le
  have hP0pos : 0 < U.P0 l := lt_of_lt_of_le (div_pos (by linarith) ht) hP0
  have hgb : C 7 * K0 P nat * Real.exp (e1 + C 2) ≤ gb * U.P0 l := by
    have h := hA.gb_K
    rw [he1] at h
    have hgb0 : 0 ≤ gb := by
      have : 0 ≤ C 7 * K0 P nat * Real.exp (e1 + C 2) * P.modulus := by
        have : 0 ≤ K0 P nat := by
          unfold K0
          have hsg : (0 : ℝ) < P.gap := by exact_mod_cast hP.sg_pos
          have : Real.exp (-(P.gap / nat)) < 1 := Real.exp_lt_one_iff.2 (by
            have := div_pos hsg hnat; linarith)
          have : 0 < 1 - Real.exp (-(P.gap / nat)) := by linarith
          positivity
        positivity
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < 1 - C 14)
      linarith
    calc C 7 * K0 P nat * Real.exp (e1 + C 2) = C 7 * K0 P nat * Real.exp (e1 + C 2) * P.modulus / P.modulus := by
          field_simp
      _ ≤ gb * (1 - C 14) / P.modulus := div_le_div_of_nonneg_right h ht.le
      _ = gb * ((1 - C 14) / P.modulus) := by ring
      _ ≤ gb * U.P0 l := mul_le_mul_of_nonneg_left hP0 hgb0
  generalize hF : (1 - C 0) * (1 - C 10) * Real.exp (-e1) / (1 + C 9) = F
  have hF1 : F ≤ 1 := by
    rw [← hF, div_le_one (by linarith)]
    have a : (1 - C 0) * (1 - C 10) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
    have b : Real.exp (-e1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := mul_le_mul a b (Real.exp_pos _).le zero_le_one
    linarith
  have hρ1 : (1 - F) * Real.exp Sv ≤ ρ1 * Real.exp Smax := by
    have h := hA.ρ1_lo
    rw [he1] at h
    have h1 : Real.exp Sv ≤ Real.exp (cap - Smax) * Real.exp Smax := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hcap).2])
    calc (1 - F) * Real.exp Sv ≤ (1 - F) * (Real.exp (cap - Smax) * Real.exp Smax) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((1 - F) * Real.exp (cap - Smax)) * Real.exp Smax := by ring
      _ ≤ ρ1 * Real.exp Smax := mul_le_mul_of_nonneg_right (by rw [← hF]; exact h) (Real.exp_pos _).le
  have hpa : (U.acts P q S).pa j a l ξ = TestPlan.acceptedSum P q (U.Pm j a ξ) l (U.Sint j a (S.x ξ)) := rfl
  rw [hx, hs] at hpa
  have hg : (U.acts P q S).g j a l = Real.exp (-U.r j a) * TestPlan.acceptedMass P q l / U.P0 l := rfl
  rw [hr] at hg
  have hP0' : (U.acts P q S).P0 j a l = U.P0 l := rfl
  rw [hpa, hg, hP0']
  have lhs : U.P0 l * (Real.exp (-r) * TestPlan.acceptedMass P q l / U.P0 l * Real.exp Sv -
      gb * (Real.exp Sv - Real.exp Smax) - ρ1 * (Real.exp (-r) * TestPlan.acceptedMass P q l / U.P0 l * Real.exp Smax)) =
      Real.exp (-r) * TestPlan.acceptedMass P q l * Real.exp Sv - gb * U.P0 l * (Real.exp Sv - Real.exp Smax) -
        ρ1 * (Real.exp (-r) * TestPlan.acceptedMass P q l) * Real.exp Smax := by
    field_simp
  rw [lhs]
  have chain : (1 - C 0) * (C 7 * (1 - C 10) * (Real.exp (1 / nat * s) * (E - M))) ≤
      TestPlan.acceptedSum P q (U.Pm j a ξ) l s := by
    rw [← k4]
    refine le_trans ?_ k1
    refine mul_le_mul_of_nonneg_left (k3.trans k2) (by linarith)
  have hmain : F * (Real.exp (-r) * TestPlan.acceptedMass P q l * Real.exp Sv) ≤
      (1 - C 0) * (C 7 * (1 - C 10) * (Real.exp (1 / nat * s) * E)) := by
    have hEb : TestPlan.acceptedMass P q l / (C 7 * (1 + C 9)) ≤ E := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : Real.exp (Sv - e1) * Real.exp (-r) * (TestPlan.acceptedMass P q l / (C 7 * (1 + C 9))) ≤
        Real.exp (1 / nat * s) * E :=
      mul_le_mul hexpL hEb (div_nonneg hG0 (by positivity)) (Real.exp_pos _).le
    have e : F * (Real.exp (-r) * TestPlan.acceptedMass P q l * Real.exp Sv) = (1 - C 0) * (C 7 * (1 - C 10) *
        (Real.exp (Sv - e1) * Real.exp (-r) * (TestPlan.acceptedMass P q l / (C 7 * (1 + C 9))))) := by
      rw [← hF, Real.exp_sub, Real.exp_neg e1]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (mul_nonneg c7.le (by linarith))) (by linarith)
  have hMterm : (1 - C 0) * (C 7 * (1 - C 10) * (Real.exp (1 / nat * s) * M)) ≤
      gb * U.P0 l * (Real.exp Sv - Real.exp Smax) := by
    have a : (1 - C 0) * (C 7 * (1 - C 10) * (Real.exp (1 / nat * s) * M)) ≤
        C 7 * (Real.exp (1 / nat * s) * M) := by
      have h0 : 0 ≤ C 7 * (Real.exp (1 / nat * s) * M) :=
        mul_nonneg c7.le (mul_nonneg (Real.exp_pos _).le hMn)
      have h1 : (1 - C 0) * (1 - C 10) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
      have e : (1 - C 0) * (C 7 * (1 - C 10) * (Real.exp (1 / nat * s) * M)) =
          ((1 - C 0) * (1 - C 10)) * (C 7 * (Real.exp (1 / nat * s) * M)) := by ring
      rw [e]
      exact mul_le_of_le_one_left h0 h1
    have b : C 7 * (Real.exp (1 / nat * s) * M) ≤
        C 7 * (K0 P nat * Real.exp (e1 + C 2) * (Real.exp Sv - Real.exp Smax)) :=
      mul_le_mul_of_nonneg_left hexpM c7.le
    have c : C 7 * (K0 P nat * Real.exp (e1 + C 2) * (Real.exp Sv - Real.exp Smax)) ≤
        gb * U.P0 l * (Real.exp Sv - Real.exp Smax) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hgb (by linarith [Real.exp_lt_exp.2 hS])
    linarith
  have hsplit : (1 - C 0) * (C 7 * (1 - C 10) * (Real.exp (1 / nat * s) * (E - M))) =
      (1 - C 0) * (C 7 * (1 - C 10) * (Real.exp (1 / nat * s) * E)) -
        (1 - C 0) * (C 7 * (1 - C 10) * (Real.exp (1 / nat * s) * M)) := by ring
  have hr1 : (1 - F) * (Real.exp (-r) * TestPlan.acceptedMass P q l * Real.exp Sv) ≤
      ρ1 * (Real.exp (-r) * TestPlan.acceptedMass P q l) * Real.exp Smax := by
    have := mul_le_mul_of_nonneg_left hρ1 (mul_nonneg (Real.exp_pos (-r)).le hG0)
    calc (1 - F) * (Real.exp (-r) * TestPlan.acceptedMass P q l * Real.exp Sv)
        = Real.exp (-r) * TestPlan.acceptedMass P q l * ((1 - F) * Real.exp Sv) := by ring
      _ ≤ Real.exp (-r) * TestPlan.acceptedMass P q l * (ρ1 * Real.exp Smax) := this
      _ = _ := by ring
  have e2 : Real.exp (-r) * TestPlan.acceptedMass P q l * Real.exp Sv =
      F * (Real.exp (-r) * TestPlan.acceptedMass P q l * Real.exp Sv) +
        (1 - F) * (Real.exp (-r) * TestPlan.acceptedMass P q l * Real.exp Sv) := by ring
  linarith [chain, hmain, hMterm, hsplit, hr1, e2]

end Mldsa.LawG.VG
