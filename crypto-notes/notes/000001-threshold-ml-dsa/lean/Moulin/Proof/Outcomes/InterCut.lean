import Moulin.Proof.Outcomes.InterLaw
import Moulin.Proof.Renyi.AdLik
import Moulin.Proof.Renyi.AdXStep

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Outcomes.InterD

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
variable {Ξ : Type} [Fintype Ξ]

section Weights

variable {ρ Smax cap : ℝ} {A : ActsD Y V D}

lemma w_alL (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hshut : ∀ j a d x, A.g j a d = 0 → A.p j a d x = 0) (j : J) (a : V) (d : D) (x : ι → ℝ) :
    A.w j a d * A.alL j (a, d) x = A.p j a d x := by
  by_cases h : A.g j a d = 0
  · simp [ActsD.alL, ActsD.w, h, hshut j a d x h]
  · exact w_mul_div hpos h _

lemma wts_real (h0 : ∀ j a d, 0 ≤ A.g j a d) (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hp0 : ∀ j a d x, 0 ≤ A.p j a d x) (hshut : ∀ j a d x, A.g j a d = 0 → A.p j a d x = 0)
    (hbe : ∀ j b x, 0 ≤ A.beL ρ Smax cap j b x) :
    Wts A A (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl,
    fun j b x => div_nonneg (hp0 j b.1 b.2 x) (w_nonneg h0 j b.1 b.2), hbe,
    w_alL hpos hshut, sum_w_be hpos hshut ρ Smax cap⟩

lemma wts_sim (h0 : ∀ j a d, 0 ≤ A.g j a d) (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hlt : ∀ j a, ∑ d, A.g j a d < 1) :
    Wts A A.sim (A.lab ρ Smax cap).sim (fun j b x => (A.lab ρ Smax cap).sim.p j b x)
      (fun j b x => 1 - (A.lab ρ Smax cap).sim.p j b x) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun j b x => sum_nonneg fun d _ => h0 j b.1 d,
    fun j b x => sub_nonneg.2 (hlt j b.1).le, fun j a d x => ?_, fun j a x => ?_⟩
  · change A.g j a d / (∑ d', A.g j a d') * (∑ d', A.g j a d') = A.g j a d
    exact div_mul_cancel₀ _ (hpos j a).ne'
  · change ∑ d, A.w j a d * (1 - ∑ d', A.g j a d') = 1 - ∑ d, A.g j a d
    rw [← sum_mul, sum_w hpos, one_mul]

end Weights

section Dens

variable {ρ Smax cap : ℝ} {A : ActsD Y V D}

lemma RpL_nonneg (hρ : ρ ^ 2 < 1) (h0 : ∀ j a d, 0 ≤ A.g j a d) (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hlt : ∀ j a, ∑ d, A.g j a d < 1) (hp0 : ∀ j a d x, 0 ≤ A.p j a d x)
    (hbe : ∀ j b x, 0 ≤ A.beL ρ Smax cap j b x) (S : Src Ξ ι) (s : St ι J (V × D)) :
    0 ≤ RpL S ρ Smax cap A s :=
  sum_nonneg fun c _ => mul_nonneg (S.w_nonneg c) (lik_nonnegL hρ (fun j b => hpos j b.1)
    (fun j b => hlt j b.1) (fun j b x => div_nonneg (hp0 j b.1 b.2 x) (w_nonneg h0 j b.1 b.2))
    hbe s _)

lemma RpL_meas (hρ : ρ ^ 2 < 1) (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hlt : ∀ j a, ∑ d, A.g j a d < 1) (S : Src Ξ ι) (dd : Dst J (V × D)) :
    Measurable fun y => RpL S ρ Smax cap A (dd, y) := by
  obtain ⟨-, -, -, hl⟩ := (specLik : SpecLik ι J (V × D)) Y ρ (A.lab ρ Smax cap) hρ
    (fun j b => hpos j b.1) (fun j b => hlt j b.1)
  exact Finset.measurable_sum _ fun c _ =>
    ((hl A.alL (A.beL ρ Smax cap)).2.1 dd (S.x c)).const_mul _

lemma RpL_init (hρ : ρ ^ 2 < 1) (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hlt : ∀ j a, ∑ d, A.g j a d < 1) (S : Src Ξ ι) : RpL S ρ Smax cap A (init ι J (V × D)) = 1 := by
  obtain ⟨-, -, -, hl⟩ := (specLik : SpecLik ι J (V × D)) Y ρ (A.lab ρ Smax cap) hρ
    (fun j b => hpos j b.1) (fun j b => hlt j b.1)
  simp only [RpL, Dens, Src.Ex, (hl A.alL (A.beL ρ Smax cap)).1, mul_one, S.sum_w]

theorem RpL_step (hρ : ρ ^ 2 < 1) (_h0 : ∀ j a d, 0 ≤ A.g j a d) (hpos : ∀ j a, 0 < ∑ d, A.g j a d)
    (hlt : ∀ j a, ∑ d, A.g j a d < 1) (hshut : ∀ j a d x, A.g j a d = 0 → A.p j a d x = 0)
    (S : Src Ξ ι) (s : St ι J (V × D)) (j : J) (a : V) (hs : s.1 j = none) :
    (∀ d, Integrable (fun z => RpL S ρ Smax cap A (accU Y s j (a, d) z)) (γ ι)) ∧
      A.EstepD ρ Smax cap (RpL S ρ Smax cap A) s j a = RpL S ρ Smax cap A s := by
  have hg0 : ∀ j b, 0 < (A.lab ρ Smax cap).g j b := fun j b => hpos j b.1
  have hg1 : ∀ j b, (A.lab ρ Smax cap).g j b < 1 := fun j b => hlt j b.1
  have h := fun d => XL.estep_core specLik hρ hg0 hg1 S A.alL (A.beL ρ Smax cap) s j (a, d) hs
    (fun _ => 1) (fun _ => 1)
  refine ⟨fun d => by
    have h1 := (h d).1
    simp only [mul_one] at h1
    exact h1, ?_⟩
  have e : ∀ d, Estep (A.lab ρ Smax cap) (RpL S ρ Smax cap A) s j (a, d) =
      S.Ex (fun x => lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) s x *
        (A.alL j (a, d) x + A.beL ρ Smax cap j (a, d) x)) := fun d => by
    have := (h d).2
    simp only [mul_one] at this
    exact this
  simp only [ActsD.EstepD, e]
  rw [show RpL S ρ Smax cap A s = S.Ex (fun x => lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) s x)
    from rfl]
  simp only [Src.Ex, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have key : ∑ d, A.w j a d * (A.alL j (a, d) (S.x c) + A.beL ρ Smax cap j (a, d) (S.x c)) = 1 := by
    simp only [mul_add, sum_add_distrib]
    rw [sum_w_al hpos hshut j a (S.x c), sum_w_be hpos hshut ρ Smax cap j a (S.x c)]
    ring
  calc ∑ d, A.w j a d * (S.w c * (lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) s (S.x c) *
        (A.alL j (a, d) (S.x c) + A.beL ρ Smax cap j (a, d) (S.x c))))
      = S.w c * lik ρ (A.lab ρ Smax cap) A.alL (A.beL ρ Smax cap) s (S.x c) *
          ∑ d, A.w j a d * (A.alL j (a, d) (S.x c) + A.beL ρ Smax cap j (a, d) (S.x c)) := by
        rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
    _ = _ := by rw [key, mul_one]

end Dens

section Cut

variable (Y) in
def ntouchL (ch : ∀ t, HsD A₀ D ι t → Move β J V) (t : ℕ) (h : HsL A₀ D ι t) : ℕ :=
  (univ.filter fun B => nused (stL Y ch B t h).1 ≠ 0).card

lemma ntouchL_le (ch : ∀ t, HsD A₀ D ι t → Move β J V) (t : ℕ) (h : HsL A₀ D ι t) {M : ℕ}
    (hM : (usedD ch t (projH t h)).card ≤ M) : ntouchL Y ch t h ≤ min (Fintype.card β) M := by
  refine le_min ((card_filter_le _ _).trans (by rw [card_univ])) ?_
  refine le_trans ?_ ((sum_nusedL_le (Y := Y) ch t h).trans hM)
  rw [ntouchL, card_eq_sum_ones]
  calc ∑ B ∈ univ.filter (fun B => nused (stL Y ch B t h).1 ≠ 0), 1
      ≤ ∑ B ∈ univ.filter (fun B => nused (stL Y ch B t h).1 ≠ 0), nused (stL Y ch B t h).1 :=
        sum_le_sum fun B hB => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hB).2
    _ ≤ ∑ B, nused (stL Y ch B t h).1 := sum_le_sum_of_subset (filter_subset _ _)

lemma estep_congr {L : Acts Y (V × D)} {f f' : St ι J (V × D) → ℝ} {s : St ι J (V × D)} {j : J}
    {b : V × D} (ha : ∀ z, f (accU Y s j b z) = f' (accU Y s j b z))
    (hr : f (rejU s j b) = f' (rejU s j b)) : Estep L f s j b = Estep L f' s j b := by
  unfold Estep
  rw [integral_congr_ae (Filter.Eventually.of_forall ha), hr]

end Cut

end Moulin.Proof.Outcomes.InterD
