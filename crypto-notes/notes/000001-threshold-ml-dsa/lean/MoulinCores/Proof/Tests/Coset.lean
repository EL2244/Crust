import MoulinCores.Proof.Tests.Blind
import MoulinCores.Proof.Gauss

/-! # From the draw in two steps to the draw on the coset -/
set_option exponentiation.threshold 1300
noncomputable section
namespace MoulinCores
open Common Common.Gauss Common.KeyOnly Function Classical Tests
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {N : Counts}

namespace Tests
/-! ## The factor -/
/-- A finer bound on the price of the two steps. -/
def fine : ℝ≥0∞ := .ofReal (1 + 1 / 2 ^ 340)
theorem fine_pow : ENNReal.ofReal ((1 + delta 4) / (1 - delta 4)) ^ 1280 ≤ fine := by
  have d0 := delta_nonneg 4
  have d1 : delta 4 ≤ 1 / 2 ^ 400 := by
    have h1 := pi_sq_gt
    have h2 := Real.log_two_lt_d9
    have : delta 4 ≤ (2 : ℝ) ^ (-(400 : ℝ)) := by apply delta_le_rpow (by norm_num) <;> nlinarith
    exact this.trans_eq (by rw [← bits]; exact_mod_cast bits_nat 400)
  generalize delta 4 = d at *
  have s : (1 / 2 ^ 400 : ℝ) < 1 / 10000 := by norm_num
  have h1 : (1 + d) / (1 - d) ≤ (1 - 2 * d)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h3 : 0 < 1 - 1280 * (2 * d) := by linarith
  have h0 : 0 ≤ (1 + d) / (1 - d) := div_nonneg (by linarith) (by linarith)
  have h2 : 1 - 1280 * (2 * d) ≤ (1 - 2 * d) ^ 1280 := by
    have := one_add_mul_le_pow (a := -(2 * d)) (by linarith) 1280
    rwa [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, Nat.cast_ofNat] at this
  rw [fine, ← ENNReal.ofReal_pow h0]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ h0 h1 _).trans ?_)
  rw [inv_pow]
  refine (inv_anti₀ h3 h2).trans ?_
  rw [inv_le_comm₀ h3 (by norm_num)]
  refine le_trans ?_ (show 1 - 1280 * (2 * (1 / 2 ^ 400 : ℝ)) ≤ 1 - 1280 * (2 * d) by gcongr)
  norm_num
theorem fine_le : evenFactor * fine * evenFactor ≤ .ofReal smoothFactor := by
  have e : bits 110 = 1 / 2 ^ 110 := by exact_mod_cast bits_nat 110
  rw [evenFactor, fine, smoothFactor, e, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem twoSteps_fine (ok : p.Ok) {π : Plan p} (hs : p.sure ≤ #π.honest) (u : Vec 5 ℝ) :
    RatioLe fine ((table.bind (smoothed p.k (π.offset u))).bind π.rest) (π.response u) := by
  rw [response_eq, PMF.bind_bind]
  refine .bind_right _ fun x _ => ?_
  obtain ⟨a, b, -⟩ := ok.rest_ge hs
  have v := smoothing_ge ok.scale
  have s32 : (75 : ℝ) ≤ √32 * 1183 := by nlinarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 32 by norm_num)]
  have a1 : (75 : ℝ) ≤ √(smoothing p.k) := Real.le_sqrt_of_sq_le (by linarith)
  have a2 := s32.trans a
  have h2 : (√(#π.honest) * p.dev.1) ^ 2 = √(smoothing p.k) ^ 2 + √(#π.honest * p.dev.1 ^ 2 - smoothing p.k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith [(ok.summed hs).1])]
    ring
  have c (i) := (conv_gauss (α := 4) (by linarith) (by linarith) (by linarith) h2 (by norm_num) (by
    refine pow_le_pow_left₀_sq (by positivity) ?_
    rw [mul_pow, h2, mul_pow]
    generalize √(smoothing p.k) = x at *
    generalize √(#π.honest * p.dev.1 ^ 2 - smoothing p.k) = y at *
    have x2 : 75 ^ 2 ≤ x ^ 2 := by nlinarith
    have y2 : 75 ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith) (stepSize p.k * x i + π.offset u i) 0).1
  simp only [add_zero] at c
  rw [twoSteps_eq ok hs]
  exact (ratioLe_indep₂ c fun _ => .refl _).mono (by rw [one_pow, mul_one]; exact fine_pow)

/-- A mixture of draws, each given one image, against one draw given this image. -/
theorem ratioLe_given_mix {α β γ : Type} {k₁ k₂ k₃ : ℝ≥0∞} {Q : PMF γ} {d : γ → PMF α} {e : PMF α} {f : α → β} {u : PMF β} {t : β}
    (ut : u t ≠ 0) (h₁ : ∀ z, RatioLe k₁ u ((d z).map f)) (h₂ : RatioLe k₂ (Q.bind d) e) (h₃ : RatioLe k₃ (e.map f) u) :
    RatioLe (k₁ * k₂ * k₃) (Q.bind fun z => given (d z) (f · = t)) (given e (f · = t)) := by
  have ev (P : PMF α) : P.map f t = P.toOuterMeasure {x | f x = t} := by rw [← mean_ind_eq, mean_map, mean_ind]
  refine ratioLe_of_means fun φ _ => ?_
  rw [← ENNReal.mul_le_mul_iff_right ut (u.apply_ne_top t), mean_bind, ← mean_mul]
  calc _ ≤ mean Q fun z => k₁ * mean (d z) fun x => if f x = t then φ x else 0 := by
        refine mean_mono _ fun z _ => ?_
        rw [← mul_mean_given, ← ev, ← mul_assoc]
        exact mul_le_mul_left (h₁ z t) _
    _ ≤ k₁ * (k₂ * mean e fun x => if f x = t then φ x else 0) := by
        rw [mean_mul, ← mean_bind]; exact mul_le_mul_right (h₂.mean_le _) _
    _ ≤ k₁ * (k₂ * (k₃ * u t * mean (given e (f · = t)) φ)) := by
        rw [← mul_mean_given, ← ev]; gcongr; exact h₃ t
    _ = _ := by ring

theorem midTest_ratio (ok : p.Ok) {k : Public} (g : Good k.1.2) (s : Seen p) (a : Name) (v : View) (hs : p.sure ≤ #(s.plan a).honest) :
    RatioLe (.ofReal smoothFactor) (midTest k s a v) (blindTest k s a v) := by
  have mix := (ratioLe_given_mix (t := s.coset k.2 a v) (by rw [unif_apply]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
    (fun z => (rest_even ok hs g z).2) (twoSteps_fine ok hs (s.moves a)) (response_even ok hs g (s.moves a)).1).mono fine_le
  simp only [midTest, blindTest, coinTest, bind, PMF.bind_bind]
  refine .bind_right _ fun b _ => ?_
  cases b
  · simp only [Bool.false_eq_true, if_false]
    refine .of_eq ?_ (ENNReal.one_le_ofReal.2 one_le_smoothFactor)
    exact PMF.pure_bind _ _
  · have := mix.map fun Z => some (modq Z.1)
    simpa only [if_true, PMF.monad_map_eq_map, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.bind_bind, Function.comp_def,
      Seen.finish] using this

/-! ## An attempt is tested at most once -/
/-- The counts of the record, and the plans behind rounded, settled and agreed attempts. -/
structure Counted (N : Counts) (s : Seen p) : Prop where
  counts : ∃ T U : Finset Name, U ⊆ T ∧ #T = s.tries ∧ #U = s.tests ∧ (∀ a, a ∈ T ↔ s.plans a ≠ none) ∧
    ∀ a ∈ U, (s.plan a).nonce ∈ s.tested
  cap : s.tries ≤ N.tries
  sure : ∀ a, s.plans a ≠ none → p.sure ≤ #(s.plan a).honest
  turn : ∀ a, s.turn a ≠ none → s.plans a ≠ none
  settled : ∀ a ∈ s.settled, s.plans a ≠ none
  agreed : ∀ a, s.agreed a ≠ none → s.plans a ≠ none

theorem Counted.start : Counted N ({} : Seen p) :=
  ⟨⟨∅, ∅, by simp, rfl, rfl, by simp, by simp⟩, Nat.zero_le _, by simp, by simp, by simp, by simp⟩

theorem Counted.room {s : Seen p} {a v} (h : Counted N s) (ha : s.Allows N (.verdict a v)) :
    ∃ T U : Finset Name, insert a U ⊆ T ∧ a ∉ U ∧ #T = s.tries ∧ #U = s.tests ∧ (∀ a, a ∈ T ↔ s.plans a ≠ none) ∧
      ∀ a ∈ U, (s.plan a).nonce ∈ s.tested := by
  obtain ⟨T, U, sub, cT, cU, hT, hU⟩ := h.counts
  exact ⟨T, U, insert_subset ((hT a).2 (h.agreed a (by rw [ha.1]; simp))) sub, fun m => ha.2.2.2.1 (hU a m), cT, cU, hT, hU⟩

theorem Counted.keep (s : Seen p) (x : Ask p) (r : x.Reply) (h : Counted N s) (ha : s.Allows N x) : Counted N (s.note x r) := by
  cases x with
  | start a π =>
    obtain ⟨T, U, sub, cT, cU, hT, hU⟩ := h.counts
    have aT : a ∉ T := fun m => (hT a).1 m ha.1
    have mono (b) (hb : s.plans b ≠ none) : update s.plans a (some π) b ≠ none := by
      rw [update_apply]; split_ifs <;> simp [hb]
    refine ⟨⟨insert a T, U, sub.trans (subset_insert ..), by rw [card_insert_of_notMem aT, cT]; rfl, cU, fun b => ?_, fun b m => ?_⟩,
      ha.2.1, fun b hb => ?_, fun b hb => mono b (h.turn b hb), fun b hb => mono b (h.settled b hb), fun b hb => mono b (h.agreed b hb)⟩
    · simp only [Seen.note, mem_insert, hT, update_apply]
      split_ifs with e <;> simp [e]
    · have : b ≠ a := fun e => aT (e ▸ sub m)
      simpa only [Seen.note, Seen.plan, update_of_ne this] using hU b m
    · by_cases e : b = a
      · subst e; simpa only [Seen.note, Seen.plan, update_self, Option.getD_some] using ha.2.2.2.2.1
      · simp only [Seen.note, Seen.plan, update_of_ne e] at hb ⊢; exact h.sure b hb
  | round a J υ v =>
    refine ⟨h.counts, h.cap, h.sure, fun b hb => ?_, h.settled, h.agreed⟩
    by_cases e : b = a
    · exact e ▸ ha.1
    · simp only [Seen.note, update_of_ne e] at hb; exact h.turn b hb
  | settle a msg =>
    refine ⟨h.counts, h.cap, h.sure, h.turn, fun b hb => ?_, h.agreed⟩
    rcases hb with rfl | hb
    · exact h.turn _ ha.1.1
    · exact h.settled b hb
  | truth a v =>
    simp only [Seen.note]
    split_ifs
    · refine ⟨h.counts, h.cap, h.sure, h.turn, h.settled, fun b hb => ?_⟩
      by_cases e : b = a
      · subst e; exact h.settled _ ha.1.1
      · simp only [update_of_ne e] at hb; exact h.agreed b hb
    · exact h
  | verdict a v =>
    obtain ⟨T, U, sub, aU, cT, cU, hT, hU⟩ := h.room ha
    refine ⟨⟨T, insert a U, sub, cT, by rw [card_insert_of_notMem aU, cU]; rfl, hT, fun b m => ?_⟩, h.cap, h.sure, h.turn, h.settled,
      h.agreed⟩
    rcases mem_insert.1 m with rfl | m
    · exact .inl rfl
    · exact .inr (hU b m)
  | _ => exact ⟨h.counts, h.cap, h.sure, h.turn, h.settled, h.agreed⟩
end Tests

theorem stepCoset : StepCoset := by
  intro p N k ok g
  have e1 := one_le_smoothFactor
  have m1 : 1 ≤ ENNReal.ofReal smoothFactor := ENNReal.one_le_ofReal.2 e1
  rw [show blind N k = blindWith N k (blindTest k) from funext fun x => funext (blind_eq x)]
  refine bounded_of_mean (Φ := fun y => .ofReal smoothFactor ^ N.tries * y) (fun y hy => ?_) (fun y hy => by positivity) fun D => ?_
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hy)]
  refine blindWith_bound (Φ := fun n y => .ofReal smoothFactor ^ n * y) N.tries (Counted N) Counted.keep
    (fun n y _ => le_mul_of_one_le_left' (one_le_pow_of_one_le' m1 n)) (fun n β P g => (mean_mul ..).le) (fun s a v h ha => ?_)
    (fun s a v n h ha f g' _ fg => ?_) Counted.start D
  · obtain ⟨T, U, sub, aU, cT, cU, -⟩ := h.room ha
    have := card_le_card sub
    rw [card_insert_of_notMem aU] at this
    have := h.cap
    omega
  · have r := midTest_ratio ok g s a v (h.sure a (h.agreed a (by rw [ha.1]; simp)))
    refine (mean_mono _ fun r _ => fg r).trans ?_
    rw [mean_mul, pow_succ, mul_assoc]
    exact mul_le_mul_right (r.mean_le _) _

end MoulinCores
