import Gyre.Band.Proof.Near
import Gyre.Band.Proof.Step
/-! # The cap on the band is seldom passed -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open Gyre.Online (View Short cOf law_map pr_eq_law)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

theorem mean_tilt {p : Fq → Prop} [DecidablePred p] {χ : ℝ} (h : (#{x | p x} : ℝ) / q ≤ χ) :
    𝔼 x : Fq, (if p x then 34 / 25 else 1 : ℝ) ≤ 1 + 9 / 25 * χ := by
  have e : 𝔼 x : Fq, (if p x then 34 / 25 else 1 : ℝ) = 34 / 25 * 𝔼 x : Fq, (if p x then 1 else 25 / 34 : ℝ) := by
    rw [mul_expect]
    exact expect_congr rfl fun x _ => by split_ifs <;> norm_num
  have := mean_ite (b := 25 / 34) (by norm_num) h
  rw [e]; linarith

set_option exponentiation.threshold 2000 in
theorem tilt_number : (1 + 9 / 25 * chiR) ^ 1536 * (1 + 9 / 25 * chiZ) ^ 1280 / (34 / 25) ^ 121 ≤ 1 / 160 := by
  have e1 : 1 + 9 / 25 * chiR = 211927177 / 209510425 := by unfold chiR; norm_num [q]
  have e2 : 1 + 9 / 25 * chiZ = 211897873 / 209510425 := by unfold chiZ; norm_num [q]
  have : 211927177 ^ 1536 * 211897873 ^ 1280 * 25 ^ 121 * 160 ≤ 209510425 ^ 1536 * 209510425 ^ 1280 * 34 ^ 121 := by
    decide +kernel
  rw [e1, e2, div_pow, div_pow, div_pow, div_mul_div_comm, div_div_div_eq, div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul]
  exact_mod_cast this

theorem band_tail (d : Vec 6 Fq) (e : Vec 6 (ZMod 16) → Vec 6 ℤ) :
    𝔼 v : View, (if #(bandZ v) + #(bandR d (e v.1) v) ≤ 120 then 0 else 1 : ℝ) ≤ 1 / 160 := by
  have n (p : Fq → Prop) [DecidablePred p] : 0 ≤ 𝔼 y, (if p y then 34 / 25 else 1 : ℝ) :=
    expect_nonneg fun y _ => by split_ifs <;> norm_num
  have mark (v : View) : (if #(bandZ v) + #(bandR d (e v.1) v) ≤ 120 then 0 else 1 : ℝ) ≤
      (∏ k, if InR (d k) (v.1 k) (e v.1 k) (v.2.2 k) then 34 / 25 else 1) *
        (∏ i, if InZ (v.2.1 i) then 34 / 25 else 1) / (34 / 25) ^ 121 := by
    have a : (∏ k, if InR (d k) (v.1 k) (e v.1 k) (v.2.2 k) then 34 / 25 else 1 : ℝ) = (34 / 25) ^ #(bandR d (e v.1) v) := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact congrArg _ (congrArg _ (Finset.ext fun k => mem_filter.trans (by rw [bandR, mem_filter]; rfl)))
    have b : (∏ i, if InZ (v.2.1 i) then 34 / 25 else 1 : ℝ) = (34 / 25) ^ #(bandZ v) := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact congrArg _ (congrArg _ (Finset.ext fun k => mem_filter.trans (by rw [bandZ, mem_filter]; rfl)))
    rw [a, b, ← pow_add]
    generalize #(bandZ v) = x
    generalize #(bandR d (e v.1) v) = y
    split_ifs with h
    · positivity
    · exact (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (expect_le_expect fun v _ => mark v).trans (le_trans ?_ tilt_number)
  rw [← expect_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have split := expect_three (α := Vec 6 (ZMod 16)) (β := Vec 5 Fq) (γ := Vec 6 Fq)
    (fun w z => ∏ k, if InR (d k) (w k) (e w k) (z k) then (34 / 25 : ℝ) else 1)
    fun y => ∏ i, if InZ (y i) then (34 / 25 : ℝ) else 1
  refine split.trans_le (expect_le univ_nonempty fun w _ => ?_)
  rw [expect_pi fun k z => if InR (d k) (w k) (e w k) z then (34 / 25 : ℝ) else 1,
    expect_pi fun _ y => if InZ y then (34 / 25 : ℝ) else 1]
  have a := prod_le_prod₀ (s := univ) (fun k _ => n (InR (d k) (w k) (e w k))) fun k _ =>
    mean_tilt (shareR (d k) (w k) (e w k))
  have b := prod_le_prod₀ (s := (univ : Finset (Fin (5 * 256)))) (fun _ _ => n InZ) fun _ _ => mean_tilt shareZ
  rw [prod_const (1 + 9 / 25 * chiR), card_univ, Fintype.card_fin] at a
  rw [prod_const (1 + 9 / 25 * chiZ), card_univ, Fintype.card_fin] at b
  exact mul_le_mul a b (prod_nonneg fun _ _ => n _) ((prod_nonneg fun k _ => n _).trans a)

theorem pr_event {α β : Type} (p : Online.Closed α) (f : α → β) (E : β → Prop) :
    Env.closed.Pr ((fun a => E (f a)) <$> p) = ((law (f <$> p)).toOuterMeasure {b | E b}).toReal := by
  rw [pr_eq_law, ← mean_ind_true, ← mean_ind, law_map, law_map, mean_map, mean_map]

attribute [local irreducible] bandZ bandR cOf in
theorem stopsSeldom : Stops := by
  intro H A s d mu h1 h2
  have flat' : ((law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash H) (image A s) d mu)).toOuterMeasure
      {b | b.2 = none}).toReal ≤ 1 / 160 := by
    rw [flat_event]
    refine le_trans (expect_le_expect fun v _ => expect_le univ_nonempty fun m _ => ?_)
      (band_tail d fun w => scale (cOf H mu w) (low (image A s)))
    split_ifs with h
    · rw [ind_neg, ENNReal.toReal_zero]
      rw [earlyAt, opened, if_pos h]
      exact Option.some_ne_none _
    · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact ind_le_one _)
  refine ⟨(pr_event _ (fun x : Shown => (x.1, x.2.1)) (·.2 = none)).trans_le flat', ?_⟩
  refine (pr_event _ (fun r : Shown × Option Sig => (r.1.1, r.1.2.1)) (·.2 = none)).trans_le ?_
  exact (event_le_add_statDist _ _ _).trans (add_le_add flat' (statDist_le_irregular H A s d mu ⟨h1, h2⟩))
end Gyre.Band
