import MoulinCores.Witness.KeyMoments
import MoulinCores.Proof.Plan
import AllLive.Proof.Facts.Table
import AllLive.Proof.Facts.Rate

/-! # The key test and the filter pass often

Both bounds come from second moments, by Cantelli's inequality. They are far below the measured shares, 0.99 for keys and 0.985 for
challenges. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Classical
open Finset hiding image
open scoped ENNReal
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

section Keys
open Graupel.Proof.Sign.Stock (Draw Ix keyOf chance_stock)
theorem share_le (E : Pair → Prop) {r : ℝ} {inst : DecidablePred fun ω : Draw Ix => E (keyOf ω)}
    (h : (#(@filter _ _ inst univ) : ℝ) / Fintype.card (Draw Ix) ≤ r) : Stock.key.toOuterMeasure {s | E s} ≤ .ofReal r := by
  obtain rfl : inst = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  have c := chance_stock E
  rw [Graupel.chance] at c
  rw [c, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card _),
    ← ENNReal.ofReal_div_of_pos Graupel.Proof.Sign.Stock.card_pos]
  exact ENNReal.ofReal_le_ofReal h
/-- A stock key fails the key test with chance at most 0.3993. -/
theorem keyFails : Stock.key.toOuterMeasure {s | ¬ KeyTest s.1} ≤ .ofReal 0.3993 := by
  have a := share_le (fun s => ¬ cross s.1 s.1 0 ≤ 9125) Moments.long
  have b := share_le (fun s => ¬ sideSquares (cross s.1 s.1) ≤ 10212485) Moments.spread
  refine le_trans (le_trans (MeasureTheory.measure_mono fun s hs => ?_) (MeasureTheory.measure_union_le _ _)) ((add_le_add a b).trans ?_)
  · exact not_and_or.1 hs
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- One coefficient of a stock key is zero with chance one in nine. -/
theorem zero_at (a : Ix) : (#{ω : Draw Ix | -4 + ((ω a : ℕ) : ℤ) = 0} : ℝ) / Fintype.card (Draw Ix) ≤ 1 / 9 := by
  have := Graupel.Proof.Sign.Stock.mean_at a fun v : Fin 9 => if -4 + ((v : ℕ) : ℤ) = 0 then 1 else 0
  rw [Graupel.Proof.Sign.Stock.mean, sum_boole, sum_boole, show #{v : Fin 9 | -4 + ((v : ℕ) : ℤ) = 0} = 1 by decide] at this
  exact this.le.trans (by norm_num)
theorem partZero : Stock.key.toOuterMeasure {s | s.1 0 = 0} ≤ .ofReal (1 / 9) ∧ Stock.key.toOuterMeasure {s | s.2 0 = 0} ≤ .ofReal (1 / 9) :=
  ⟨share_le (fun s => s.1 0 = 0) (zero_at (Graupel.Proof.Sign.Stock.flat.symm (.inl 0))),
    share_le (fun s => s.2 0 = 0) (zero_at (Graupel.Proof.Sign.Stock.flat.symm (.inr 0)))⟩
end Keys

theorem rest_le {α : Type} (p : PMF α) (E : α → Prop) {x : ℝ} (x0 : 0 ≤ x) (h : p.toOuterMeasure {a | ¬ E a} ≤ .ofReal x) :
    .ofReal (1 - x) ≤ p.toOuterMeasure {a | E a} := by
  rw [← mean_ind] at h ⊢
  exact AllLive.Proof.Tab.rest_le (mean_ind_add_not p E) x0 h

/-- **A stock key passes the key test with chance at least 0.6.** -/
theorem keysPass : .ofReal 0.6 ≤ Stock.key.toOuterMeasure {s | KeyTest s.1} :=
  (ENNReal.ofReal_le_ofReal (by norm_num)).trans (rest_le Stock.key (fun s => KeyTest s.1) (by norm_num) keyFails)

section Challenges
open AllLive.Proof.Rate
theorem admitted_iff (c : Chal) : Admitted c ↔ G c ≤ 1700 := by
  simp only [Admitted, sideSquares, G, lags, ← times_conj]; rfl
theorem refused : 606 ^ 2 * (#{c ∈ Sphere | ¬ Admitted c} : ℤ) ≤ S fun c => (G c - 1095) ^ 2 := by
  rw [card_filter]; push_cast; rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases h : Admitted c
  · rw [if_neg (not_not.2 h), mul_zero]; exact sq_nonneg _
  · rw [if_pos h]; rw [admitted_iff] at h; nlinarith
theorem count : 873 * (#Sphere : ℤ) ≤ 1000 * #{c ∈ Sphere | Admitted c} := by
  have e : S (fun c => (G c - 1095) ^ 2) = S (fun c => G c * G c) - 2190 * S G + #Sphere * 1095 ^ 2 := by
    rw [← S_mul, ← S_const, ← S_sub, ← S_add]; exact S_congr fun c _ => by ring
  have t : (#{c ∈ Sphere | Admitted c} : ℤ) + #{c ∈ Sphere | ¬ Admitted c} = #Sphere := by
    exact_mod_cast card_filter_add_card_filter_not (s := Sphere) Admitted
  have := refused; have := S_G_sq; have := S_G; have := S_D_sq; have := n2_eq; have := n3_eq; have := n4_eq
  have : (0 : ℤ) ≤ #Sphere := by positivity
  linarith
theorem ballShare (B : Finset Chal) (e : Sphere = B) (E : Chal → Prop) (h : ∀ c ∈ B, E c ↔ Admitted c) :
    0.873 * (#B : ℝ) ≤ #{c ∈ B | E c} := by
  subst e
  rw [filter_congr h]
  have : (873 : ℝ) * #Sphere ≤ 1000 * #{c ∈ Sphere | Admitted c} := by exact_mod_cast count
  linarith
end Challenges

open AllLive.Proof.Tab in
/-- **A uniform answer of the hash gives an admitted challenge with 49 nonzero coefficients with chance at least 0.87.** -/
theorem challengesPass : .ofReal 0.87 ≤ (unif Out).toOuterMeasure {o | sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o)} := by
  have a := (share _ Ball_nonempty (fun c => c ∈ Ball ∧ Admitted c) (ballShare _ AllLive.Proof.Rate.sphere_eq _
    fun c hc => and_iff_right hc)).trans
    (event_le_add_excess _ ballLaw _)
  have b := a.trans (add_le_add_right excess_ballLaw _)
  rw [← mean_ind, ballLaw, mean_map', half_pow, ← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by positivity)] at b
  rw [← mean_ind]
  refine (ENNReal.ofReal_le_ofReal ?_).trans b
  have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  norm_num at this ⊢; linarith

end MoulinCores.Witness
