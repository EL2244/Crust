import Graupel.Proof.Rejection.AdDefs
import Graupel.Proof.Rejection.Chaos
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.XiP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}

lemma nn_neg (r : MP ι) : nn (-r) = nn r := by
  rw [show -r = (-1 : ℝ) • r by simp, nn_smul alg]; simp

lemma fis_C_one : fis (C 1 : MP ι) (C 1) = 1 := by
  have h : ∀ x, wick (C 1 : MP ι) x * wick (C 1) x = 1 := fun x => by rw [Wick.wick_C, mul_one]
  rw [← (wickS0 ι).inner]; simp only [h]; simp

lemma sq_int_wick_le (r : MP ι) : (∫ z, wick r z ∂(gaussian ι)) ^ 2 ≤ fis r r := by
  have e : ∫ z, wick r z ∂(gaussian ι) = fis r (C 1) := by
    rw [← (wickS0 ι).inner]; congr 1; funext z; rw [Wick.wick_C, mul_one]
  rw [e]
  have := alg.cs r (C 1)
  rwa [fis_C_one, mul_one] at this

def frees (d : Dst J V) : Finset J := univ.filter fun j' => (d j').isNone

lemma frees_upd (d : Dst J V) (j : J) (x : V × Bool) :
    frees (Function.update d j (some x)) = (frees d).erase j := by
  ext j'
  by_cases h : j' = j
  · subst h; simp [frees]
  · simp [frees, h, Function.update_of_ne h]

lemma mem_frees {d : Dst J V} {j : J} : j ∈ frees d ↔ d j = none := by
  simp [frees, Option.isNone_iff_eq_none]

lemma scal_step {e A B n g gm la ψ : ℝ} (he : 0 ≤ e) (hA : 0 ≤ A) (hn : 0 ≤ n) (hg0 : 0 ≤ g)
    (hg1 : g < 1) (hgm : gm = g / (1 - g)) (hla : 0 < la) (hψ : 0 ≤ ψ) :
    g * ((e + A) ^ 2 + B ^ 2) + (1 - g) * (e + gm * A + ψ * n) ^ 2 ≤
      (1 + la) * e ^ 2 + g * B ^ 2 + (1 + 1 / la) * (17 / 16) * gm * A ^ 2 +
        (1 + 1 / la) * 17 * ψ ^ 2 * n ^ 2 := by
  have h1g : 0 < 1 - g := by linarith
  have hgm0 : 0 ≤ gm := by rw [hgm]; positivity
  have amgm : ∀ u w : ℝ, (u + w) ^ 2 ≤ (1 + la) * u ^ 2 + (1 + 1 / la) * w ^ 2 := by
    intro u w
    have := sq_nonneg (la * u - w)
    have e1 : (1 + la) * u ^ 2 + (1 + 1 / la) * w ^ 2 - (u + w) ^ 2 = (la * u - w) ^ 2 / la := by
      field_simp; ring
    have : 0 ≤ (la * u - w) ^ 2 / la := by positivity
    linarith
  have amgm2 : ∀ u w : ℝ, (u + w) ^ 2 ≤ (17 / 16) * u ^ 2 + 17 * w ^ 2 := by
    intro u w; nlinarith [sq_nonneg (u - 16 * w)]
  have a1 := amgm e A
  have a2 := amgm e (gm * A + ψ * n)
  have a3 := amgm2 (gm * A) (ψ * n)
  have hg_gm : (1 - g) * gm ^ 2 = g * gm := by rw [hgm]; field_simp
  have hg_gm2 : g + g * gm = gm := by rw [hgm]; field_simp; ring
  have hinv : 0 ≤ 1 + 1 / la := by positivity
  calc g * ((e + A) ^ 2 + B ^ 2) + (1 - g) * (e + gm * A + ψ * n) ^ 2
      ≤ g * ((1 + la) * e ^ 2 + (1 + 1 / la) * A ^ 2 + B ^ 2) +
        (1 - g) * ((1 + la) * e ^ 2 + (1 + 1 / la) * ((17 / 16) * (gm * A) ^ 2 + 17 * (ψ * n) ^ 2)) := by
        have b1 : (e + (gm * A + ψ * n)) ^ 2 ≤
            (1 + la) * e ^ 2 + (1 + 1 / la) * ((17 / 16) * (gm * A) ^ 2 + 17 * (ψ * n) ^ 2) :=
          a2.trans (by gcongr)
        rw [← add_assoc] at b1
        gcongr
    _ = (1 + la) * e ^ 2 + g * B ^ 2 + (1 + 1 / la) * (17 / 16) * A ^ 2 * (g * (16 / 17) + (1 - g) * gm ^ 2)
          + (1 - g) * ((1 + 1 / la) * 17 * ψ ^ 2 * n ^ 2) := by ring
    _ ≤ (1 + la) * e ^ 2 + g * B ^ 2 + (1 + 1 / la) * (17 / 16) * A ^ 2 * gm
          + 1 * ((1 + 1 / la) * 17 * ψ ^ 2 * n ^ 2) := by
        have c1 : g * (16 / 17) + (1 - g) * gm ^ 2 ≤ gm := by rw [hg_gm]; nlinarith
        have c2 : 0 ≤ (1 + 1 / la) * 17 * ψ ^ 2 * n ^ 2 := by positivity
        have c3 : 0 ≤ (1 + 1 / la) * (17 / 16) * A ^ 2 := by positivity
        gcongr
        linarith
    _ = _ := by ring

end Mldsa.LawG.Ad.XiP
