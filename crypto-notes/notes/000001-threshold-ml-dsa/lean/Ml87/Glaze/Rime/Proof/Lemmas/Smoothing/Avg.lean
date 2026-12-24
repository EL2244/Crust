import Ml87.Glaze.Common.Smoothing.Proof.Average
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Ring
-- A copy of `Rime.Proof.Lemmas.Smoothing.Avg`, cut to what is used here, with no constant changed.
open Common Common.Smoothing

namespace Rime.Lemmas.Smoothing
open Real Finset Matrix
open Common (Fq)
open Common.Smoothing (Rq Mat nega rmul toPoly)
open Common.Smoothing (theta eps)

theorem cj_add (a b : Rq) : cj (a + b) = cj a + cj b := by
  funext i
  by_cases h : i = 0
  · simp [cj, h]
  · simp only [cj, if_neg h, Pi.add_apply]; ring

theorem cj_zero : cj 0 = 0 := by funext i; simp [cj]

open Classical in
noncomputable def WJ (J : Finset (Fin 256)) : Finset Rq := univ.filter (fun x : Rq => x ∈ IJ J)

open Classical in
theorem mem_WJ (J : Finset (Fin 256)) (x : Rq) : x ∈ WJ J ↔ x ∈ IJ J :=
  mem_filter_univ' (fun x : Rq => x ∈ IJ J) x

theorem card_WJ (J : Finset (Fin 256)) : #(WJ J) = q ^ (256 - #J) := card_IJ J

theorem SJ_eq_avg (f : Fq → ℝ) (J : Finset (Fin 256)) :
    SJ f J = ∑ x ∈ WJ J, ∏ i, f (x i) := by
  unfold SJ subSum WJ
  simp only [Pi.zero_apply, add_zero]

attribute [irreducible] WJ

theorem zero_mem_WJ (J : Finset (Fin 256)) : (0 : Rq) ∈ WJ J := (mem_WJ J 0).2 (IJ J).zero_mem

theorem prod_zero_eq (f : Fq → ℝ) : ∏ i, f ((0 : Rq) i) = f 0 ^ 256 := by
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Rime.Lemmas.Smoothing
