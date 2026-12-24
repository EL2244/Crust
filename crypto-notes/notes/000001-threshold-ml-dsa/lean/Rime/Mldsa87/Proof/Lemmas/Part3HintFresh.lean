import Rime.Mldsa87.Proof.Lemmas.Part3HintFreshPair
open Common Rime.Lemmas.GadgetBinding

open scoped ENNReal BigOperators Matrix
open Finset

namespace Rime.Lemmas.GaussianHints
open Common (Fq)
open Common.Smoothing (Rq)
open Rime.Lemmas.GadgetBinding.Fresh (nq)
open Rime.Lemmas.Ring

namespace FreshP

attribute [local irreducible] Fresh.ternary

theorem card_Y80 : #Y80 = (1792 : ℕ).choose 80 * 2 ^ 80 := by
  rw [Y80, Fresh.card_ternary]
  simp

theorem sum_sq_Y80 {y : Fin 7 × Fin 256 → ℤ} (h : y ∈ Y80) : ∑ p, y p ^ 2 = (80 : ℕ) := by
  unfold Y80 at h
  obtain ⟨h1, h2⟩ :=
    Fresh.mem_ternary.mp h
  exact Fresh.sum_sq_ternary h1 h2

attribute [local irreducible] Y80

theorem sum_sq_sub {y y' : Fin 7 × Fin 256 → ℤ} (h : y ∈ Y80) (h' : y' ∈ Y80) :
    ∑ p, (y - y') p ^ 2 ≤ ((320 : ℕ) : ℤ) := by
  have h1 := sum_sq_Y80 h
  have h2 := sum_sq_Y80 h'
  have : ∑ p, (y - y') p ^ 2 ≤ ∑ p, (2 * y p ^ 2 + 2 * y' p ^ 2) :=
    Finset.sum_le_sum fun p _ => by
      simp only [Pi.sub_apply]; nlinarith [sq_nonneg (y p + y' p)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at this
  exact this.trans (by norm_num)

theorem roots_46 : 320 ^ 256 < q ^ (2 * (46 + 1)) := by decide +kernel

theorem num_fresh : #Y80 ^ 2 * ((1680 : ℕ).choose 8 * (q ^ 8 * (2 * 524288 + 1) ^ (1680 - 8))) * 2 ^ 3800
    ≤ q ^ 1680 := by
  rw [card_Y80]
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem notFresh_count : {A : Ring.Mat 8 7 | ¬ FreshA A}.ncard * 2 ^ 3800 ≤ Nat.card (Ring.Mat 8 7) := by
  have hsub : {A : Ring.Mat 8 7 | ¬ FreshA A} ⊆
      {A | ∃ y ∈ Y80, ∃ y' ∈ Y80, y ≠ y' ∧ Close ((524288 : ℕ) : ℤ) 8 (actA A (y - y'))} := by
    intro A hA
    simp only [FreshA, not_forall, Set.mem_ofPred_eq] at hA
    obtain ⟨y, hy, y', hy', hc, hne⟩ := hA
    exact ⟨y, hy, y', hy', hne, by simpa using hc⟩
  exact le_trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard hsub (Set.toFinite _)))
    (card_bad_le Y80 524288 8 320 46 1680 _ roots_46 (by norm_num) (by norm_num)
      (fun y hy y' hy' => sum_sq_sub hy hy') num_fresh)

theorem card_Y80_gt : 2 ^ 546 < #Y80 := by
  rw [card_Y80, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

open scoped Classical in
theorem count_le {A : Ring.Mat 8 7} (hA : FreshA A) {κ : Type} (Sh : Finset κ) (x : κ → Vq 8) :
    (Y80.filter fun y => ∃ s ∈ Sh, Close (261888 + 256) 4 (x s + actA A y)).card ≤ Sh.card := by
  have hsub : (Y80.filter fun y => ∃ s ∈ Sh, Close (261888 + 256) 4 (x s + actA A y)) ⊆
      Sh.biUnion fun s => Y80.filter fun y => Close (261888 + 256) 4 (x s + actA A y) := by
    intro y hy
    simp only [mem_filter, mem_biUnion] at hy ⊢
    obtain ⟨hy, s, hs, hc⟩ := hy
    exact ⟨s, hs, hy, hc⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [card_eq_sum_ones]
  refine sum_le_sum fun s _ => card_le_one.mpr fun y hy y' hy' => ?_
  rw [mem_filter] at hy hy'
  refine hA y hy.1 y' hy'.1 ?_
  have hs : {p | ¬ nq (actA A (y - y') p) ≤ 2 * 261888 + 512} ⊆
      {p | ¬ nq ((x s + actA A y) p) ≤ 261888 + 256} ∪ {p | ¬ nq ((x s + actA A y') p) ≤ 261888 + 256} := by
    intro p hp
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    apply hp
    have h3 : actA A (y - y') p = (x s + actA A y) p - (x s + actA A y') p := by
      rw [actA_sub]; simp
    rw [h3]
    have := Fresh.nq_sub_le ((x s + actA A y) p) ((x s + actA A y') p)
    omega
  have h1 : {p | ¬ nq ((x s + actA A y) p) ≤ 261888 + 256}.ncard ≤ 4 := hy.2
  have h2 : {p | ¬ nq ((x s + actA A y') p) ≤ 261888 + 256}.ncard ≤ 4 := hy'.2
  have := (Set.ncard_le_ncard hs (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  show {p | ¬ nq (actA A (y - y') p) ≤ 2 * 261888 + 512}.ncard ≤ 8
  omega

end FreshP

attribute [local irreducible] Y80

open scoped Classical in
open Rime.Lemmas.GaussianHints.FreshP in
theorem fresh_holds : Fresh :=
  ⟨prA_le _ 3800 notFresh_count, card_Y80_gt, fun _ _ Sh x hA => count_le hA Sh x⟩

end Rime.Lemmas.GaussianHints
