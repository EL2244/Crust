import Aggregate.Outer.Proof.ClaimFold.Tree

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical ENNReal

namespace Aggregate.Iop.ClaimFold

section Bits

variable {E : Type} [Field E]

lemma one_add_bit_add_bit [CharP E 2] (a b : Bool) :
    (1 : E) + bit a + bit b = if a = b then 1 else 0 := by
  have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  cases a <;> cases b <;> simp [bit, h2]

lemma eqOn_bits [CharP E 2] {ι : Type} [Fintype ι] (y z : ι → Bool) :
    eqOn univ (fun k => bit (y k) : ι → E) (fun k => bit (z k)) = if y = z then 1 else 0 := by
  unfold eqOn
  simp only [one_add_bit_add_bit]
  rw [Finset.prod_boole]
  congr 1
  simp [funext_iff]

lemma extension_add {ι : Type} [Fintype ι] (f₁ f₂ : (ι → Bool) → E) (x : ι → E) :
    extension (fun y => f₁ y + f₂ y) x = extension f₁ x + extension f₂ x := by
  simp [extension, add_mul, Finset.sum_add_distrib]

lemma extension_single [CharP E 2] {ι : Type} [Fintype ι] (p : ι → Bool) (e : E)
    (x : ι → E) :
    extension (fun y => eqOn univ (fun k => bit (y k) : ι → E) (fun k => bit (p k)) * e) x =
      eqOn univ x (fun k => bit (p k)) * e := by
  unfold extension
  simp only [eqOn_bits, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' univ p]
  simp [mul_comm]

lemma entrySum_eq_extension [CharP E 2] (MU M : ℕ) (es : List (Entry E))
    (x : Fin (MU + M + 6) → E) :
    entrySum MU M es x = extension (fun y => entrySum MU M es fun k => bit (y k)) x := by
  induction es with
  | nil => simp [entrySum, extension]
  | cons a es ih =>
    have h : (fun y : Fin (MU + M + 6) → Bool => entrySum MU M (a :: es) fun k => bit (y k)) =
        fun y => eqOn univ (fun k => bit (y k) : Fin (MU + M + 6) → E)
          (fun k => bit (place MU M a k)) * a.e + entrySum MU M es fun k => bit (y k) := by
      funext y; simp [entrySum]
    rw [h, extension_add, extension_single, ← ih]
    simp [entrySum]

end Bits

section Shape

variable {MU M Cz : ℕ}

lemma zOf_eq_none (k : Fin (MU + M + 6)) :
    zOf MU M Cz k = none ↔
      ¬ ((Cz ≤ k.val ∧ k.val < MU) ∨ (MU + 18 ≤ k.val ∧ k.val < MU + M)) ∧
        k.val ≠ MU + M + 5 := by
  unfold zOf
  split_ifs with h1 h2 <;> simp_all

lemma mem_order (k : Fin (MU + M + 6)) : k ∈ order MU M Cz ↔ zOf MU M Cz k = none := by
  unfold order
  simp only [List.mem_filter, List.mem_append, List.mem_reverse, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; refine ⟨?_, h⟩; have := k.isLt; omega

lemma order_nodup : (order MU M Cz).Nodup := by
  unfold order
  apply List.Nodup.filter
  have hr : ((List.finRange (MU + M + 6)).reverse).Nodup :=
    List.nodup_reverse.mpr (List.nodup_finRange _)
  refine List.Nodup.append (List.Nodup.append (hr.filter _) (hr.filter _) ?_) (hr.filter _) ?_
  · intro a ha hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    omega
  · intro a ha hb
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at ha hb
    omega

lemma free_map (hC : Cz ≤ MU) (hM : 18 ≤ M) :
    (univ.filter fun k : Fin (MU + M + 6) => zOf MU M Cz k = none).map Fin.valEmbedding =
      Finset.Ico 0 Cz ∪ Finset.Ico MU (MU + 18) ∪ Finset.Ico (MU + M) (MU + M + 5) := by
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, zOf_eq_none,
    Fin.valEmbedding_apply, Finset.mem_union, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩; have := k.isLt; omega
  · intro h
    exact ⟨⟨i, by omega⟩, by simp only; omega, rfl⟩

lemma order_length (hC : Cz ≤ MU) (hM : 18 ≤ M) : (order MU M Cz).length = Cz + 23 := by
  have h1 : (order MU M Cz).toFinset =
      univ.filter fun k : Fin (MU + M + 6) => zOf MU M Cz k = none := by
    ext k; simp [mem_order]
  rw [← List.toFinset_card_of_nodup order_nodup, h1, ← Finset.card_map Fin.valEmbedding,
    free_map hC hM]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Nat.card_Ico]; omega
  · rw [Finset.disjoint_left]; intro a ha hb; simp only [Finset.mem_Ico] at ha hb; omega
  · rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_union, Finset.mem_Ico] at ha hb; omega

lemma shape_order (S : Finset (Fin (MU + M + 6)))
    (hS : ∀ k, zOf MU M Cz k = none → k ∈ S) : Shape S (zOf MU M Cz) (order MU M Cz) :=
  ⟨order_nodup, mem_order, hS⟩

end Shape

section Lines

lemma line_le_of_card {E : Type} [Fintype E] (hE : Fintype.card E = 2 ^ 256) (n : ℕ)
    (hn : n ≤ 2 ^ 38) : line E n ≤ (1 : ℝ≥0∞) / 2 ^ 218 := by
  unfold line
  rw [hE]
  apply ENNReal.div_le_of_le_mul
  have h1 : ((1 : ℝ≥0∞) / 2 ^ 218) * ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 38 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ≥0∞) ^ 256 = 2 ^ 218 * 2 ^ 38 by
      rw [← pow_add], one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [h1]
  exact_mod_cast hn

end Lines

theorem many_many_of_fold (hF : FoldStmt) : ManyStmt := by
  intro E _ _ _ MU M Cz J key mt S P v hC hM hS hZ g
  have hg : extension (fun y => g fun k => bit (y k)) = g := by
    funext x
    simp only [g]
    rw [extension_add, ← entrySum_eq_extension, ← entrySum_eq_extension]
  refine ⟨order_length hC hM, fun hbad => ?_⟩
  have hL : Lines J g (afterGamma S (zOf MU M Cz) (order MU M Cz) P v) := by
    have := hF E (Fin (MU + M + 6)) J (fun y => g fun k => bit (y k)) S (zOf MU M Cz)
      (order MU M Cz) P v (shape_order S hS) hZ (by rw [hg]; exact hbad)
    rwa [hg] at this
  refine ⟨hL, fun hE hJ => ?_⟩
  have hJ' : J - 1 ≤ 2 ^ 38 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl | rfl | rfl <;> norm_num
  exact hL.2.mono (max_le (line_le_of_card hE _ hJ') (line_le_of_card hE 2 (by norm_num)))
    fun _ h => h

theorem many_many : ManyStmt := many_many_of_fold many_fold

lemma hundredths_eq {n m : ℕ} (h₁ : 2 ^ m ≤ 2 ^ 25600 / n ^ 100)
    (h₂ : 2 ^ 25600 / n ^ 100 < 2 ^ (m + 1)) : hundredths n = m :=
  Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂

theorem many_figure : FigureStmt := by
  refine ⟨?_, by norm_num, ?_, by norm_num, by norm_num⟩
  · intro J hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl | rfl | rfl <;> norm_num
  · simp only [List.map_cons, List.map_nil]
    rw [hundredths_eq (n := 5 * 1 - 1) (m := 25400) (by decide +kernel) (by decide +kernel),
      hundredths_eq (n := 5 * 4 - 1) (m := 25175) (by decide +kernel) (by decide +kernel),
      hundredths_eq (n := 5 * 16 - 1) (m := 24969) (by decide +kernel) (by decide +kernel),
      hundredths_eq (n := 6 * 1 - 1) (m := 25367) (by decide +kernel) (by decide +kernel),
      hundredths_eq (n := 6 * 4 - 1) (m := 25147) (by decide +kernel) (by decide +kernel),
      hundredths_eq (n := 2) (m := 25500) (by decide +kernel) (by decide +kernel)]

end Aggregate.Iop.ClaimFold
