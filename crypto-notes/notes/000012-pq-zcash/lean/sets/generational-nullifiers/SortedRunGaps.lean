import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
/-! Sorted tables: gaps (Lemma 2), and the order and product checks that a validator of the ladder
applies to a table streamed in chunks (Lemma 6). -/
namespace Runs
open Polynomial

/-- A strict gap between adjacent entries of a non-strictly sorted list excludes membership. -/
theorem gap_sound {α : Type} [LinearOrder α] (l : List α) (hs : l.Pairwise (· ≤ ·))
    (i : ℕ) (hi : i + 1 < l.length) (u : α) (h1 : l[i] < u) (h2 : u < l[i+1]) : u ∉ l := by
  intro hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  rw [List.pairwise_iff_getElem] at hs
  rcases Nat.lt_trichotomy j i with h | h | h
  · exact absurd (hs j i hj (by omega) h) (not_le.mpr h1)
  · subst h; exact lt_irrefl _ h1
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with h' | h'
    · exact absurd (hs (i+1) j hi hj h') (not_le.mpr h2)
    · subst h'; exact lt_irrefl _ h2

/-- Completeness: a non-member strictly between first and last entry has a gap. -/
theorem gap_complete {α : Type} [LinearOrder α] (u : α) : ∀ (l : List α) (f : α),
    f < u → u ∉ l → (∃ x ∈ l, u < x) →
    ∃ i, ∃ hi : i + 1 < (f :: l).length, (f :: l)[i] < u ∧ u < (f :: l)[i+1]
  | [], _, _, _, h => by simp at h
  | a :: l, f, hf, hn, ⟨x, hx, hux⟩ => by
    by_cases c : u < a
    · exact ⟨0, by simp, by simpa using hf, by simpa using c⟩
    · have hne : u ≠ a := fun e => hn (by simp [e])
      have ha : a < u := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hne)
      have hx' : x ∈ l := by
        rcases List.mem_cons.mp hx with e | e
        · subst e; exact absurd hux c
        · exact e
      obtain ⟨i, hi, h1, h2⟩ := gap_complete u l a ha (fun e => hn (by simp [e])) ⟨x, hx', hux⟩
      exact ⟨i+1, by simpa using hi, by simpa using h1, by simpa using h2⟩

/-- Chunks are (first entry, remaining entries). Stitched f cs: the first chunk starts at f,
each chunk is sorted, each next chunk starts at the last entry of the previous one. The same
notion covers the overlapping 4-entry leaves. -/
def Stitched {α : Type} [LE α] : α → List (α × List α) → Prop
  | _, [] => True
  | f, c :: cs => c.1 = f ∧ (c.1 :: c.2).Pairwise (· ≤ ·) ∧ Stitched ((c.1 :: c.2).getLast (by simp)) cs

theorem le_getLast {α : Type} [PartialOrder α] (l : List α) (hne : l ≠ []) (hs : l.Pairwise (· ≤ ·)) :
    ∀ x ∈ l, x ≤ l.getLast hne := by
  intro x hx
  have e := List.dropLast_append_getLast hne
  rw [← e] at hs hx
  rcases List.mem_append.mp hx with h | h
  · exact (List.pairwise_append.mp hs).2.2 x h _ (by simp)
  · exact le_of_eq (by simpa using h)

theorem stitch_sorted {α : Type} [PartialOrder α] : ∀ (cs : List (α × List α)) (f : α),
    Stitched f cs → (f :: (cs.map Prod.snd).flatten).Pairwise (· ≤ ·)
  | [], f, _ => by simp
  | c :: cs, f, ⟨h1, h2, h3⟩ => by
    have ih := stitch_sorted cs _ h3
    have : f :: ((c :: cs).map Prod.snd).flatten = (c.1 :: c.2) ++ (cs.map Prod.snd).flatten := by
      simp [h1]
    rw [this, List.pairwise_append]
    rw [List.pairwise_cons] at ih
    exact ⟨h2, ih.2, fun a ha b hb => le_trans (le_getLast _ _ h2 a ha) (ih.1 b hb)⟩

/-- Grand product: distinct multisets of size at most N agree on at most N challenge points. -/
theorem grand_product {F : Type} [Field F] [DecidableEq F] (s t : Multiset F) (N : ℕ)
    (hs : s.card ≤ N) (ht : t.card ≤ N) (hne : s ≠ t) (R : Finset F)
    (hR : ∀ r ∈ R, (s.map (fun u => r - u)).prod = (t.map (fun u => r - u)).prod) :
    R.card ≤ N := by
  set p : F[X] := (s.map (fun a => X - C a)).prod
  set q : F[X] := (t.map (fun a => X - C a)).prod
  have hpq : p - q ≠ 0 := by
    intro h
    apply hne
    have : p = q := sub_eq_zero.mp h
    rw [← roots_multiset_prod_X_sub_C s, ← roots_multiset_prod_X_sub_C t]
    exact congrArg roots this
  have hd : (p - q).natDegree ≤ N := by
    refine le_trans (natDegree_sub_le p q) (max_le ?_ ?_)
    · rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hs
    · rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact ht
  have hsub : R.val ⊆ (p - q).roots := by
    intro r hr
    rw [mem_roots hpq, IsRoot.def, eval_sub, sub_eq_zero]
    simp only [p, q, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    exact hR r hr
  exact le_trans (card_le_degree_of_subset_roots hsub) hd

/-- Chunked products multiply to the product over the concatenation. -/
theorem chunk_prod {F : Type} [Field F] (r : F) (cs : List (Multiset F)) :
    (cs.map (fun c => (c.map (fun u => r - u)).prod)).prod = (cs.sum.map (fun u => r - u)).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- Table check, combinatorial core: a stitched key list whose entries other than hi equal the true
multiset M admits no gap witness for any member of M. -/
theorem run_table_sound {α : Type} [LinearOrder α] (lo hi : α) (cs : List (α × List α)) (M : Multiset α)
    (hst : Stitched lo cs)
    (hM : (((cs.map Prod.snd).flatten.filter (· ≠ hi) : List α) : Multiset α) = M)
    (u : α) (hu : u ∈ M) (i : ℕ) (hi' : i + 1 < (lo :: (cs.map Prod.snd).flatten).length) :
    ¬ ((lo :: (cs.map Prod.snd).flatten)[i] < u ∧ u < (lo :: (cs.map Prod.snd).flatten)[i+1]) := by
  rintro ⟨h1, h2⟩
  apply gap_sound _ (stitch_sorted cs lo hst) i hi' u h1 h2
  rw [← hM] at hu
  exact List.mem_cons_of_mem _ (List.mem_filter.mp (Multiset.mem_coe.mp hu)).1

#print axioms gap_sound
#print axioms gap_complete
#print axioms stitch_sorted
#print axioms grand_product
#print axioms chunk_prod
#print axioms run_table_sound
end Runs
