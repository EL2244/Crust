import Nunatak.Band.Proof.SignerCoord
/-! # How many values of a coefficient put it in the band

Given everything else, the arc of a coefficient starts at that coefficient plus a fixed value, so each count below is a count
of the start of an arc over the q values of [0, q). An arc of ψ is outside the window for at most 527,553 starts, an arc of
ψ' is outside its window or may take a hint and need not for at most 530,881 starts, and a fine cell crosses the end of
the window for at most 63 values. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Common
open scoped BigOperators

/-- A count of the values of the field whose shift by c lands in a set of numbers is at most that set's size. -/
theorem card_shift_le (c : Fq) (P : Fq → Prop) [DecidablePred P] (S : Finset ℕ) (h : ∀ y, P y → (y + c).val ∈ S) :
    #(univ.filter P) ≤ #S := by
  refine card_le_card_of_injOn (fun y => (y + c).val) (fun y hy => h y (mem_filter.1 hy).2) ?_
  intro y₁ _ y₂ _ e
  exact add_right_cancel (ZMod.val_injective q e)

/-- The arc of a shifted base starts at the value of one shift. -/
theorem arc_shift (y c : Fq) (cA cB : ℤ × ℤ) :
    arc (y + c) cA cB = ((((y + (c + cA.1 + cB.1)).val : ℕ) : ℤ),
      (((y + (c + cA.1 + cB.1)).val : ℕ) : ℤ) + (cA.2 + cB.2) - 2) := by
  have e : y + c + (cA.1 : Fq) + (cB.1 : Fq) = y + (c + cA.1 + cB.1) := by ring
  simp only [arc, e]
  exact Prod.ext rfl (by ring)

theorem arithZ (u L : ℤ) (hL : L ≤ 2 ^ 19) (h : ¬ (1632 ≤ u ∧ u + L - 2 < (q : ℤ) - 1632)) :
    u < 1632 ∨ 7854499 ≤ u := by
  simp only [q] at h; omega

/-- **An arc of ψ is outside its window for at most 527,553 starts.** -/
theorem countZ (c : Fq) (cA cB : ℤ × ℤ) (hA : cA.2 ≤ 2 ^ 18) (hB : cB.2 ≤ 2 ^ 18) (P : Fq → Prop)
    [DecidablePred P] (hP : ∀ y, P y → ¬ InsideZ (arc (y + c) cA cB)) : #(univ.filter P) ≤ 527553 := by
  refine (card_shift_le (c + cA.1 + cB.1) P (range 1632 ∪ Ico 7854499 q) fun y hy' => ?_).trans ?_
  · have hy := hP y hy'
    rw [arc_shift] at hy
    unfold InsideZ at hy
    have hq := ZMod.val_lt (y + (c + (cA.1 : Fq) + (cB.1 : Fq)))
    rcases arithZ _ (cA.2 + cB.2) (by omega) hy with h1 | h1
    · exact mem_union_left _ (mem_range.2 (by omega))
    · exact mem_union_right _ (mem_Ico.2 ⟨by omega, hq⟩)
  · refine (card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]
    norm_num [q]

/-- The lower end of the one interval of starts at which an inside arc of ψ' may take a hint and need not: at the top of
the range that takes no hint if the product with the key's low part is not negative, and at its bottom if it is. -/
def hintLo (p : Shared) (k : Fin (6 * 256)) (L : ℤ) : ℤ :=
  if 0 ≤ p.delta k then 16 * (261889 - p.delta k) - L + 2 - ((p.w1 k).val : ℤ) + 8 * G + p.uC k
  else 16 * (bottom p k + 1 - p.delta k) - L + 2 - ((p.w1 k).val : ℤ) + 8 * G + p.uC k

theorem arithR (p : Shared) (k : Fin (6 * 256)) (u L : ℤ) (hL : L ≤ 2 ^ 18) (hu : 0 ≤ u)
    (hU : 0 ≤ p.uC k ∧ p.uC k ≤ 15)
    (h : ¬ InsideR (u, u + L - 2) ∨ (MayHint p k (u, u + L - 2) ∧ ¬ MustHint p k (u, u + L - 2))) :
    u < 3264 ∨ 8115011 ≤ u ∨ (hintLo p k L ≤ u ∧ u ≤ hintLo p k L + 262156) := by
  have hw := (p.w1 k).val_lt
  have hw' : ((p.w1 k).val : ℤ) < 16 := by exact_mod_cast hw
  unfold hintLo InsideR MayHint MustHint rHigh rLow bottom at *
  simp only [G, q] at *
  split_ifs at * <;> omega

/-- **An arc of ψ' is outside its window, or may take a hint and need not, for at most 530,881 starts.** -/
theorem countR (p : Shared) (k : Fin (6 * 256)) (hU : 0 ≤ p.uC k ∧ p.uC k ≤ 15) (c : Fq) (cA cB : ℤ × ℤ)
    (hA : cA.2 ≤ 2 ^ 17) (hB : cB.2 ≤ 2 ^ 17) (P : Fq → Prop) [DecidablePred P]
    (hP : ∀ y, P y → ¬ InsideR (arc (y + c) cA cB) ∨
      (MayHint p k (arc (y + c) cA cB) ∧ ¬ MustHint p k (arc (y + c) cA cB))) : #(univ.filter P) ≤ 530881 := by
  set a := (hintLo p k (cA.2 + cB.2)).toNat with ha
  refine (card_shift_le (c + cA.1 + cB.1) P (range 3264 ∪ Ico 8115011 q ∪ Icc a (a + 262156)) fun y hy' => ?_).trans ?_
  · have hy := hP y hy'
    rw [arc_shift] at hy
    have hq := ZMod.val_lt (y + (c + (cA.1 : Fq) + (cB.1 : Fq)))
    rcases arithR p k _ (cA.2 + cB.2) (by omega) (Int.natCast_nonneg _) hU hy with h1 | h1 | ⟨h1, h2⟩
    · exact mem_union_left _ (mem_union_left _ (mem_range.2 (by omega)))
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.2 ⟨by omega, hq⟩))
    · exact mem_union_right _ (mem_Icc.2 ⟨by omega, by omega⟩)
  · refine (card_union_le _ _).trans ?_
    refine (add_le_add (card_union_le _ _) le_rfl).trans ?_
    rw [card_range, Nat.card_Ico, Nat.card_Icc]
    norm_num [q]
    omega

/-- **A fine cell crosses the end of the window for at most 63 values.** -/
theorem countFine (a : ℤ) (c : Fq) (m : ℤ) (hm : m ≤ 63) (P : Fq → Prop) [DecidablePred P]
    (hP : ∀ y, P y → ¬ (liftW a (y + c) + m < a + q)) : #(univ.filter P) ≤ 63 := by
  refine (card_shift_le (c - (a : Fq)) P (Ico (q - 63) q) fun y hy' => ?_).trans ?_
  · have hy := hP y hy'
    have e : y + c - (a : Fq) = y + (c - (a : Fq)) := by ring
    have hq := ZMod.val_lt (y + (c - (a : Fq)))
    simp only [liftW, e] at hy
    exact mem_Ico.2 ⟨by simp only [q] at hq hy ⊢; omega, hq⟩
  · rw [Nat.card_Ico]; norm_num [q]

end Nunatak.Band
