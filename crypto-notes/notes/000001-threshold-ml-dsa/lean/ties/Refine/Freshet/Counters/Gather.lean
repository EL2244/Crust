import Refine.Freshet.Statement.Gather
/-! # Counters in decoding and in the search over rows

Euclid's algorithm gets one step per point, and trimming and the turns of the search get one step per party. Larger counts all
give the same result. -/
noncomputable section
namespace Refine.Freshet.Counters
open Common Classical Polynomial Refine.Freshet.Spec
open Refine.QuorumLock (turns trim least)

theorem euclid_reach (b : ℕ) : ∀ k k' (high low earlier factor : Fq[X]), low.natDegree ≤ k → low.natDegree ≤ k' →
    euclid b k high low earlier factor = euclid b k' high low earlier factor := by
  intro k
  induction k with
  | zero => intro k' high low earlier factor a _; cases k' <;> simp [euclid, show low.natDegree = 0 by omega]
  | succ k ih =>
    intro k' high low earlier factor a c
    cases k' with
    | zero => simp [euclid, show low.natDegree = 0 by omega]
    | succ k' =>
      simp only [euclid]
      split
      · have := natDegree_mod_lt high (q := low) (by omega)
        exact ih _ _ _ _ _ (by omega) (by omega)
      · rfl
/-- **Euclid's algorithm in the decoder** gives the same pair at each count of steps from the number of points on. -/
theorem euclid_same (x : List ℕ) (y : ℕ → Fq) (b : ℕ) (high : Fq[X]) (n : ℕ) (l : x.length ≤ n) :
    let low := Lagrange.interpolate (Finset.range x.length) (fun k => (x[k]! : Fq)) y
    euclid b x.length high low 0 1 = euclid b n high low 0 1 := by
  intro low
  have : low.natDegree ≤ x.length := by
    simp only [low, Lagrange.interpolate_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    unfold Lagrange.basis
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans ?_)
    · unfold Lagrange.basisDivisor
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
    · simpa using (Finset.card_erase_le (s := Finset.range x.length) (a := i)).trans (by simp)
  exact euclid_reach b _ _ _ _ _ _ this (by omega)

variable {n : ℕ} (rej : Fin n → Fin n → Prop) (T ρ : ℕ)
theorem least_holds {p : Fin n → Prop} {u} (h : least p = some u) : p u := by simpa using List.find?_some h
theorem card_trim : ∀ k (W : Finset (Fin n)), (trim rej T k W).card ≤ W.card
  | 0, _ => le_rfl
  | k + 1, W => by
    rw [trim]; split
    · rfl
    · exact (card_trim k _).trans Finset.card_erase_le
theorem trim_reach : ∀ k k' (W : Finset (Fin n)), W.card ≤ k → W.card ≤ k' → trim rej T k W = trim rej T k' W := by
  have none : ∀ k, trim rej T k ∅ = ∅ := fun k => Finset.card_eq_zero.1 (Nat.le_zero.1 (card_trim rej T k ∅))
  intro k
  induction k with
  | zero => intro k' W a _; obtain rfl : W = ∅ := by simpa using a
            rw [none, none]
  | succ k ih =>
    intro k' W a b
    cases k' with
    | zero => obtain rfl : W = ∅ := by simpa using b
              rw [none, none]
    | succ k' =>
      simp only [trim]; split
      · rfl
      · rename_i u e
        have := Finset.card_erase_lt_of_mem (least_holds e).2.1
        exact ih _ _ (by omega) (by omega)
theorem turns_reach : ∀ k k' (W : Finset (Fin n)), W.card ≤ k → W.card ≤ k' → turns rej T ρ k W = turns rej T ρ k' W := by
  have none : ∀ k, turns rej T ρ k ∅ = turns rej T ρ 0 ∅ := by
    rintro (_ | k)
    · rfl
    · simp only [turns]; split
      · rfl
      · rename_i u e; simpa using (least_holds e).2.1
  intro k
  induction k with
  | zero => intro k' W a _; obtain rfl : W = ∅ := by simpa using a
            exact (none _).symm
  | succ k ih =>
    intro k' W a b
    cases k' with
    | zero => obtain rfl : W = ∅ := by simpa using b
              exact none _
    | succ k' =>
      simp only [turns]; split
      · rfl
      · rename_i u e
        have := Finset.card_erase_lt_of_mem (least_holds e).2.1
        have := card_trim rej T n (W.erase u)
        rw [ih k' _ (by omega) (by omega)]
/-- **The search.** On each set of parties, trimming and the turns give the same at each count of steps from the number of parties on. -/
theorem search_same (W : Finset (Fin n)) (k : ℕ) (l : n ≤ k) : trim rej T n W = trim rej T k W ∧ turns rej T ρ n W = turns rej T ρ k W :=
  have : W.card ≤ n := by simpa using Finset.card_le_univ W
  ⟨trim_reach rej T _ _ _ this (by omega), turns_reach rej T ρ _ _ _ this (by omega)⟩
/-- **The plan** of a tally is the same with any larger counts for trimming and for the turns. -/
theorem plan_same [Lock] (O : Oracles) (s : Setting) (x : Tally) (k k' : ℕ) (l : s.n ≤ k) (l' : s.n ≤ k') :
    let R (i j : Fin s.n) := x.Refuses O (i + 1) (j + 1)
    x.plan O s = (turns R s.t (s.f / 2 + 1) k (trim R s.t k' (Finset.univ.filter fun i => x.Has (i + 1)))).map fun J =>
      s.parties.filter fun i => ∃ j ∈ J, j.val + 1 = i := by
  intro R
  rw [← (search_same R s.t 0 _ k' l').1, ← (search_same R s.t _ _ k l).2]; rfl
end Refine.Freshet.Counters
