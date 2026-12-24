import Refine.QuorumLock.Proof.Choice
/-! # The search ends by itself

Since each step of trimming and each turn of the loop removes a party, a count of steps from the size of the set on is never spent. -/
namespace Refine.QuorumLock.Counters
open Finset
variable {n : ℕ} (R : Fin n → Fin n → Prop) (T ρ : ℕ)

theorem trim_room : ∀ (k m : ℕ) (W : Finset (Fin n)), W.card ≤ k → W.card ≤ m → trim R T k W = trim R T m W
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, W, h, _ | _ + 1, 0, W, _, h => by
    obtain rfl : W = ∅ := card_eq_zero.1 (by omega)
    simp only [trim]; rw [least_none.2 (by simp)]
  | k + 1, m + 1, W, h, h' => by
    simp only [trim]
    split
    · rfl
    · rename_i u e
      have := card_erase_of_mem (least_holds e).2.1
      have := card_pos.2 ⟨u, (least_holds e).2.1⟩
      exact trim_room k m _ (by omega) (by omega)

theorem turns_room : ∀ (k m : ℕ) (W : Finset (Fin n)), W.card ≤ k → W.card ≤ m → turns R T ρ k W = turns R T ρ m W
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, W, h, _ | _ + 1, 0, W, _, h => by
    obtain rfl : W = ∅ := card_eq_zero.1 (by omega)
    simp only [turns]; rw [least_none.2 (by simp)]
  | k + 1, m + 1, W, h, h' => by
    simp only [turns]
    split
    · rfl
    · rename_i u e
      have := card_erase_of_mem (least_holds e).2.1
      have := card_pos.2 ⟨u, (least_holds e).2.1⟩
      have := card_le_card (trim_subset (R := R) (T := T) n (W.erase u))
      rw [turns_room k m _ (by omega) (by omega)]

/-- Each count of steps from the number of parties on trims a set to the same set. -/
theorem trim_same (k : ℕ) (W : Finset (Fin n)) : trim R T (n + k) W = trim R T n W :=
  have := card_le W
  trim_room R T _ _ W (by omega) this
/-- Each count of turns from the number of parties on tests the same sets. -/
theorem turns_same (k : ℕ) (W : Finset (Fin n)) : turns R T ρ (n + k) W = turns R T ρ n W :=
  have := card_le W
  turns_room R T ρ _ _ W (by omega) this
end Refine.QuorumLock.Counters
