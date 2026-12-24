import Common.Hops.Proof.PassMeets
import Rime.Proof.OpenForm.Collide
import Rime.Proof.OpenForm.TopSpec
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.OpenForm.Blame
open Classical Shared.Games Shared.GamesRime Common
theorem packs : Packs := fun ℓ hl j z res h => by
  have all : ∀ ℓ ∈ lines, ℓ.places ≠ [] ∧ ∀ P ∈ ℓ.places, 1058 * P.V < 2 ^ 19 * 2 ^ 19 := by decide +kernel
  obtain ⟨h0, h1⟩ := all ℓ hl
  have hm : ℓ.place j ∈ ℓ.places := by
    unfold Line.place
    rcases lt_or_ge j ℓ.places.length with hj | hj
    · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    · rw [List.getD_eq_default _ _ hj]
      cases e : ℓ.places with
      | nil => exact (h0 e).elim
      | cons a l => exact List.mem_cons_self ..
  simp only [short, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.trans_lt (Nat.sqrt_lt.2 (h1 _ hm))
theorem claims_of (sure : Sure) (tool : Hop.Collides) : Claims := by
  obtain ⟨bound, apart⟩ := joins sure (collides_of tool) repeats twins
  refine ⟨sure, bound, apart, packs, fun _ _ _ _ => rfl, fun ℓ W hL A q m hq hm => ?_, fun ℓ W hL A q d h m hA hm => ?_⟩
  · refine (bound ℓ W hL A _ m ((Pass.meets _ _ _ _ _).1 A q fun _ => hq) hm).trans (le_of_eq ?_)
    simp only [Gains.counted]; push_cast; ring
  · refine (bound ℓ W hL _ _ m ((Pass.meets _ _ _ _ _).2 A q d h hA) hm).trans (le_of_eq ?_)
    have : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
    simp only [Gains.quantum, Nat.cast_one, this, one_mul]; push_cast; ring
end Rime.OpenForm.Blame
