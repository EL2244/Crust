import Complete.Defs
import Complete.Slot
import Complete.Count
/-! The chance that all entries of s₁ are zero in a slot of the transform. -/
namespace MlDsa.Complete
open Skel Skel.Dist Classical
open Problems (polysQ keyLaw)
open Sig.Codec (ζ)

def Zero (k : Nat) (s : Nat → Int) : Prop := ∀ l < 5, Sig.NP.slot ζ k (polysQ s l) = 0
attribute [local irreducible] prodF polysQ Sig.NP.slot Digits.count
theorem slot_zero {k : Nat} (hk : k < 256) : keyLaw.Pr (fun s => decide (Zero k s)) ≤ (((471 : Nat) : Rat) / (2 * 4 + 1 : Nat) ^ 10) ^ 5 :=
  Rat.le_trans (le_of_eq' (E_congr _ fun _ => congrArg ind (decide_eq_decide.2 Iff.rfl)))
    (zero_le (η := 4) hk (by decide) (fun _ => Digits.most) 5 (N := 2816) (by decide))
theorem vanish : Vanish := by
  refine Rat.le_trans (E_le_lsum_of_cover _ (List.range 256)
    (h := fun k s => ind (decide (Zero k s))) fun s _ => ?_)
    (Rat.le_trans (lsum_le fun k hk => slot_zero (List.mem_range.1 hk)) (by rw [lsum_const, List.length_range]; decide +kernel))
  dsimp only
  by_cases c : Units s
  · rw [decide_eq_false (p := ¬ Units s) fun n => n c, ind_false]
    exact lsum_nonneg fun _ _ => ind_nonneg _
  · obtain ⟨k, hk, z⟩ : ∃ k < 256, Zero k s := byContradiction fun n => c fun k hk =>
      byContradiction fun n' => n ⟨k, hk, fun l hl => byContradiction fun e => n' ⟨l, hl, e⟩⟩
    refine Rat.le_trans ?_ (le_lsum_of_mem (fun _ _ => ind_nonneg _) (List.mem_range.2 hk))
    exact Rat.le_trans (ind_le_one _) (le_of_eq' (congrArg ind (decide_eq_true z)).symm)
end MlDsa.Complete
