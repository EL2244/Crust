import MoulinMajority.Witness.Controls.JudgeJoin
import MoulinMajority.Witness.Controls.JudgeSearch
import MoulinMajority.Witness.PackedCoordinator.RunPlan
open MoulinMajority.Ablation
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset MoulinMajority Moulin.Proof

theorem nine0_on0 : nine0.members 0 = univ := by ext j; simp [Setup.members, nine0]
theorem nine0_C : nine0.corrupt = ∅ := rfl
theorem nine0_f (ρ : ℕ) : nine0.f ρ = 3 := by simp [Setup.f, nine0]
theorem nine0_t (ρ : ℕ) : nine0.threshold ρ = 7 := by simp [nine0]
theorem nine0_sort : (nine0.members 0).sort (· ≤ ·) = List.finRange 9 := by rw [nine0_on0]; exact Fin.sort_univ 9

theorem nine0_widen : ({ allowed := (nine0.members 0).sort (· ≤ ·) } : Selector nine0).widen 0 (((nine0.members 0).sort (· ≤ ·)).take 7) =
    (List.finRange 9, 2, 7) := by
  rw [nine0_sort]; unfold Selector.widen
  simp [nine0_f, Check.ceilDiv]
  rfl

def S9' : List (Party nine0) := List.finRange 9
def W7' : List (Party nine0) := S9'.take 7
def z0 : Party nine0 := ⟨0, by decide⟩
abbrev tn0 (key : KeyInfo) : Task nine0 := .batch S9'.toFinset key ⟨4, 2, 7⟩

theorem pick_nine0 (z : Search nine0) : ({} : Selector nine0).pick 0 z = ({ allowed := S9' }, some W7') := by
  rw [Judge.pick_start Judge.pickPlain z 0 (by rw [nine0_on0, nine0_t]; show 7 ≤ #(univ : Finset (Fin 9)); simp),
    nine0_sort, nine0_t]
  rfl

theorem widen_nine0 : ({ allowed := S9' } : Selector nine0).widen 0 W7' = (S9', 2, 7) := by
  have h := nine0_widen; rw [nine0_sort] at h; exact h

theorem S9'_all : S9'.toFinset = univ := eq_univ_of_forall fun j => List.mem_toFinset.2 (List.mem_finRange j)
theorem W7'_cons : W7' = z0 :: W7'.tail := rfl

theorem tn0_keepers (key : KeyInfo) : (tn0 key).signers = univ.filter fun j : Party nine0 => j.val < 7 := by
  have e : (tn0 key).signers = (((S9'.toFinset).sort (· ≤ ·)).take 7).toFinset := rfl
  rw [e, S9'_all]
  show (List.take 7 ((univ : Finset (Fin 9)).sort (· ≤ ·))).toFinset = (univ.filter fun j : Fin 9 => j.val < 7)
  rw [Fin.sort_univ 9]; decide
end MoulinMajority.Packed.CoordinatorWitness.Run
