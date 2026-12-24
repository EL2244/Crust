import MoulinHelped.Witness.Controls.JudgeJoin
import MoulinHelped.Witness.Controls.JudgeSearch
import MoulinHelped.Witness.PackedCoordinator.RunPlan
open MoulinHelped.Ablation
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset MoulinHelped Moulin.Proof

theorem nine0_on0 : nine0.members 0 = univ := by ext j; simp [Setup.members, nine0]
theorem nine0_C : nine0.corrupt = ∅ := rfl
theorem nine0_f (ρ : ℕ) : nine0.f ρ = 3 := rfl
theorem nine0_sort : (nine0.members 0).sort (· ≤ ·) = List.finRange 9 := by rw [nine0_on0]; exact Fin.sort_univ 9

theorem nine0_widen : ({ allowed := (nine0.members 0).sort (· ≤ ·) } : Selector nine0).widen 0 (((nine0.members 0).sort (· ≤ ·)).take 7) =
    (List.finRange 9, 2, 7) := by
  rw [nine0_sort]; unfold Selector.widen
  simp [nine0_f, MoulinMajority.Check.ceilDiv]
  rfl

def S9' : List (Party nine0) := List.finRange 9
def W7' : List (Party nine0) := S9'.take 7
def z0 : Party nine0 := ⟨0, by decide⟩
abbrev sz0 : Size := ⟨4, 2, 7, ((univ : Finset (Party nine0)).filter fun j => j.val < 7).image nine0.point⟩
abbrev tn0 (key : KeyInfo) : Task nine0 := .batch S9'.toFinset key sz0

theorem pick_nine0 (z : Search nine0) : ({} : Selector nine0).pick 0 z = ({ allowed := S9' }, some W7') := by
  rw [Judge.pick_start Judge.pickPlain z 0 (by rw [nine0_on0]; show 7 ≤ #(univ : Finset (Fin 9)); simp), nine0_sort]
  rfl

theorem widen_nine0 : ({ allowed := S9' } : Selector nine0).widen 0 W7' = (S9', 2, 7) := by
  have h := nine0_widen; rw [nine0_sort] at h; exact h

theorem S9'_all : S9'.toFinset = univ := eq_univ_of_forall fun j => List.mem_toFinset.2 (List.mem_finRange j)
theorem W7'_cons : W7' = z0 :: W7'.tail := rfl

theorem tn0_holders (key : KeyInfo) : (tn0 key).holders = univ.filter fun j : Party nine0 => j.val < 7 := by
  have e : (tn0 key).holders = (S9'.toFinset.filter fun j => nine0.point j ∈ sz0.signers) ∪ (((S9'.toFinset \ S9'.toFinset.filter
      fun j => nine0.point j ∈ sz0.signers).sort (· ≤ ·)).take (7 - #(S9'.toFinset.filter fun j => nine0.point j ∈ sz0.signers))).toFinset := rfl
  rw [e]; decide

end MoulinHelped.Packed.CoordinatorWitness.Run
