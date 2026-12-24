import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.CorruptLock
import MoulinHelped.Witness.Runs.ReadyAll
import MoulinHelped.Witness.Specs.WitSpec
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

def duo0 : Setup := ⟨3, 64, 1, 1, 0, 32, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩

theorem duo0_on0 : duo0.members 0 = univ := by ext j; simp [Setup.members, duo0]
theorem duo0_onne {ρ : ℕ} (h : ρ ≠ 0) : duo0.members ρ = ∅ := by
  apply eq_empty_of_forall_notMem; intro j hj; rw [Setup.members, mem_filter] at hj; exact h hj.2.symm
theorem duo0_ok : duo0.Ok := by
  refine ⟨fun j => ⟨by simp [duo0], by have := j.2; simp only [duo0] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; show a.val + 1 < b.val + 1; have : a.val < b.val := hab; omega
  · exact (card_le_card inter_subset_right).trans (by simp [duo0])
  · by_cases h : ρ = 0
    · subst h; right; rw [duo0_on0]; exact ⟨by simp [duo0], by show 3 ≤ #(univ : Finset (Fin 3)); simp, rfl⟩
    · left; exact duo0_onne h
theorem duo0_duo : Duo duo0 := ⟨duo0_ok, rfl, duo0_on0, rfl, rfl, fun _ => rfl⟩
theorem duo0_C : duo0.corrupt = ∅ := rfl

abbrev mk0D : Task duo0 := .keygen 0
theorem mk0D_ok : mk0D.Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show (duo0.members 0).Nonempty; rw [duo0_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show duo0.minBatch 0 ≤ #(duo0.members 0); rw [duo0_on0]; show 3 ≤ #(univ : Finset (Fin 3)); simp
theorem mk0D_hon : Witness.hon mk0D = univ := by
  show duo0.members 0 \ duo0.corrupt = _; rw [duo0_on0, duo0_C, sdiff_empty]

end MoulinHelped.Fast.Witness
