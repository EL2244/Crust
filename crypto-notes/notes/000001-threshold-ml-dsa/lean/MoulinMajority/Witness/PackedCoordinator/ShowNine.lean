import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Controls.JudgeJoin
import MoulinMajority.Witness.Controls.JudgeSearch
import MoulinMajority.Witness.PackedCoordinator.Spec
import MoulinMajority.Witness.Runs.Pass
open MoulinMajority.Ablation
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset MoulinMajority Moulin.Proof

def nine8 : Setup := Setup.mk 9 64 1 1 1 32 ({⟨8, by norm_num⟩} : Finset (Fin 9)) (fun _ => 0) (fun j => j.val + 1) (fun _ => 7)
  (fun _ => .c32)

theorem nine8_on0 : nine8.members 0 = univ := by
  ext j; simp [Setup.members, nine8]

theorem nine8_onne {ρ : ℕ} (h : ρ ≠ 0) : nine8.members ρ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem; intro j hj
  rw [Setup.members, Finset.mem_filter] at hj
  exact h hj.2.symm

theorem nine8_C : nine8.corrupt = {⟨8, by decide⟩} := rfl
theorem nine8_f (ρ : ℕ) : nine8.f ρ = 3 := by simp [Setup.f, nine8]
theorem nine8_t (ρ : ℕ) : nine8.threshold ρ = 7 := by simp [nine8]

theorem nine8_ok : nine8.Ok := by
  refine ⟨fun j => ⟨by simp [nine8], by simp only [nine8]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    show a.val + 1 < b.val + 1
    have : a.val < b.val := hab
    omega
  · refine (card_le_card inter_subset_right).trans ?_
    rw [nine8_C, nine8_f]; decide
  · by_cases h : ρ = 0
    · subst h; right; rw [nine8_on0]; refine ⟨by rw [nine8_t]; decide, ?_, rfl⟩
      rw [nine8_t]; show 7 ≤ #(univ : Finset (Fin 9)); simp
    · left; exact nine8_onne h

theorem nine8_nine : Nine nine8 := ⟨nine8_ok, rfl, nine8_on0, nine8_t 0, by
  intro i hi; rw [nine8_C, mem_singleton] at hi; subst hi; decide⟩

theorem nine8_sort : (nine8.members 0).sort (· ≤ ·) = List.finRange 9 := by
  rw [nine8_on0]; exact Fin.sort_univ 9

def S9 : List (Party nine8) := List.finRange 9
def W7 : List (Party nine8) := S9.take 7
def s0 : Party nine8 := ⟨0, by decide⟩
def s8 : Party nine8 := ⟨8, by decide⟩
abbrev tn (key : KeyInfo) : Task nine8 := .batch S9.toFinset key ⟨4, 2, 7⟩

theorem pick_nine8 (z : Search nine8) : ({} : Selector nine8).pick 0 z = ({ allowed := S9 }, some W7) := by
  rw [Judge.pick_start Judge.pickPlain z 0 (by rw [nine8_on0, nine8_t]; show 7 ≤ #(univ : Finset (Fin 9)); simp),
    nine8_sort, nine8_t]
  rfl

theorem widen_nine8 : ({ allowed := S9 } : Selector nine8).widen 0 W7 = (S9, 2, 7) := by
  unfold Selector.widen
  simp [nine8_f, Check.ceilDiv, S9, W7]
  rfl

theorem S9_all : S9.toFinset = univ := eq_univ_of_forall fun j => List.mem_toFinset.2 (List.mem_finRange j)

theorem s8_helps : s8 ∈ nine8.corrupt ∧ Helps S9 s8 := ⟨by rw [nine8_C]; exact mem_singleton_self _, List.length_finRange,
  List.mem_finRange _, by show (⟨8, by decide⟩ : Fin 9) ∉ (List.finRange 9).take 7; decide⟩
end MoulinMajority.Packed.CoordinatorWitness.Show
