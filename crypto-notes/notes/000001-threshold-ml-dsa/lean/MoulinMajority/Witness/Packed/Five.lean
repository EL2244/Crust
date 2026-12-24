import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Witness.Packed.Spec
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset MoulinMajority Moulin.Proof

def five : Setup := ⟨5, 64, 1, 1, 1, 32, {⟨4, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩

theorem five_on0 : five.members 0 = univ := by
  ext j; simp [Setup.members, five]

theorem five_onne {ρ : ℕ} (h : ρ ≠ 0) : five.members ρ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem; intro j hj
  rw [Setup.members, Finset.mem_filter] at hj
  exact h hj.2.symm

theorem five_ok : five.Ok := by
  refine ⟨fun j => ⟨by simp [five], by simp only [five]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    show a.val + 1 < b.val + 1
    have : a.val < b.val := hab
    omega
  · refine (card_le_card inter_subset_right).trans ?_
    simp [five, Setup.f]
  · by_cases h : ρ = 0
    · subst h; right; rw [five_on0]; refine ⟨le_rfl, ?_, by simp [five, Up.most]⟩
      show 3 ≤ #(univ : Finset (Fin 5)); simp
    · left; exact five_onne h

theorem five_five : Five five := ⟨five_ok, rfl, five_on0, rfl, by simp [five]⟩

theorem tp_ok {key : KeyInfo} (h : key.committee = 0) : (tp key 4 : Task five).Ok := by
  refine ⟨subset_rfl, ?_, ?_, ?_⟩
  · rw [show (tp key 4 : Task five).parties = five.members key.committee from rfl, h, five_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show five.threshold key.committee ≤ #(five.members key.committee); rw [h, five_on0, card_univ, Fintype.card_fin]; simp [five]
  · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (2 = 0 ∧ 3 = 0 ∨ 2 ≤ 2 ∧ 2 * ((tp key 4 : Task five).f + 2 - 1) + 1 ≤ #(five.members key.committee) ∧
      five.threshold key.committee ≤ 3 ∧ 3 ≤ #(five.members key.committee))
    have hf : (tp key 4 : Task five).f = 1 := by simp [Task.f, Task.committee, tp, h, five, Setup.f]
    rw [hf, h, five_on0]
    refine ⟨le_rfl, by norm_num, dvd_rfl, .inr ⟨le_rfl, by show 5 ≤ #(univ : Finset (Fin 5)); simp, by simp [five],
      by show 3 ≤ #(univ : Finset (Fin 5)); simp⟩⟩

theorem tp_pack {key : KeyInfo} (h : key.committee = 0) : Ok (tp key 4 : Task five) := ⟨five_ok, tp_ok h, by simp [tp]⟩
end MoulinMajority.Packed.Wit
