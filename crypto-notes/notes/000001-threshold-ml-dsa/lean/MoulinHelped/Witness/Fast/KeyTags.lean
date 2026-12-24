import MoulinHelped.Witness.Runs.MoreKeyAll
import MoulinHelped.Witness.Specs.WitSpec
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped MoulinHelped.Witness

def duoKey : Setup := ⟨3, 64, 1, 1, 1, 32, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem duoKey_on0 : duoKey.members 0 = univ := by ext j; simp [Setup.members, duoKey]
theorem duoKey_onne {ρ : ℕ} (h : ρ ≠ 0) : duoKey.members ρ = ∅ := by
  apply eq_empty_of_forall_notMem; intro j hj; rw [Setup.members, mem_filter] at hj; exact h hj.2.symm
theorem duoKey_ok : duoKey.Ok := by
  refine ⟨fun j => ⟨by simp [duoKey], by have := j.2; simp only [duoKey] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; show a.val + 1 < b.val + 1; have : a.val < b.val := hab; omega
  · exact (card_le_card inter_subset_right).trans (by simp [duoKey])
  · by_cases h : ρ = 0
    · subst h; right; rw [duoKey_on0]; exact ⟨by simp [duoKey], by show 3 ≤ #(univ : Finset (Fin 3)); simp, rfl⟩
    · left; exact duoKey_onne h
theorem duoKey_duo : Duo duoKey := ⟨duoKey_ok, rfl, duoKey_on0, rfl, rfl, fun _ => rfl⟩
theorem duoKey_make : (Task.keygen 0 : Task duoKey).Ok := by
  refine ⟨subset_rfl, ⟨⟨0, by decide⟩, by simp [Task.parties, duoKey_on0]⟩, ?_, trivial⟩
  show duoKey.minBatch 0 ≤ #(duoKey.members 0)
  rw [duoKey_on0]; show max 2 (2 * 1 + 1) ≤ #(univ : Finset (Fin 3)); simp
theorem duoKey_hon : hon (Task.keygen 0 : Task duoKey) = univ := by
  rw [hon, show (Task.keygen 0 : Task duoKey).parties = univ from duoKey_on0]; exact sdiff_empty

theorem key_tags : KeyTags := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table duoKey_ok (.keygen 0) duoKey_make rfl δ
  obtain ⟨n, key, w, s, hz, hk⟩ := More.key_reached duoKey_ok (.keygen 0) rfl duoKey_make
    (by rw [duoKey_hon]; exact ⟨⟨0, by decide⟩, mem_univ _⟩) (by rw [duoKey_hon]; decide) (by decide) hδ hT
  exact ⟨duoKey, _, (w, (s, false)), key, duoKey_duo, rfl, hk.home, hz, hk.made, hk.holds⟩
end MoulinHelped.Fast.Witness
