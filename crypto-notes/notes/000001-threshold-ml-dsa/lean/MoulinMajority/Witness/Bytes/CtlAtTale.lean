import MoulinMajority.Witness.Bytes.CtlAtBase
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (Tri kit)

abbrev taS : List (Party Tri) := [caS0, caS1, caS2]
def taY : Finding Tri := { silent := taS }
def taT (key : KeyInfo) (M : List (Finset (Party Tri))) (missed : Finset (Party Tri)) : RunSummary Tri :=
  (key, Selector.note 0 ({ matched := M, allowed := taS } : Selector Tri) taS taY, [(taS, taY)], missed)

theorem ta_note (M : List (Finset (Party Tri))) :
    Selector.note 0 ({ matched := M, allowed := taS } : Selector Tri) taS taY = { matched := M, allowed := taS, failed := true, queue := taS } := by
  simp [Selector.note, taY]

theorem ta_C : Tri.corrupt = ∅ := rfl

theorem ta_lasts (missed : Finset (Party Tri)) (hne : missed.Nonempty) :
    ¬ #(missed ∩ Tri.members 0) ≤ #(Tri.members 0) - Tri.threshold 0 := by
  rw [ca_on, inter_univ, card_univ, Fintype.card_fin]
  have := hne.card_pos
  show ¬ #missed ≤ 3 * 1 - 3
  omega

theorem ta_misled (key : KeyInfo) (hk : key.committee = 0) (M : List (Finset (Party Tri))) (missed : Finset (Party Tri))
    (hne : missed.Nonempty) : BlameFails 1 (taT key M missed) ↔ ∃ i ∈ taS, i ∉ missed := by
  have hl := ta_lasts missed hne
  have d01 : caS0 ≠ caS1 := by decide
  have d02 : caS0 ≠ caS2 := by decide
  have d12 : caS1 ≠ caS2 := by decide
  simp only [BlameFails, taT, ta_note, hk, ta_C]
  simp [Finding.Sound, taY, hl, d01, d02, d12]
  tauto

theorem ta_all (key : KeyInfo) (hk : key.committee = 0) (M : List (Finset (Party Tri))) : ¬ BlameFails 1 (taT key M univ) := by
  rw [ta_misled key hk M univ ⟨caS0, mem_univ _⟩]
  simp

theorem ta_two (key : KeyInfo) (hk : key.committee = 0) (M : List (Finset (Party Tri))) : BlameFails 1 (taT key M {caS1, caS2}) := by
  rw [ta_misled key hk M _ (insert_nonempty _ _)]
  exact ⟨caS0, by simp, by decide⟩
end MoulinMajority.OnBytes.Witness
