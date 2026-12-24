import Refine.MoulinMajorityFull.Proof.BatchCoordinatorCarried
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import MoulinMajority.Proof.PostPlan
open Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem dealForm_small {t : MoulinMajority.Task G}
    (hc21 : ∀ b, ceilDiv (t.plan.count t b).1 t.width ≤ 2 ^ 21 ∧ ceilDiv (t.plan.count t b).2 t.width ≤ 2 ^ 21) (b : Bool) :
    (dealForm t b).size ≤ 2 ^ 29 := by
  have hw0 : width false ≤ 64 := by unfold width; split <;> omega
  have hw1 : width true ≤ 64 := by unfold width; split <;> omega
  obtain ⟨a1, a2⟩ := hc21 b
  simp only [dealForm, Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have := Nat.mul_le_mul a1 hw0
  have := Nat.mul_le_mul a2 hw1
  omega

omit X in
theorem deal_entry_le (hG : G.Ok) {l : Link G} (ht : l.task.Ok)
    (hc21 : ∀ b, ceilDiv (l.task.plan.count l.task b).1 l.task.width ≤ 2 ^ 21 ∧ ceilDiv (l.task.plan.count l.task b).2 l.task.width ≤ 2 ^ 21)
    (j : Party G) (b : Bool) : sizeOf' (ByteBlame.sentForm l j (.deal b)) ≤ 2 ^ 37 := by
  rw [sentForm_deal]
  split_ifs
  · rw [← List.map_const', sizeOf'_const]
    have hall := allParties_length_le hG ht
    have htg : (Field.targets l.task j (.deal b)).length ≤ 256 := by
      simp only [Field.targets]
      refine (List.length_filter_le _ _).trans (le_trans ?_ hall)
      cases b <;> simp only [Task.holders, Bool.false_eq_true, if_false, if_true]
      · unfold Task.dealers; split
        · rename_i heq; simp [allParties, Task.partyList, Task.parties, heq]
        · refine (List.length_take_le' _ _).trans ?_; simp [allParties, Task.partyList, Task.parties]
      · split <;> simp [allParties, Task.partyList, Task.parties, Task.receiverList]
    have hs := dealForm_small hc21 b
    calc _ ≤ 256 * ((dealForm l.task b).size + 0) := Nat.mul_le_mul_right _ htg
      _ ≤ 2 ^ 37 := by omega
  · simp [sizeOf']

omit X in
theorem deal_rest {t : MoulinMajority.Task G} (hnh : ∀ S k ρ, t ≠ .reshare S k ρ) {rest : List (MoulinMajority.Field G)}
    (hfl : t.rounds.getD 1 [] = .deal false :: .deal true :: rest) :
    t.slots = 0 ∧ (rest = [] ∨ rest = [.octets t.partyList, .word 64]) := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds] at hfl
  · exact ⟨rfl, .inl hfl⟩
  · exact ⟨rfl, .inr (by rw [← hfl])⟩
  · exact absurd rfl (hnh _ _ _)

omit X in
theorem private_small (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok)
    (hc21 : ∀ b, ceilDiv (t.plan.count t b).1 t.width ≤ 2 ^ 21 ∧ ceilDiv (t.plan.count t b).2 t.width ≤ 2 ^ 21) {j : Party G}
    {rest : List (MoulinMajority.Field G)} (hrest : rest = [] ∨ rest = [.octets t.partyList, .word 64]) :
    (∀ x ∈ formsOf (privateForms t j) (Field.deal false :: Field.deal true :: rest), x.1.length ≤ 2 ∧ x.1.size + x.2 ≤ 2 ^ 29) ∧
      (formsOf (privateForms t j) (Field.deal false :: Field.deal true :: rest)).length ≤ 1024 := by
  have hall := allParties_length_le hG ht
  have hsrc : ∀ f : MoulinMajority.Field G, (f.senders t).length ≤ 256 → (f.sources t j).length ≤ 256 := fun f h => by
    unfold Field.sources; split
    · simp
    · exact (List.length_filter_le _ _).trans h
  have hdl : t.dealers.length ≤ 256 := by
    refine le_trans ?_ hall
    unfold Task.dealers; split
    · simp [allParties, Task.partyList, Task.parties]
    · refine (List.length_take_le' _ _).trans ?_; simp [allParties, Task.partyList, Task.parties]
  have hol : t.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
  have hd0 := hsrc (.deal false) (by simpa [Field.senders] using hdl)
  have hd1 := hsrc (.deal true) (by simpa [Field.senders] using hdl)
  have ho := hsrc (.octets t.partyList) (by simpa [Field.senders] using hol)
  have hw := hsrc (.word 64) (by simp [Field.senders])
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [formsOf, privateForms, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨f, hf, _, -, rfl⟩ := hx
    have hf' : f = .deal false ∨ f = .deal true ∨ f = .octets t.partyList ∨ f = .word 64 := by
      rcases hrest with rfl | rfl <;> simp at hf <;> tauto
    rcases hf' with rfl | rfl | rfl | rfl
    · exact ⟨by simp [Field.piece, dealForm], by simpa [Field.piece] using dealForm_small hc21 false⟩
    · exact ⟨by simp [Field.piece, dealForm], by simpa [Field.piece] using dealForm_small hc21 true⟩
    · exact ⟨by simp [Field.piece], by simp [Field.piece, Form.size]⟩
    · exact ⟨by simp [Field.piece], by simp [Field.piece, Form.size]⟩
  · rcases hrest with rfl | rfl <;> simp only [formsOf, privateForms, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_map] <;> omega

omit X in
theorem plan_small (t : MoulinMajority.Task G) (h : Check.Sized t.plan) :
    t.plan.signs ≤ 2 ^ 24 ∧ t.plan.masks ≤ 2 ^ 24 ∧ t.plan.kept ≤ 2 ^ 25 ∧ t.plan.keptModQ ≤ 2 ^ 24 := by
  obtain ⟨h0, h1⟩ := h
  cases t <;> simp only [Task.plan] at * <;> omega

end Refine.MoulinMajorityFull
