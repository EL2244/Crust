import Refine.MoulinMajorityFull.Proof.PackedSumsNat2
import Refine.MoulinMajorityFull.Proof.Quorum
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} (t : MoulinMajority.Task G)

theorem told_length (b : Bool) (i : Party G) (g : ℕ) :
    (toldParties t b i g).length = (openParties t b g).length - (if i ∈ holders t b then 1 else 0) := by
  unfold toldParties
  by_cases hs : i ∈ holders t b
  · simp only [hs, not_true_eq_false, if_false, if_true]
    split_ifs with ho
    · rw [List.length_erase_of_mem ho]
    · rw [List.length_tail]
  · simp [hs]

theorem opened_nodup (b : Bool) (g : ℕ) : (openParties t b g).Nodup :=
  ((List.nodup_rotate).2 (Packed.seats_nodup b)).sublist (List.take_sublist _ _)

theorem told_nodup (b : Bool) (i : Party G) (g : ℕ) : (toldParties t b i g).Nodup := by
  unfold toldParties
  dsimp only
  split_ifs <;> first | exact opened_nodup t b g | exact (opened_nodup t b g).erase _ |
    exact (opened_nodup t b g).sublist (List.tail_sublist _)

theorem toldAt_length (i : Party G) (x : Bool × Bool × ℕ) :
    (toldAt t i x).length = ∑ g ∈ range (ceilDiv x.2.2 (Packed.width t)), (toldParties t x.1 i g).length := by
  have hn := Packed.seats_nodup (t := t) x.1
  unfold toldAt
  rw [List.length_flatMap]
  rw [← List.sum_toFinset _ hn]
  have e1 : ∀ j, ((List.range (ceilDiv x.2.2 (Packed.width t))).filter (fun g => decide (j ∈ toldParties t x.1 i g))).length =
      ∑ g ∈ range (ceilDiv x.2.2 (Packed.width t)), if j ∈ toldParties t x.1 i g then 1 else 0 := by
    intro j
    rw [Finset.sum_boole, ← List.countP_eq_length_filter]
    rw [show ((range (ceilDiv x.2.2 (Packed.width t))).filter fun g => j ∈ toldParties t x.1 i g) = ((List.range (ceilDiv x.2.2 (Packed.width t))).filter fun g => decide (j ∈ toldParties t x.1 i g)).toFinset by
      ext g; simp]
    rw [List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.countP_eq_length_filter]
    simp
  simp only [List.length_map]
  rw [Finset.sum_congr rfl fun j _ => e1 j]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_boole]
  have : ((holders t x.1).toFinset.filter fun j => j ∈ toldParties t x.1 i g) = (toldParties t x.1 i g).toFinset := by
    ext j
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨List.mem_rotate.1 (List.mem_of_mem_take (told_sub x.1 i g h)), h⟩
  simp only [Nat.cast_id]
  rw [this, List.toFinset_card_of_nodup (told_nodup t x.1 i g)]

theorem all_of_last (b : Bool) {l : Party G} (hl : t.partyList.getLast? = some l) (hm : l ∈ holders t b) :
    ∀ i ∈ t.parties, i ∈ holders t b := by
  intro i hi
  have hio : i ∈ t.partyList := by simp [Task.partyList, hi]
  cases b with
  | false => exact hio
  | true =>
    rw [signers_sort] at hm ⊢
    have hn := olds_nodup t
    rw [List.getLast?_eq_getElem?] at hl
    have hlen : t.partyList.length - 1 < t.partyList.length := by
      rcases Nat.lt_or_ge (t.partyList.length - 1) t.partyList.length with h | h
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hl; cases hl
    rw [List.getElem?_eq_getElem hlen] at hl
    obtain ⟨a, ha, e⟩ := List.mem_take_iff_getElem.1 hm
    have ha' : a < t.partyList.length := by omega
    have : a = t.partyList.length - 1 := (hn.getElem_inj_iff (hi := ha') (hj := hlen)).1 (e.trans (Option.some.inj hl).symm)
    rw [List.take_of_length_le (by omega)]
    exact hio

theorem toldAt_le_last (x : Bool × Bool × ℕ) {l : Party G} (hl : t.partyList.getLast? = some l) (i : Party G) (hi : i ∈ t.parties) :
    (toldAt t i x).length ≤ (toldAt t l x).length := by
  rw [toldAt_length, toldAt_length]
  apply Finset.sum_le_sum
  intro g _
  rw [told_length, told_length]
  by_cases hm : l ∈ holders t x.1
  · rw [if_pos hm, if_pos (all_of_last t x.1 hl hm i hi)]
  · rw [if_neg hm]; omega
end Refine.MoulinMajorityFull.Packed
