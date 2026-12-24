import Refine.MoulinMajority.Proof.Packed.Turn
import MoulinMajority.Model.Bytes.Encoding
open MoulinMajority.Check MoulinMajority.Packed
/-! # The count of entries that a dealer tells, and the values that a party takes -/
noncomputable section
namespace Refine.Moulin.Packed
open Classical Finset MoulinMajority
variable {G : Setup} (t : MoulinMajority.Task G)

theorem opened_nodup (b : Bool) (g : ℕ) : (openParties t b g).Nodup :=
  (List.nodup_rotate.2 (Packed.seats_nodup b)).sublist (List.take_sublist _ _)
theorem told_sublist (b : Bool) (i : Party G) (g : ℕ) : (toldParties t b i g).Sublist (openParties t b g) := by
  unfold toldParties
  dsimp only
  split_ifs <;> first | exact .refl _ | exact List.erase_sublist | exact List.tail_sublist _
theorem told_length (b : Bool) (i : Party G) (g : ℕ) : (toldParties t b i g).length = opens t b - if i ∈ holders t b then 1 else 0 := by
  have e : (openParties t b g).length = opens t b := by rw [openParties, List.length_take, List.length_rotate, opens]; omega
  unfold toldParties
  by_cases hs : i ∈ holders t b
  · simp only [hs, not_true_eq_false, if_false, if_true]
    split_ifs with ho
    · rw [List.length_erase_of_mem ho, e]
    · rw [List.length_tail, e]
  · simp [hs, e]
/-- A dealer tells the same count of parties in each dealing. -/
theorem toldAt_length (i : Party G) (x : Bool × Bool × ℕ) :
    (toldAt t i x).length = ceilDiv x.2.2 (Packed.width t) * (opens t x.1 - if i ∈ holders t x.1 then 1 else 0) := by
  have hn := Packed.seats_nodup (t := t) x.1
  have e1 (j) : ((List.range (ceilDiv x.2.2 (Packed.width t))).filter (fun g => decide (j ∈ toldParties t x.1 i g))).length =
      ∑ g ∈ range (ceilDiv x.2.2 (Packed.width t)), if j ∈ toldParties t x.1 i g then 1 else 0 := by
    rw [Finset.sum_boole, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext g; simp
  unfold toldAt
  rw [List.length_flatMap, ← List.sum_toFinset _ hn]
  simp only [List.length_map]
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => opens t x.1 - if i ∈ holders t x.1 then 1 else 0)]
  · simp
  intro g _
  have s := told_sublist t x.1 i g
  rw [Finset.sum_boole, Nat.cast_id, ← told_length t x.1 i g, ← List.toFinset_card_of_nodup ((opened_nodup t x.1 g).sublist s)]
  congr 1; ext j
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_rotate.1 (List.mem_of_mem_take (s.subset h)), h⟩⟩

/-- The test by which the party at position p of side b takes a value of reply n, where c is the value's place, divided by the width in reply 2. -/
def Takes (b : Bool) (n p c : ℕ) : Prop :=
  if n = 2 then rank p c (holders t b).length < opens t b else t.f ≤ rank p c (holders t b).length
theorem takes_mod (b : Bool) (n p c : ℕ) : Takes t b n p (c % (holders t b).length) ↔ Takes t b n p c := by
  simp only [Takes, rank, Pk.turnPlace, Nat.mod_mod]
theorem gotAt_eq {j : Party G} (n : ℕ) (x : Bool × Bool × ℕ) : gotAt t j n x = if j ∈ holders t x.1 then
    (List.range x.2.2).filter fun g => Takes t x.1 n (pos t x.1 j) (g / if n = 2 then Packed.width t else 1) else [] := by
  unfold gotAt Takes
  split_ifs with h2 hj hj
  · exact List.filter_congr fun g _ => by rw [decide_eq_decide, mem_opened t hj]
  · exact List.filter_eq_nil_iff.2 fun g _ h => hj (List.mem_rotate.1 (List.mem_of_mem_take (of_decide_eq_true h)))
  · refine List.filter_congr fun g _ => ?_
    have := Pk.mem_rotate_drop (Packed.seats_nodup x.1) (pos_lt t hj) g t.f
    rw [show (holders t x.1)[pos t x.1 j]'(pos_lt t hj) = j from List.getElem_idxOf _] at this
    rw [decide_eq_decide, this, not_lt, Nat.div_one]
  · exact List.filter_eq_nil_iff.2 fun g _ h => hj (List.mem_rotate.1 (List.mem_of_mem_drop (of_decide_eq_true h)))
end Refine.Moulin.Packed
