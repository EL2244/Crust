import Refine.MoulinMajority.Proof.Packed.Math.Turns
import MoulinMajority.Proof.Packed.AlgSeats
open MoulinMajority.Packed
/-! # Which parties a dealing of a packed batch reaches

Dealing g of a packed batch rotates the side (the parties of S, or the holders) by g. The first open parties of the
rotated side take the dealer's told values, and each other party's value is fixed by a stream. A party at position p of the
side sits at rank (p + m - g mod m) mod m of the rotation. The code tests ranks, where the model takes lists. -/
noncomputable section
namespace Refine.Moulin.Packed
open Classical Finset MoulinMajority
open Refine.Moulin.Pk (turnPlace turnPlace_lt)
variable {G : Setup} (t : MoulinMajority.Task G)

/-- The rank of position p in a side of m parties rotated by g. -/
abbrev rank (p g m : ℕ) : ℕ := turnPlace m p g
/-- Whether the dealer at position i (m if it lies outside the side) tells the party at position j a value in dealing g. -/
def tells (i j g m open' : ℕ) : Prop := rank j g m < open' ∧ i ≠ j ∧ ¬ (i < m ∧ open' ≤ rank i g m ∧ rank j g m = 0)
instance (i j g m o : ℕ) : Decidable (tells i j g m o) := by unfold tells; infer_instance
/-- The position of a party in the side of deal b, which is the length of the side for a party outside. -/
def pos (b : Bool) (j : Party G) : ℕ := (holders t b).idxOf j
/-- The parties of the side that each dealing of deal b reaches with told values, and their count. -/
def opens (b : Bool) : ℕ := (holders t b).length - degree t b - 1

theorem mem_opened {b : Bool} {j : Party G} (hj : j ∈ holders t b) (g : ℕ) :
    j ∈ openParties t b g ↔ rank (pos t b j) g (holders t b).length < opens t b := by
  show j ∈ ((holders t b).rotate g).take (opens t b) ↔ _
  have hp : pos t b j < (holders t b).length := List.idxOf_lt_length_of_mem hj
  have e : (holders t b)[pos t b j] = j := List.getElem_idxOf hp
  have h := Pk.mem_rotate_take (Packed.seats_nodup b) hp g (opens t b)
  rw [e] at h
  exact h

theorem mem_take_getElem {α : Type} {L : List α} (hn : L.Nodup) {r : ℕ} (hr : r < L.length) (n : ℕ) :
    L[r] ∈ L.take n ↔ r < n := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := List.mem_take_iff_getElem.1 h
    have hi' : i < L.length := by omega
    have := (hn.getElem_inj_iff (i := i) (j := r) (hi := hi') (hj := hr)).1 e
    omega
  · intro h
    exact List.mem_take_iff_getElem.2 ⟨r, by omega, rfl⟩

theorem mem_take_tail_getElem {α : Type} {L : List α} (hn : L.Nodup) {r : ℕ} (hr : r < L.length) (n : ℕ) :
    L[r] ∈ (L.take n).tail ↔ 1 ≤ r ∧ r < n := by
  cases L with
  | nil => simp at hr
  | cons a L =>
    have ht : (List.take n (a :: L)).tail = List.take (n - 1) L := by
      rcases n with _ | n
      · simp
      · simp
    rw [ht]
    rcases r with _ | r
    · simp only [List.getElem_cons_zero, Nat.le_zero, one_ne_zero, false_and, iff_false]
      intro h
      exact (List.nodup_cons.1 hn).1 (List.mem_of_mem_take h)
    · simp only [List.getElem_cons_succ]
      rw [mem_take_getElem (List.nodup_cons.1 hn).2 (by simp at hr; omega)]
      omega

/-- The position of a party of the side, and the position past the side of one outside it. -/
theorem pos_lt {b : Bool} {j : Party G} (hj : j ∈ holders t b) : pos t b j < (holders t b).length :=
  List.idxOf_lt_length_of_mem hj
theorem pos_out {b : Bool} {j : Party G} (hj : j ∉ holders t b) : pos t b j = (holders t b).length :=
  List.idxOf_eq_length hj

theorem mem_told {b : Bool} {i j : Party G} (hj : j ∈ holders t b) (g : ℕ) :
    j ∈ toldParties t b i g ↔ tells (pos t b i) (pos t b j) g (holders t b).length (opens t b) := by
  have hp := pos_lt t hj
  have hO := mem_opened t hj g
  have hr := turnPlace_lt hp g
  unfold tells
  by_cases hi : i ∈ holders t b
  swap
  · rw [pos_out t hi]
    show j ∈ (if i ∉ holders t b then openParties t b g else _) ↔ _
    rw [if_pos hi]
    constructor
    · intro h; exact ⟨hO.1 h, by omega, by omega⟩
    · intro h; exact hO.2 h.1
  show j ∈ (if i ∉ holders t b then openParties t b g else
    if i ∈ openParties t b g then (openParties t b g).erase i else (openParties t b g).tail) ↔ _
  rw [if_neg (not_not.2 hi)]
  by_cases hi' : i ∈ openParties t b g
  · rw [if_pos hi']
    have hO' := (mem_opened t hi g).1 hi'
    have hnd : (openParties t b g).Nodup := ((List.nodup_rotate.2 (Packed.seats_nodup b)).sublist (List.take_sublist _ _))
    rw [hnd.mem_erase_iff]
    have hne : i ≠ j ↔ pos t b i ≠ pos t b j := by
      constructor
      · intro h e; exact h ((List.idxOf_inj hi).1 e)
      · intro h e; exact h (e ▸ rfl)
    rw [← hO, ne_comm, hne]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, fun h => by omega⟩
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
  · rw [if_neg hi']
    have hin := hi
    have hpi := pos_lt t hin
    have hnot : ¬ rank (pos t b i) g (holders t b).length < opens t b := fun h => hi' ((mem_opened t hin g).2 h)
    have e := List.getElem_idxOf hp
    have key := mem_take_tail_getElem ((List.nodup_rotate (n := g)).2 (Packed.seats_nodup b)) (r := rank (pos t b j) g (holders t b).length)
      (by rw [List.length_rotate]; exact hr) (opens t b)
    have hget : ((holders t b).rotate g)[rank (pos t b j) g (holders t b).length]'(by rw [List.length_rotate]; exact hr) = j := by
      rw [List.getElem_rotate]
      have h2 : (rank (pos t b j) g (holders t b).length + g) % (holders t b).length = pos t b j := Pk.turnPlace_add hp
      simp only [h2]
      exact e
    rw [hget] at key
    show j ∈ (((holders t b).rotate g).take (opens t b)).tail ↔ _
    rw [key]
    clear hget key
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h2, fun h => hnot (h ▸ h2), fun h => by omega⟩
    · rintro ⟨h1, -, h3⟩; exact ⟨by by_contra h; exact h3 ⟨hpi, by omega, by omega⟩, h1⟩
end Refine.Moulin.Packed
