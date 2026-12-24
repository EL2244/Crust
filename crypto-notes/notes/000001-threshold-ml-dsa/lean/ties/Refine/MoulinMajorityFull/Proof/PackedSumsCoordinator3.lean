import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedSumsNew
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset

theorem openN_mod (ss : List ℕ) (dg g : ℕ) : openN ss dg (g % ss.length) = openN ss dg g := by
  unfold openN; rw [List.rotate_mod]

theorem toldN_mod (ss : List ℕ) (dg dv g : ℕ) : toldN ss dg dv (g % ss.length) = toldN ss dg dv g := by
  unfold toldN; rw [openN_mod]

theorem toldN_sub (ss : List ℕ) (dg dv g x : ℕ) (h : x ∈ toldN ss dg dv g) : x ∈ openN ss dg g := by
  unfold toldN at h; dsimp only at h
  split_ifs at h with h1 h2
  · exact List.mem_of_mem_erase h
  · exact List.mem_of_mem_tail h
  · exact h

theorem telling_at (ds ss : List ℕ) (dg g i jj : ℕ) (hi : i < ds.length) (hj : jj < ss.length) :
    (tellingN ds ss dg).getD ((ds.length * (g % ss.length) + i) * ss.length + jj) false =
      decide (ss.getD jj 0 ∈ toldN ss dg (ds.getD i 0) g) := by
  have hr : 0 < ss.length := by omega
  have hgm : g % ss.length < ss.length := Nat.mod_lt _ hr
  have hx : (ds.length * (g % ss.length) + i) * ss.length + jj < ss.length * ds.length * ss.length := by
    have h1 : ds.length * (g % ss.length) + i < ds.length * ss.length := by
      have : ds.length * (g % ss.length) + ds.length ≤ ds.length * ss.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hgm
      omega
    have : (ds.length * (g % ss.length) + i) * ss.length + ss.length ≤ ds.length * ss.length * ss.length := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
    have e : ds.length * ss.length * ss.length = ss.length * ds.length * ss.length := by ring
    omega
  unfold tellingN
  simp only []
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
  simp only [Option.map_some, Option.getD_some]
  have h1 : ((ds.length * (g % ss.length) + i) * ss.length + jj) % ss.length = jj := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h2 : ((ds.length * (g % ss.length) + i) * ss.length + jj) / ss.length = ds.length * (g % ss.length) + i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hj, Nat.zero_add]
  obtain ⟨h3, h4⟩ := div_mod_of_key hi (rfl : ds.length * (g % ss.length) + i = _)
  rw [h1, h2, h3, h4, toldN_mod]

theorem range_filter_lt (D g : ℕ) (hg : g ≤ D) : (List.range D).filter (fun x => decide (x < g)) = List.range g := by
  induction D with
  | zero => have : g = 0 := by omega
            subst this; rfl
  | succ D ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : g = D + 1
    · subst h
      rw [List.filter_eq_self.2 (fun x hx => by simp at hx; simp; omega)]
      simp [List.range_succ]
    · rw [ih (by omega)]
      simp; omega

theorem told_count_open (ss : List ℕ) (hnd : ss.Nodup) (dg D j dv g : ℕ) (hj : j ∈ ss) (hg : g ≤ D) :
    (((openD ss dg D j).filter (fun x => decide (x < g))).filter (fun g' => decide (j ∈ toldN ss dg dv g'))).length =
      ((List.range g).filter (fun g' => decide (j ∈ toldN ss dg dv g'))).length := by
  unfold openD
  rw [if_pos hj, List.filter_filter, List.filter_filter]
  have hp : ss.idxOf j < ss.length := List.idxOf_lt_length_iff.2 hj
  have hPQ : ∀ x, j ∈ toldN ss dg dv x → turnPlace ss.length (ss.idxOf j) x < ss.length - dg - 1 := by
    intro x hx
    have hx' := toldN_sub ss dg dv x j hx
    unfold openN at hx'
    have e : ss[ss.idxOf j] = j := List.getElem_idxOf hp
    rw [← e] at hx'
    exact (mem_rotate_take hnd hp x _).1 hx'
  have : (List.range D).filter (fun x => decide (j ∈ toldN ss dg dv x) && decide (x < g) &&
      decide (turnPlace ss.length (ss.idxOf j) x < ss.length - dg - 1)) =
      ((List.range D).filter (fun x => decide (x < g))).filter (fun x => decide (j ∈ toldN ss dg dv x)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : j ∈ toldN ss dg dv x
    · simp [h, hPQ x h]
    · simp [h]
  rw [this, range_filter_lt D g hg]
end Refine.MoulinMajorityFull.Packed
