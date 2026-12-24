import SelfTarget.Walk
/-! Places and slots. -/
namespace Threshold.Target
open Skel Classical
open MM (FinT univ card)
variable {T C : Type} [FinT T] [FinT C] [Nonempty C] {r : Nat} [NeZero r]

theorem idx_lt {α : Type} [FinT α] (a : α) : (univ α).idxOf a < card α := List.idxOf_lt_length_of_mem (MM.mem_univ a)
theorem get_idx {α : Type} [FinT α] (a : α) : (univ α)[(univ α).idxOf a]? = some a := by
  have l : (univ α).idxOf a < (univ α).length := idx_lt a
  rw [List.getElem?_eq_getElem l, List.getElem_idxOf]
theorem idx_get {α : Type} [FinT α] {i : Nat} {a : α} (h : (univ α)[i]? = some a) : (univ α).idxOf a = i := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 h
  rw [← e]
  exact List.Nodup.idxOf_getElem MM.nodup_univ i l
theorem slot_get (p : Fin (card C * r)) : (univ C)[p.val % card C]? = some (slotOf p).1 := by
  have l : p.val % card C < (univ C).length := Nat.mod_lt _ MM.card_pos
  show _ = some ((univ C).getD _ _)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some]
theorem place_val (v : C × Fin r) : (place v).val = (univ C).idxOf v.1 + card C * v.2 := by
  have a := idx_lt v.1
  have b := Nat.mul_le_mul_left (card C) (Nat.succ_le_of_lt v.2.isLt)
  rw [Nat.mul_succ] at b
  exact Nat.mod_eq_of_lt (by omega)
theorem slot_place (v : C × Fin r) : slotOf (place v) = v := by
  have a := idx_lt v.1
  refine Prod.ext ?_ (Fin.ext ?_)
  · have s := slot_get (place v)
    rw [place_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, get_idx] at s
    exact (Option.some.inj s).symm
  · show (place v).val / card C = v.2
    rw [place_val, Nat.add_mul_div_left _ _ MM.card_pos, Nat.div_eq_of_lt a, Nat.zero_add]
theorem place_slot (p : Fin (card C * r)) : place (slotOf p) = p := Fin.ext (by
  rw [place_val, idx_get (slot_get p)]
  exact Nat.mod_add_div _ _)
theorem slot_inj {p p' : Fin (card C * r)} (h : slotOf p = slotOf p') : p = p' := by rw [← place_slot p, h, place_slot]
theorem live_low {size : C → Nat} {lo : Nat} (hs : ∀ c, lo ≤ size c) {p : Fin (card C * r)} (h : p.val < card C * lo) :
    live size p = true := decide_eq_true (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul h) (hs _))
noncomputable abbrev start (r : Nat) [NeZero r] (C : Type) [FinT C] [Nonempty C] (k : T) : Fin (card C * r) := .ofNat _ ((univ T).idxOf k)
theorem start_val (h : card T ≤ card C * r) (k : T) : (start r C k).val = (univ T).idxOf k :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (idx_lt k) h)

theorem count_fin (n : Nat) (p : Nat → Bool) : (univ (Fin n)).countP (fun x => p x.val) = (List.range n).countP p := by
  have e : (List.finRange n).map Fin.val = List.range n := List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← e, List.countP_map]; rfl
theorem count_ge (n k : Nat) : (List.range n).countP (fun x => decide (k ≤ x)) = n - k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.countP_append, ih]; by_cases h : k ≤ n <;> simp [h] <;> omega
theorem count_lt (n k : Nat) : (List.range n).countP (fun x => decide (x < k)) = min n k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.countP_append, ih]; by_cases h : n < k <;> simp [h] <;> omega
theorem count_or (n j k : Nat) : (List.range n).countP (fun x => decide (x < j ∨ k ≤ x)) ≤ j + (n - k) := by
  have : (List.range n).countP (fun x => decide (x < j ∨ k ≤ x)) ≤ min n j + (n - k) := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.countP_append]; by_cases h : n < j ∨ k ≤ n <;> simp [h] at ih ⊢ <;> omega
  omega
/-- The challenges of the live places. -/
noncomputable def shades (r : Nat) [NeZero r] (size : C → Nat) : List C :=
  ((univ (Fin (card C * r))).filter (live size)).map fun p => (slotOf p).1
theorem shades_count {size : C → Nat} (c : C) (h : size c ≤ r) : (shades r size).count c = size c := by
  have a : (shades r size).count c = MM.cnt fun p : Fin (card C * r) => live size p = true ∧ (slotOf p).1 = c := by
    rw [shades, List.count_eq_countP, List.countP_map, List.countP_filter, MM.cnt_eq_countP]
    exact List.countP_congr fun p _ => by simp [And.comm]
  have b : (MM.cnt fun j : Fin r => j.val < size c) = size c := by
    rw [MM.cnt_eq_countP, count_fin r fun x => decide (x < size c), count_lt, Nat.min_eq_right h]
  rw [a, ← b]
  refine Nat.le_antisymm (MM.cnt_le_of_inj (fun p => (slotOf p).2) (fun p hp => hp.2 ▸ of_decide_eq_true hp.1)
    fun p p' hp hp' e => slot_inj (Prod.ext (hp.2.trans hp'.2.symm) e)) (MM.cnt_le_of_inj (fun j => place (c, j)) (fun j hj => ?_)
    fun j j' _ _ e => congrArg Prod.snd ((slot_place (c, j)).symm.trans ((congrArg slotOf e).trans (slot_place (c, j')))))
  unfold live
  rw [slot_place]
  exact ⟨decide_eq_true hj, rfl⟩
theorem shades_length {size : C → Nat} {lo : Nat} (hs : ∀ c, lo ≤ size c) (hl : lo ≤ r) : card C * lo ≤ (shades r size).length := by
  have a := count_fin (card C * r) fun x => decide (x < card C * lo)
  rw [count_lt, Nat.min_eq_right (Nat.mul_le_mul_left _ hl)] at a
  rw [shades, List.length_map, ← List.countP_eq_length_filter, ← a]
  exact List.countP_mono_left fun p _ h => live_low hs (of_decide_eq_true h)
/-- The places at which the shuffle is read: starts and the band. -/
noncomputable def reads (N lo r : Nat) (C : Type) [FinT C] : List (Fin (card C * r)) :=
  (univ (Fin (card C * r))).filter fun p => decide (p.val < N ∨ card C * lo ≤ p.val)
theorem reads_length (N lo : Nat) : (reads N lo r C).length ≤ N + (card C * r - card C * lo) := by
  rw [reads, ← List.countP_eq_length_filter, count_fin _ fun x => decide (x < N ∨ card C * lo ≤ x)]
  exact count_or ..
theorem lanes {size : C → Nat} {lo : Nat} (hs : ∀ c, lo ≤ size c) (hT : card T ≤ card C * lo) (hl : lo ≤ r) :
    Lanes (live size) (fun p => decide (card C * lo ≤ p.val)) (start (T := T) r C) (reads (card T) lo r C) :=
  have hr := Nat.le_trans hT (Nat.mul_le_mul_left _ hl)
  { dead := fun p h => decide_eq_true (Nat.le_of_not_lt fun z => by rw [live_low hs z] at h; cases h)
    out := fun k => decide_eq_false (by rw [start_val hr]; have := idx_lt k; omega)
    one := fun k k' e => by
      have := congrArg Fin.val e
      rw [start_val hr, start_val hr] at this
      exact Option.some.inj ((get_idx k).symm.trans (this ▸ get_idx k'))
    nodup := MM.nodup_univ.filter _
    starts := fun k => List.mem_filter.2 ⟨MM.mem_univ _, decide_eq_true (.inl (by rw [start_val hr]; exact idx_lt k))⟩
    bands := fun p h => List.mem_filter.2 ⟨MM.mem_univ _, decide_eq_true (.inr (of_decide_eq_true h))⟩ }
end Threshold.Target
