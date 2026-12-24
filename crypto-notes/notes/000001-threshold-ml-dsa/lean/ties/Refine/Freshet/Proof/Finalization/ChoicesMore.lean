import Refine.Freshet.Proof.Base
/-! # The order of the choices -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers shuffled blend inner subVals)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}

theorem choices_mem {g a m : ℕ} {c : List ℕ} (h : c ∈ choices g a m) :
    c.length = g ∧ c.Pairwise (· < ·) ∧ ∀ j ∈ c, a ≤ j ∧ j < m := by
  induction g generalizing a c with
  | zero => obtain rfl : c = [] := by simpa [choices] using h
            simp
  | succ g ih =>
    simp only [choices, List.mem_flatMap, List.mem_map, List.mem_range'_1] at h
    obtain ⟨b, ⟨b1, b2⟩, l, hl, rfl⟩ := h
    obtain ⟨l1, l2, l3⟩ := ih hl
    refine ⟨by simp [l1], List.pairwise_cons.2 ⟨fun j hj => (l3 j hj).1, l2⟩, fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · have := l3 j hj; omega
theorem choices_step {g a m : ℕ} (h : a < m) :
    choices (g + 1) a m = (choices g (a + 1) m).map (a :: ·) ++ choices (g + 1) (a + 1) m := by
  rw [choices, choices, show m - a = m - (a + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]
theorem choices_end {g a m : ℕ} (h : m ≤ a) : choices (g + 1) a m = [] := by
  rw [choices, show m - a = 0 by omega]; rfl
theorem choices_length (g a m : ℕ) : (choices g a m).length ≤ m ^ g := by
  induction g generalizing a with
  | zero => simp [choices]
  | succ g ih =>
    have : ∀ d a, m - a = d → (choices (g + 1) a m).length ≤ d * m ^ g := by
      intro d
      induction d with
      | zero => intro a h; rw [choices_end (by omega)]; simp
      | succ d hd =>
        intro a h
        have h1 := hd (a + 1) (by omega)
        have h2 := ih (a + 1)
        rw [choices_step (by omega), List.length_append, List.length_map, Nat.succ_mul]
        omega
    exact (this _ a rfl).trans (by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
theorem choices_none {g a m : ℕ} (h : m < a + g + 1) : choices (g + 1) a m = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
  induction g generalizing a c with
  | zero => rw [choices_end (by omega)] at hc; simp at hc
  | succ g ih =>
    simp only [choices.eq_2 a m (g + 1), List.mem_flatMap, List.mem_map, List.mem_range'_1] at hc
    obtain ⟨b, ⟨b1, b2⟩, l, hl, rfl⟩ := hc
    exact ih (by omega) l hl

/-- The choice after l among those below m, if there is one. -/
def after (m : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | c :: l => match after m l with
    | some l' => some (c :: l')
    | none => if c + l.length + 1 = m then none else some (List.range' (c + 1) (l.length + 1))
/-- The list holds c and all choices after it, in order. -/
inductive Walk (m : ℕ) : List ℕ → List (List ℕ) → Prop
  | last {c} : after m c = none → Walk m c [c]
  | more {c c' L} : after m c = some c' → Walk m c' L → Walk m c (c :: L)
theorem after_length {m : ℕ} {l l' : List ℕ} (h : after m l = some l') : l'.length = l.length := by
  induction l generalizing l' with
  | nil => simp [after] at h
  | cons c l ih =>
    rw [after] at h
    split at h
    · rename_i e; rw [← Option.some.inj h]; simp [ih e]
    · split at h
      · simp at h
      · rw [← Option.some.inj h]; simp
theorem Walk.head {m : ℕ} {c : List ℕ} {L : List (List ℕ)} (h : Walk m c L) : c ∈ L := by cases h <;> simp
theorem Walk.cons {m a : ℕ} {c : List ℕ} {L R : List (List ℕ)} (h : Walk m c L)
    (hR : if a + c.length + 1 = m then R = [] else Walk m (List.range' (a + 1) (c.length + 1)) R) :
    Walk m (a :: c) (L.map (a :: ·) ++ R) := by
  induction h with
  | last e =>
    split at hR
    · subst hR; exact .last (by rw [after, e]; exact if_pos ‹_›)
    · exact .more (by rw [after, e]; exact if_neg ‹_›) hR
  | more e _ ih => exact .more (by rw [after, e]) (ih (by rwa [after_length e]))
theorem walk_choices {g a m : ℕ} (h : a + g ≤ m) : Walk m (List.range' a g) (choices g a m) := by
  induction g generalizing a with
  | zero => exact .last rfl
  | succ g ih =>
    have : ∀ d a, m = a + g + 1 + d → Walk m (List.range' a (g + 1)) (choices (g + 1) a m) := by
      intro d
      induction d with
      | zero =>
        intro a e
        rw [choices_step (by omega), List.range'_succ]
        exact (ih (by omega)).cons (by rw [if_pos (by simp; omega)]; exact choices_none (by omega))
      | succ d hd =>
        intro a e
        rw [choices_step (by omega), List.range'_succ]
        exact (ih (by omega)).cons (by rw [if_neg (by simp; omega), List.length_range']; exact hd _ (by omega))
    exact this (m - (a + g + 1)) a (by omega)
theorem choices_pos {g a m : ℕ} (h : a + g ≤ m) : 0 < (choices g a m).length :=
  List.length_pos_of_mem (walk_choices h).head
/-- The next choice, from the last place k - 1 that is not at its top. -/
theorem after_eq {m : ℕ} (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) (top : ∀ j, k ≤ j → j < l.length → l[j]! + l.length = m + j)
    (low : k ≠ 0 → l[k - 1]! + l.length ≠ m + (k - 1)) : after m l =
      if k = 0 then none else some (l.take (k - 1) ++ List.range' (l[k - 1]! + 1) (l.length - k + 1)) := by
  induction l generalizing k with
  | nil => rw [if_pos (by simpa using hk)]; rfl
  | cons c l ih =>
    have tail (k' : ℕ) (h : k ≤ k' + 1) : ∀ j, k' ≤ j → j < l.length → l[j]! + l.length = m + j := fun j h1 h2 => by
      have := top (j + 1) (by omega) (by simp; omega)
      simp only [List.getElem!_cons_succ, List.length_cons] at this
      omega
    rw [after]
    match k with
    | 0 =>
      have := top 0 le_rfl (by simp)
      rw [ih 0 (by omega) (tail 0 (by omega)) (by simp), if_pos rfl, if_pos rfl]
      exact if_pos (by simp at this; omega)
    | 1 =>
      have : ¬ c + l.length + 1 = m := low one_ne_zero
      rw [ih 0 (by omega) (tail 0 (by omega)) (by simp), if_pos rfl, if_neg one_ne_zero]
      simp [this]
    | k + 2 =>
      have : l[k]! + (l.length + 1) ≠ m + (k + 1) := low (Nat.succ_ne_zero _)
      rw [List.length_cons] at hk
      rw [ih (k + 1) (by omega) (tail _ le_rfl) (fun _ => by simp only [Nat.add_sub_cancel]; omega),
        if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _)]
      simp

end Refine.Freshet
