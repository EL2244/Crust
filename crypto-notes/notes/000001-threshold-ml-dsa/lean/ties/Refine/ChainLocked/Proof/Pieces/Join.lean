import Refine.ChainLocked.Proof.Base
/-! # Pieces that are whole for one message fill it once, each at its place -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet (max_eq be_length u32_to_be u64_to_be)
open Refine.Freshet.Spec (be numberAt)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps prepare

/-- The bytes in a list of pieces. -/
def sizeOf' (P : List (ℕ × Bytes)) : ℕ := (P.map (·.2.length)).sum
theorem flat_length (P : List (ℕ × Bytes)) : (P.flatMap (·.2)).length = sizeOf' P := by simp [sizeOf', List.length_flatMap]
theorem fill (h : Head) (T : ℕ) (hT : 0 < T) : ∀ (P : List (ℕ × Bytes)) (j : ℕ), Rises P →
    (∀ z ∈ P, Piece.Whole ⟨h, T, z.1, z.2⟩ ∧ 32768 * j ≤ z.1) →
    P.length ≤ (T + 32767) / 32768 - j ∧ sizeOf' P ≤ T - 32768 * j ∧
      (P.length < (T + 32767) / 32768 - j → sizeOf' P < T - 32768 * j) ∧
      (P.length = (T + 32767) / 32768 - j → sizeOf' P = T - 32768 * j ∧
        ∀ z ∈ P, cut (P.flatMap (·.2)) (z.1 - 32768 * j) 32768 = z.2)
  | [], j, _, _ => by simp [sizeOf']; omega
  | z :: Q, j, hr, hw => by
    obtain ⟨above, hQ⟩ := rises_cons.1 hr
    obtain ⟨⟨⟨k, hk⟩, lt, len⟩, lo⟩ := hw z List.mem_cons_self
    dsimp only at hk lt len
    have next : ∀ w ∈ Q, Piece.Whole ⟨h, T, w.1, w.2⟩ ∧ 32768 * (k + 1) ≤ w.1 := fun w hq => by
      obtain ⟨a, -⟩ := hw w (List.mem_cons_of_mem _ hq)
      obtain ⟨i, hi⟩ := a.1
      have : z.1 < w.1 := above w hq
      exact ⟨a, by dsimp only at hi; omega⟩
    obtain ⟨i1, i2, i3, i4⟩ := fill h T hT Q (k + 1) hQ next
    have e : sizeOf' (z :: Q) = z.2.length + sizeOf' Q := by simp [sizeOf']
    rw [e, List.length_cons]
    refine ⟨by omega, by omega, fun c => by omega, fun c => ?_⟩
    obtain rfl : k = j := by omega
    obtain ⟨i5, i6⟩ := i4 (by omega)
    refine ⟨by omega, fun w hw' => ?_⟩
    rw [List.flatMap_cons, Refine.RangeKeys.Spec.cut]
    rcases List.mem_cons.1 hw' with rfl | hq
    · rw [show w.1 - 32768 * k = 0 by omega, List.drop_zero]
      by_cases full : w.2.length = 32768
      · rw [← full, List.take_left]
      · rw [List.eq_nil_of_length_eq_zero (l := Q.flatMap (·.2)) (by rw [flat_length]; omega), List.append_nil,
          List.take_of_length_le (by omega)]
    · have := (next w hq).2
      have := (next w hq).1.2.1
      dsimp only at this
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show w.1 - 32768 * k - z.2.length = w.1 - 32768 * (k + 1) by omega]
      exact i6 w hq
theorem size_put (P : List (ℕ × Bytes)) (hr : Rises P) (a : ℕ) (d : Bytes) : sizeOf' (Maps.put P a d) ≤ sizeOf' P + d.length := by
  have := ((List.filter_sublist (l := P) (p := fun x => key x.1 ≠ key a)).map (·.2.length)).sum_le_sum (by simp)
  have e := hr.drop_eq (key a)
  rw [Maps.drop] at e
  rw [← e] at this
  simp only [sizeOf', Maps.put, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this ⊢
  omega
/-- The pieces of the message of x, with x. -/
def joined (A : Arrivals) (x : Piece) : List (ℕ × Bytes) :=
  Maps.put ((((A (x.head.kind, x.head.about)).filter fun p => p.head = x.head ∧ p.total = x.total).map (·.pieces)).getD []) x.place x.data
theorem joined_good {A : Arrivals} {x : Piece} (hA : ∀ k, ∀ p ∈ A k, Partial.Good p) (hx : x.Whole) :
    Partial.Good ⟨x.head, x.total, joined A x⟩ ∧ sizeOf' (joined A x) ≤ heldBytes A (x.head.kind, x.head.about) + x.data.length := by
  unfold joined heldBytes
  have none : Partial.Good ⟨x.head, x.total, Maps.put [] x.place x.data⟩ ∧ sizeOf' (Maps.put [] x.place x.data) ≤ x.data.length :=
    ⟨⟨rises_nil.put _ _, fun z hz => by rcases mem_put.1 hz with rfl | c; exacts [hx, by simp at c]⟩,
      by simpa [sizeOf'] using size_put [] rises_nil x.place x.data⟩
  cases e : A (x.head.kind, x.head.about) with
  | none => simpa using none
  | some p =>
    obtain ⟨g1, g2⟩ := hA _ p e
    by_cases c : p.head = x.head ∧ p.total = x.total
    · simp only [Option.filter_some, c, and_self, decide_true, if_true, Option.map_some, Option.getD_some]
      refine ⟨⟨g1.put _ _, fun z hz => ?_⟩, by simpa [sizeOf'] using size_put _ g1 x.place x.data⟩
      rcases mem_put.1 hz with rfl | hz
      exacts [hx, c.1 ▸ c.2 ▸ g2 z hz.1]
    · simp only [Option.filter_some, c, decide_false, Bool.false_eq_true, if_false, Option.map_none, Option.getD_none]
      exact ⟨none.1, none.2.trans (Nat.le_add_left ..)⟩
theorem take_eq (A : Arrivals) (x : Piece) : A.take x = if x.total = x.data.length then (some x.data, A) else
    if (joined A x).length = (x.total + 32767) / 32768 then
      (some ((joined A x).flatMap (·.2)), Function.update A (x.head.kind, x.head.about) none)
    else (none, Function.update A (x.head.kind, x.head.about) (some ⟨x.head, x.total, joined A x⟩)) := rfl
theorem whole_pos {x : Piece} (hx : x.Whole) (c : x.total ≠ x.data.length) : 0 < x.total := by
  obtain ⟨-, a, b⟩ := hx; omega

theorem joins' : Joins := by
  intro A x hA hx k
  obtain ⟨good, size⟩ := joined_good hA hx
  rw [take_eq]
  by_cases c : x.total = x.data.length
  · rw [if_pos c]
    obtain ⟨⟨i, hi⟩, a, b⟩ := hx
    have z : x.place = 0 := by omega
    refine ⟨fun y hy => ?_, fun j => ⟨Nat.le_add_right .., fun p hp => ⟨hA j p hp, fun _ n => absurd c n⟩⟩⟩
    obtain rfl : x.data = y := by simpa using hy
    refine ⟨c.symm, by rw [z, Refine.RangeKeys.Spec.cut, List.drop_zero, List.take_of_length_le (by omega)], fun p hp e1 e2 w hw ne => ?_⟩
    obtain ⟨⟨l, hl⟩, a', -⟩ := (hA k p hp).2 w hw
    dsimp only at hl a'
    omega
  rw [if_neg c]
  obtain ⟨f1, f2, f3, f4⟩ := fill x.head x.total (whole_pos hx c) (joined A x) 0 good.1 fun z hz => ⟨good.2 z hz, by omega⟩
  simp only [Nat.mul_zero, Nat.sub_zero] at f1 f2 f3 f4
  have other : ∀ (v : Option Partial) j, j ≠ k → heldBytes (Function.update A k v) j = heldBytes A j := fun v j n => by
    simp [heldBytes, Function.update_of_ne n]
  split
  · obtain ⟨f5, f6⟩ := f4 ‹_›
    refine ⟨fun y hy => ?_, fun j => ?_⟩
    · obtain rfl : (joined A x).flatMap (·.2) = y := by simpa using hy
      refine ⟨by rw [flat_length, f5], f6 (x.place, x.data) (mem_put.2 (.inl rfl)), fun p hp e1 e2 w hw ne => f6 w ?_⟩
      have hp : A (x.head.kind, x.head.about) = some p := hp
      exact mem_put.2 (.inr ⟨by simpa [hp, e1, e2, Option.filter_some] using hw, ne⟩)
    · by_cases e : j = k
      · subst e; simp [heldBytes, k]
      · exact ⟨by rw [other _ j e]; omega, fun p hp => ⟨hA j p ((Function.update_of_ne e _ A).symm.trans hp), fun n => absurd n e⟩⟩
  · refine ⟨fun y hy => by simp at hy, fun j => ?_⟩
    by_cases e : j = k
    · subst e
      have h1 : heldBytes (Function.update A k (some ⟨x.head, x.total, joined A x⟩)) k = sizeOf' (joined A x) := by
        simp [heldBytes, sizeOf']
      refine ⟨by rw [h1, if_pos rfl]; exact size, fun p hp => ?_⟩
      obtain rfl : (⟨x.head, x.total, joined A x⟩ : Partial) = p := by simpa [k] using hp
      exact ⟨good, fun _ _ => by rw [h1]; exact f3 (by omega)⟩
    · exact ⟨by rw [other _ j e]; omega, fun p hp => ⟨hA j p ((Function.update_of_ne e _ A).symm.trans hp), fun n => absurd n e⟩⟩

end Refine.ChainLocked
