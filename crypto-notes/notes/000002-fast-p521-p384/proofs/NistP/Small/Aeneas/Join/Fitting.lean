import NistP.Small.Aeneas.Join
import NistP.Small.Check.X86
import NistP.Small.Check.A64Whole
/-! # The check that a dump fits the join -/
set_option maxRecDepth 20000
set_option exponentiation.threshold 700
namespace NistP.Small.Aeneas.Join

def state (twelve : Bool) : List ℕ := List.range' 170 40 ++ (List.range (if twelve then 5400 else 7200)).map fun j => 504 + if twelve then j / 3 * 4 + j % 3 else j
def among (twelve : Bool) : Arg → Bool
  | .elem _ l => l.all fun k => 504 ≤ k && k < 7704 && (!twelve || (k - 504) % 4 != 3)
  | .data _ l => l.all fun k => 170 ≤ k && k < 210
  | _ => false
def place (twelve : Bool) : Arg → Arg
  | .elem c l => .elem c (l.map fun k => 40 + if twelve then (k - 504) / 4 * 3 + (k - 504) % 4 else k - 504)
  | .data c l => .data c (l.map (· - 170))
  | a => a

theorem among_moves {t a} (h : among t a) : Prep.moves (state t).toArray a (place t a) := by
  have len : (state t).length = 40 + if t then 5400 else 7200 := by rw [state, List.length_append, List.length_map, List.length_range, List.length_range']
  have both {l : List ℕ} {f : ℕ → ℕ} (h : ∀ k ∈ l, f k < (state t).length ∧ (state t).getD (f k) 0 = k) :
      ((l.map f).all (· < (state t).toArray.size) && (l.map f).map ((state t).toArray.getD · 0) == l) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.forall_mem_map, decide_eq_true_eq, beq_iff_eq, List.map_map]
    exact ⟨fun k hk => (h k hk).1, (List.map_congr_left fun k hk => by simpa using (h k hk).2).trans (List.map_id _)⟩
  cases a <;> simp only [among, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h <;>
    simp only [place, Prep.moves, beq_self_eq_true, Bool.true_and] <;> refine both fun k hk => ?_ <;> have := h k hk
  · rw [len, state, List.getD_append_right _ _ _ _ (by rw [List.length_range']; omega), List.length_range', Nat.add_sub_cancel_left]
    cases t <;> simp only [Bool.false_eq_true, if_true, if_false, Bool.not_true, Bool.false_or, bne_iff_ne] at this ⊢ <;>
      exact ⟨by omega, by rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega), List.getElem_map, List.getElem_range]; omega⟩
  · rw [len, state, List.getD_append _ _ _ _ (by rw [List.length_range']; omega), List.getD_eq_getElem _ _ (by rw [List.length_range']; omega), List.getElem_range']
    omega

def fit (C : Curve) (R : ℕ) (E : Dump) (t : Bool) : Bool := decide (E.Fine C R) && fitting E (state t) &&
  [0, 1, 3].all fun i => (Prep.wants E i).all (among t ·.1) && (E.pieces i).head?.map (·.2) == some [.data 0 (number9 (slot 20))]

theorem fit_placed {C R E t move} (h : fit C R E t) (m : ∀ a, among t a → move a = place t a) : ∀ i ∈ [0, 1, 3], Prep.placed E (state t) move i := fun i hi => by
  simp only [fit, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Prep.placed, Bool.and_eq_true]
  exact ⟨⟨⟨List.all_eq_true.2 fun x hx => m _ ((h.2 i hi).1 x hx) ▸ among_moves ((h.2 i hi).1 x hx), by cases t <;> decide +kernel⟩, by cases t <;> decide +kernel⟩, (h.2 i hi).2⟩

theorem state86 (D : Dump) : X86.state D = state (D.form.unit == 12) := by
  unfold X86.state; rw [bne]; cases D.form.unit == 12 <;> decide +kernel
theorem place86 (D : Dump) (a) : X86.inState D a = place (D.form.unit == 12) a := by cases a <;> simp [X86.inState, place, fieldAt, slot]
theorem state64 : A64.state = state false := by decide +kernel
theorem place64 (a) (h : among false a) : A64.inState a = place false a := by
  cases a <;> simp only [A64.inState, place, among, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  · exact congrArg _ (List.map_congr_left fun k hk => by have := h k hk; simp [fieldAt]; omega)
  · rfl

end NistP.Small.Aeneas.Join
