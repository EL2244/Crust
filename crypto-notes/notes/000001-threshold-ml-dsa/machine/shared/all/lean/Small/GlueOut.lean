import Small.GlueOutB
/-! The end of the entry. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {c : Call} {m0 : Array Nat} {m : State}
theorem eat_chain {p : Pat} {pc pc' : Nat} {L L' : Ops} (e : p.eat pc L = some (pc', L')) (h : Chain c m0 pc L) : Chain c m0 pc' L' := by
  unfold Pat.eat at e
  split at e
  · split at e <;> cases e; exact h.2
  · split at e <;> cases e; exact h.2
  · split at e <;> cases e; exact h.2.2.2.2.2.2
  · split at e <;> cases e; exact h.2.2.2
  · split at e <;> cases e; exact h.2.2.2.2
  · cases e
theorem eats_chain {ps : List Pat} {pc pc' : Nat} {L L' : Ops} (e : eats ps pc L = some (pc', L')) (h : Chain c m0 pc L) :
    Chain c m0 pc' L' := by
  induction ps generalizing pc L with
  | nil => cases e; exact h
  | cons p ps ih =>
    rw [eats] at e
    split at e
    · rename_i k; rw [force_eq] at e; exact ih e (eat_chain k h)
    · cases e
theorem pops_fst (T : Target) (rs : List Nat) (sp : Nat) : (pops T rs sp).map (·.1) = rs.map fun r => .op (.pop T.sp (pace T) r) := by
  induction rs generalizing sp with
  | nil => rfl
  | cons r rs ih => simp only [pops, List.map_cons, ih]
theorem back_fst (T : Target) (sp : Nat) : (back T sp).1 = .op (.ret (if T.pushes then some T.sp else none)) := by
  unfold back; split <;> rfl
theorem costs_le (ps : List (Pat × List Nat)) : costs ps ≤ 2 ^ 67 * ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have : p.1.cost ≤ 2 ^ 67 := by cases p.1 <;> simp only [Pat.cost] <;> omega
    simp only [costs, List.map_cons, List.sum_cons, List.length_cons] at *
    omega
theorem bytes_zero {a n : Nat} (h : Blank m a n) : bytes m.mem a n = .replicate n 0 :=
  List.eq_replicate_iff.2 ⟨length_bytes', fun b hb => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
    rw [h _ (by omega) (by have := List.mem_range.1 hk; omega)]⟩
theorem regs_list (h : m.r.size = 64) : m.r.toList = (List.range 64).map m.reg :=
  List.ext_getElem (by simp [h]) fun i a _ => by
    have : i < m.r.size := by simpa using a
    simp [State.reg, rd, this]

theorem flat_le {α : Type} (f : α → List Nat) (hf : ∀ x, (f x).length ≤ 2) (z : List α) : (z.flatMap f).length ≤ 2 * z.length := by
  induction z with
  | nil => exact Nat.le_refl _
  | cons x z ih => have := hf x; rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

end Small
