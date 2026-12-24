import CallerProg.BaseSpec
import CallerProg.Text
/-! Lemmas on bits, guards and numbers. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller

theorem band {p q : Prop} [Decidable p] [Decidable q] [Decidable (p ∧ q)] : bit p &&& bit q = bit (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [bit, *]
theorem bcongr {p q : Prop} {i : Decidable p} {j : Decidable q} (h : p ↔ q) : @bit p i = @bit q j := bit_congr h
theorem bnot {p : Prop} [Decidable p] [Decidable ¬p] : bit p ^^^ 1 = bit ¬p := by by_cases p <;> simp [bit, *]
theorem guard_bind {α : Type} {p q : Prop} {i : Decidable p} [Decidable q] {a : α} (h : p ↔ q) :
    (@guard Option _ p i).bind (fun _ => pure a) = if q then some a else none := by
  by_cases k : q
  · rw [guard_pos (h.2 k), if_pos k]; rfl
  · rw [guard_neg fun y => k (h.1 y), if_neg k]; rfl
theorem num_iff {a : Vec} {d : Nat} (ha : a.size = 8) (ba : Bnd a 256) (hd : d < 2 ^ 64) : num a.toList = d ↔ a.toList = le 8 d :=
  ⟨fun e => by rw [← e, ← ha, ← length_toList', le_num fun x m => ba.mem m], fun e => by rw [e, num_le hd]⟩
theorem opened_cases (m : Option Bytes) (n : Nat) (f : Bytes) : opened m n f = some (f.take n) ∨ opened m n f = none := by
  unfold opened; split <;> simp
theorem bind_none {α β γ : Type} {o : Option α} {f : α → Option β} {g : α → β → Option γ} (h : o.bind f = none) :
    (o.bind fun a => (f a).bind (g a)) = none := by
  cases o with
  | none => rfl
  | some a => rw [Option.bind_some] at h ⊢; rw [h]; rfl
end Threshold.CCode
