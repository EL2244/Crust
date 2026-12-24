-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatNarrow`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatTask
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {v w : Val} {a b m m' m'' n s β β' π : ℕ}

theorem tags : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 ∧
    Nat.size 7 = 3 ∧ Nat.size 8 = 4 ∧ Nat.size 9 = 4 ∧ Nat.size 10 = 4 ∧ Nat.size 11 = 4 ∧ Nat.size 12 = 4 ∧ Nat.size 13 = 4 ∧
    Nat.size 14 = 4 ∧ Nat.size 15 = 4 ∧ Nat.size 16 = 5 ∧ Nat.size 17 = 5 ∧ Nat.size 18 = 5 ∧ Nat.size 19 = 5 ∧ Nat.size 20 = 5 ∧
    Nat.size 21 = 5 ∧ Nat.size 22 = 5 ∧ Nat.size 23 = 5 ∧ Nat.size 24 = 5 ∧ Nat.size 25 = 5 ∧ Nat.size 26 = 5 ∧ Nat.size 27 = 5 ∧
    Nat.size 28 = 5 ∧ Nat.size 29 = 5 ∧ Nat.size 30 = 5 := by decide +kernel
theorem size_cons (x : Val) (l : List Val) : (tuple (x :: l)).size = x.size + (tuple l).size + 1 := rfl
theorem size_end : (tuple []).size = 1 := rfl
theorem size_tagged {t : ℕ} (h : w.fst = num t) (e : t ≠ 0 ∨ w.snd ≠ num 0) (e' : t < 2 ^ 5) (g : w.snd.size ≤ b) : w.size ≤ b + 7 := by
  have := Nat.size_le.2 e'
  rw [size_split (e.imp_left fun u => by rw [h]; simpa using u), h, size_num]; omega

instance : Narrow' thin 7 := ⟨fun _ _ ⟨f, _, h, _, e⟩ => e ▸ size_le_of_lt (d := 6) (x := f) (by omega)⟩
end MoulinHelped.Adaptive.Code
