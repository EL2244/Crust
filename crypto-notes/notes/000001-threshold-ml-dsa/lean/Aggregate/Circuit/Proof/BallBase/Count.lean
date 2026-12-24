import Aggregate.Circuit.Proof.BallBase.Arith
import Aggregate.Circuit.Proof.BallBase.Val

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

theorem foldl_append_flatMap {α β : Type} (f : α → List β) :
    ∀ (l : List α) (acc : List β), l.foldl (fun acc a => acc ++ f a) acc = acc ++ l.flatMap f
  | [], acc => by simp
  | a :: l, acc => by simp [foldl_append_flatMap f l, List.append_assoc]

theorem c3f_bit {p : ℕ} (hp : p < 64) : (0x3f#64 * B0).getLsbD p = decide (p % 8 < 6) := by
  interval_cases p <;> simp [B0]

theorem c7f_bit {p : ℕ} (hp : p < 64) : (0x7f#64 * B0).getLsbD p = decide (p % 8 < 7) := by
  interval_cases p <;> simp [B0]

theorem carry_step (s a c c' : Bool) (h : ((s ^^ c') && (a ^^ c')) = (c ^^ c')) :
    c = ((s && a) || ((s ^^ a) && c')) := by
  revert h; cases s <;> cases a <;> cases c <;> cases c' <;> decide

theorem carry_of_rows (s a c : ℕ → Bool)
    (h : ∀ i < 8, ((s i ^^ (if i = 0 then false else c (i - 1))) && (a i ^^ (if i = 0 then false else c (i - 1)))) =
      (c i ^^ (if i = 0 then false else c (i - 1)))) :
    ∀ i < 8, c i = Arith.carry (bval s 8) (bval a 8) i := by
  intro i hi
  induction i with
  | zero =>
    have := h 0 (by omega)
    simp only [if_true, Bool.xor_false] at this
    rw [Arith.carry, testBit_bval, testBit_bval, ← this]; simp
  | succ i ih =>
    have := h (i + 1) hi
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
    rw [carry_step _ _ _ _ this, ih (by omega), Arith.carry, testBit_bval, testBit_bval]
    simp [hi]

theorem bval_mod64 (f : ℕ → Bool) (h7 : f 7 = false) :
    bval (fun i => decide (i < 6) && f i) 8 = bval f 7 % 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bval, show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.testBit_mod_two_pow, testBit_bval]
  by_cases hj : j < 6
  · simp [hj, show j < 8 by omega, show j < 7 by omega]
  · simp [hj]

theorem bval_subVal (d : ℕ) (acc : Bool) (f : ℕ → Bool) (hf : ∀ i < 7, f i = (d.testBit i ^^ Arith.borrow d acc i)) :
    bval f 7 = Arith.subVal d acc := by
  unfold bval Arith.subVal
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [hf i i.isLt]

theorem bval48 : bval (fun i => (48#64).getLsbD i) 7 = 48 := by
  simp [bval, Finset.sum_range_succ]

def stepF (d b : ℕ) : ℕ := if b + d % 64 < 256 ∧ d < 64 then (d + 127) % 128 else d

def cnt (n : ℕ) : ℕ := if n < 49 then 48 - n else 127

theorem nacc_succ (s : ℕ → ℕ) (k : ℕ) :
    nacc s (k + 1) = nacc s k + if nacc s k < 49 ∧ s k ≤ 207 + nacc s k then 1 else 0 := rfl

theorem nacc_le (s : ℕ → ℕ) : ∀ k, nacc s k ≤ 49
  | 0 => by simp [nacc]
  | k + 1 => by
      have := nacc_le s k
      rw [nacc_succ]; split_ifs with h <;> omega

end Aggregate.Circuit.Rounds.Circ
