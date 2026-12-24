import MoulinTracked.Proof.Lines18.SharpT

namespace MoulinTracked.Proof.Lines18.Tight

open MoulinTracked.Proof.Lines18.Sharp

def wt (j k l m : Fin 4) : ℕ :=
  if orth j k l m then 0 else if j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m then 1643 else 670400

def Th : ℕ → (Fin 4 → ℕ) → (Fin 4 → ℕ) → ℕ
  | 0, _, _ => 1
  | J + 1, a, b => s4 fun j => if a j = 0 then 0 else s4 fun k => if dec a j k = 0 then 0 else
      s4 fun l => if b l = 0 then 0 else s4 fun m => if orth j k l m then 0 else if dec b l m = 0 then 0 else
        wt j k l m * (a j * dec a j k * (b l * dec b l m) * Th J (dec (dec a j) k) (dec (dec b l) m))

lemma Th_1111 : 1000 * Th 2 ![1, 1, 1, 1] ![1, 1, 1, 1] ≤ 12001 * 8 * 670400 ^ 2 := by decide +kernel
lemma Th_1122 : 100 * Th 3 ![1, 1, 2, 2] ![1, 1, 2, 2] ≤ 10001 * 4 * 48 * 670400 ^ 3 := by decide +kernel
lemma Th_2112 : 100 * Th 3 ![2, 1, 1, 2] ![2, 1, 1, 2] ≤ 10001 * 4 * 48 * 670400 ^ 3 := by decide +kernel
lemma Th_2211 : 100 * Th 3 ![2, 2, 1, 1] ![2, 2, 1, 1] ≤ 10001 * 4 * 48 * 670400 ^ 3 := by decide +kernel
lemma Th_1221 : 100 * Th 3 ![1, 2, 2, 1] ![1, 2, 2, 1] ≤ 10001 * 4 * 48 * 670400 ^ 3 := by decide +kernel
lemma Th_2222 : 10 * Th 4 ![2, 2, 2, 2] ![2, 2, 2, 2] ≤ 13361 * 16 * 384 * 670400 ^ 4 := by decide +kernel

end MoulinTracked.Proof.Lines18.Tight
