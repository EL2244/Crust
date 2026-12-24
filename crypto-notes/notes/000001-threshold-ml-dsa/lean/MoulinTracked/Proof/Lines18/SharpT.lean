import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

namespace MoulinTracked.Proof.Lines18.Sharp

def s4 (f : Fin 4 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3

def dec (a : Fin 4 → ℕ) (j : Fin 4) : Fin 4 → ℕ := fun k => if k = j then a k - 1 else a k

def orth (j k l m : Fin 4) : Bool :=
  (j == k && l != m) || (l == m && j != k) || (j == l && k != m) || (k == m && j != l) || (j == m && k != l) ||
    (k == l && j != m)

def T : ℕ → (Fin 4 → ℕ) → (Fin 4 → ℕ) → ℕ
  | 0, _, _ => 1
  | J + 1, a, b => s4 fun j => if a j = 0 then 0 else s4 fun k => if dec a j k = 0 then 0 else
      s4 fun l => if b l = 0 then 0 else s4 fun m => if orth j k l m then 0 else if dec b l m = 0 then 0 else
        a j * dec a j k * (b l * dec b l m) * T J (dec (dec a j) k) (dec (dec b l) m)

lemma T_1111 : T 2 ![1, 1, 1, 1] ![1, 1, 1, 1] = 24 * 8 := by decide +kernel
lemma T_1122 : T 3 ![1, 1, 2, 2] ![1, 1, 2, 2] = 212 * 4 * 48 := by decide +kernel
lemma T_2112 : T 3 ![2, 1, 1, 2] ![2, 1, 1, 2] = 212 * 4 * 48 := by decide +kernel
lemma T_2211 : T 3 ![2, 2, 1, 1] ![2, 2, 1, 1] = 212 * 4 * 48 := by decide +kernel
lemma T_1221 : T 3 ![1, 2, 2, 1] ![1, 2, 2, 1] = 212 * 4 * 48 := by decide +kernel
lemma T_2222 : T 4 ![2, 2, 2, 2] ![2, 2, 2, 2] = 5464 * 16 * 384 := by decide +kernel

end MoulinTracked.Proof.Lines18.Sharp
