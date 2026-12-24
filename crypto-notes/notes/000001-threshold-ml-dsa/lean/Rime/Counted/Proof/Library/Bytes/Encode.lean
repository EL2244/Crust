import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Counted.Proof.Library.Bytes.Base
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.Counted.Library.Named.Byte
open Classical Rime.Counted.Library.Named

theorem le_succ (n x : ℕ) : le (n + 1) x = Fin.ofNat 256 x :: le n (x / 256) := by
  unfold le
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ => ?_
    simp [Function.comp, pow_succ', Nat.div_div_eq_div_mul]

theorem integer_le (n x : ℕ) : integer (le n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [le, integer, Nat.mod_one]
  | succ n ih =>
    rw [le_succ]
    simp only [integer, List.foldr_cons] at ih ⊢
    rw [ih, pow_succ', Nat.mod_mul]
    simp

end Rime.Counted.Library.Named.Byte
