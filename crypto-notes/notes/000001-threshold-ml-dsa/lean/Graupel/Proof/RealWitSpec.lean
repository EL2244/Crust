import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
noncomputable section
namespace Graupel.Proof.Actual.Wit
open Classical Finset Function
open Graupel (chance)
open Graupel.Proof.Sign (Engine)
open Graupel (Streams)
open Graupel.Proof.Up (Keys)
open Graupel (RQ)

theorem cut_near (k m : ℕ) (x : ZQ) : |((x.val * (m * 2 ^ k) / Q : ℕ) : ℤ) - 2 ^ k * (m * (x.val / realQ))| ≤ 2 := by
  have e : 2 ^ k * (m * (x.val / realQ)) = ((x.val * (m * 2 ^ k) : ℕ) : ℝ) / (Q : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show realQ = (Q : ℕ) by norm_num [realQ, Graupel.Q, primes, Fin.prod_univ_succ]]; ring
  rw [e, ← Nat.floor_div_eq_div (K := ℝ), Int.cast_natCast, abs_sub_comm]
  exact (Nat.abs_sub_floor_le (by positivity)).trans one_le_two

end Graupel.Proof.Actual.Wit
