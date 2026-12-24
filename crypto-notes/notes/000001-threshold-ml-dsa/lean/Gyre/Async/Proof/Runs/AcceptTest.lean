import Gyre.Async.Proof.Runs.AcceptPrep
open Common

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Arith Finset Gyre.Async.JoinAccept

theorem numF_cast (i len : ℕ) : numF i len = (numN i len : Fq) := by
  simp only [numF, numN, bitF, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, nsmul_eq_mul, Nat.cast_ofNat]

theorem app_zero (v : Vec 5 Fq) : Arith.Mat.app (0 : Arith.Mat) v = 0 := by
  funext c; simp [Arith.Mat.app, Arith.ringMul]

end JoinRun
end Gyre.Async
