import Gyre.Async.Proof.Signing.SignsDef
open Common
noncomputable section
namespace Gyre.Async.Base.Wit
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical

variable (W : ℕ → Fq)

theorem row_sum (r g : ℕ) (hg : g < 3) : ([1, 2, 3, 4].map fun i : ℕ => (i : Fq) ^ g * row W i r).sum = W (3 * r + g) := by
  have h2 : (2 : Fq)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by decide)
  interval_cases g <;> simp [row]
  · linear_combination (4 * W (3 * r) - 4 * W (3 * r + 1) + W (3 * r + 2)) * h2
  · linear_combination (6 * W (3 * r) - 7 * W (3 * r + 1) + 2 * W (3 * r + 2)) * h2
  · linear_combination (12 * W (3 * r) - 16 * W (3 * r + 1) + 5 * W (3 * r + 2)) * h2

end Gyre.Async.Base.Wit
