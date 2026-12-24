import Gyre.Async.Proof.Arith.Carry
import Gyre.Async.Proof.Circuit.Plan
open Gyre.Async.Arith Common

noncomputable section
namespace Gyre.Async.Circuit
open Classical Finset

namespace CarrySign

def sgn (u s : ℕ) : ℤ :=
  let x (i : ℕ) : ℤ := (u / 2 ^ i % 2 : ℕ)
  let y (i : ℕ) : ℤ := (s / 2 ^ i % 2 : ℕ)
  let p (i : ℕ) : ℤ := x i + y i - 2 * (x i * y i)
  y 3 - x 3 + (1 - p 3) * (y 2 - x 2 + (1 - p 2) * (y 1 - x 1 + (1 - p 1) * (y 0 - x 0)))

theorem table : ∀ u < 16, ∀ s < 16, ∀ w : ℕ, w < 2 →
    8 * (sgn u s * sgn u s + sgn u s) + 16 * ((1 - sgn u s * sgn u s) * (1 - (w : ℤ))) =
      16 * (Carry.last u s w : ℤ) := by
  decide +kernel

theorem sgn_mod (u r : ℕ) : sgn u (r % 16) = sgn u r := by
  simp only [sgn]
  rw [show r % 16 / 2 ^ 3 % 2 = r / 2 ^ 3 % 2 by omega, show r % 16 / 2 ^ 2 % 2 = r / 2 ^ 2 % 2 by omega,
    show r % 16 / 2 ^ 1 % 2 = r / 2 ^ 1 % 2 by omega, show r % 16 / 2 ^ 0 % 2 = r / 2 ^ 0 % 2 by omega]

theorem sgn_last {u w : ℕ} (r : ℕ) (hu : u < 16) (hw : w < 2) :
    8 * ((sgn u r : Fq) * sgn u r + sgn u r) + 16 * ((1 - (sgn u r : Fq) * sgn u r) * (1 - (w : Fq))) =
      16 * (Carry.last u r w : Fq) := by
  have h := table u hu (r % 16) (Nat.mod_lt _ (by norm_num)) w hw
  rw [sgn_mod, Carry.last_mod] at h
  have h' := congrArg (Int.cast : ℤ → Fq) h
  push_cast at h'
  exact h'

def s3 (ub b : ℕ → Vec 6 Fq) : Vec 6 Fq :=
  let p (i : ℕ) := ub i + b i - 2 • (ub i * b i)
  b 3 - ub 3 + (1 - p 3) * (b 2 - ub 2 + (1 - p 2) * (b 1 - ub 1 + (1 - p 1) * (b 0 - ub 0)))

theorem s3_bits (u R : Fin (6 * 256) → ℕ) (c : Fin (6 * 256)) :
    s3 (fun i c => ((u c / 2 ^ i % 2 : ℕ) : Fq)) (fun i c => ((R c / 2 ^ i % 2 : ℕ) : Fq)) c = sgn (u c) (R c) := by
  simp only [s3, sgn, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, nsmul_eq_mul,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_natCast,
    Int.cast_ofNat, Nat.cast_ofNat]

theorem rounded_eq (d u r4 : Vec 6 Fq) (ub b : ℕ → Vec 6 Fq) :
    rounded d u r4 ub b = u - r4 + chained d b 7 + 8 • (s3 ub b * s3 ub b + s3 ub b) +
      16 • ((1 - s3 ub b * s3 ub b) * (1 - chained d b 7)) := by
  let g := digit d b (fun j => b (2 * j + 10) * b (2 * j + 9)) (· < ·)
  let e := digit d b (fun j => b (2 * j + 10) * b (2 * j + 9)) (· = ·)
  have hs (j : ℕ) : chained d b (j + 1) = g j + e j * chained d b j := rfl
  have h7 : chained d b 7 = g 6 + e 6 * g 5 + e 6 * e 5 *
      (g 4 + e 4 * g 3 + e 4 * e 3 * (g 2 + e 2 * (g 1 + e 1 * (g 0 + e 0 * chained d b 0)))) := by
    rw [hs 6, hs 5, hs 4, hs 3, hs 2, hs 1, hs 0]
    ring
  rw [h7]
  rfl

end CarrySign

end Gyre.Async.Circuit
