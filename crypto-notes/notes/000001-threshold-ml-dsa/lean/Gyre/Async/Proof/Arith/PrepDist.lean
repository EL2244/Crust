import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Arith.Plan
open Common

noncomputable section
namespace Gyre.Async.Arith.Prepare
open Classical Finset

variable {A : Mat}

attribute [local irreducible] Coin.unif passing

theorem app_sub (A : Mat) (v w : Vec 5 Fq) : A.app (v - w) = A.app v - A.app w := by
  funext c
  simp only [Mat.app, ringMul, Pi.sub_apply, smul_sub, sum_sub_distrib]

theorem bit_eq {n : ℕ} (a : Fin n → Fq) (j : ℕ) :
    (2 : Fq)⁻¹ • (1 + (root (nth (a * a) j))⁻¹ • nth a j) = bitOf (nth a j) := by
  have e : nth (a * a) j = nth a j * nth a j := by
    unfold nth
    split
    · rfl
    · rw [mul_zero]
  rw [e]
  rfl

end Gyre.Async.Arith.Prepare
