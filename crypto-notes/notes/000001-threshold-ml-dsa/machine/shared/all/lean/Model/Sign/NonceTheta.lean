import Model.Sign.NonceBlock
set_option linter.unusedSectionVars false
namespace Sig.Nonce
open Lean.Grind Real Exp NP
open Noise (mul_le_mul4 mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

def xA (x : Nat → Int) (i j : Nat) : NP Int := ofCoeffs (fun n => x (2816 * i + 256 * j + n))

theorem reindex {R : Type} [CommRing R] (f : Nat → R) :
    sumTo 11264 f = sumTo 4 (fun i => sumTo 11 (fun j => sumTo 256 (fun n => f (2816 * i + 256 * j + n)))) := by
  rw [show 11264 = 4 * 2816 from rfl, sumTo_mul_index]
  apply sumTo_congr; intro i _
  rw [show 2816 = 11 * 256 from rfl, sumTo_mul_index]
  exact sumTo_congr (fun j _ => sumTo_congr (fun n _ => by congr 1; omega))

section
variable (g : Nat → Int) (c : Nat → NP Int) (s : Nat → NP Int)

noncomputable def θ (x : Nat → Int) (i : Nat) : ℝ := ofRat (theta g (c i) (xA x i) s)
noncomputable def β (i : Nat) : ℝ := ((ipv (nu g (c i) s) (nu g (c i) s) : Int) : ℝ) / (2 * 472433829120)

noncomputable def aOf (t : Nat → ℝ) (k : Nat) : ℝ :=
  -(t (k / 2816)) / 472433829120 * (((nu g (c (k / 2816)) s (k % 2816 / 256)).coeff (k % 256) : Int) : ℝ)

theorem aOf_at (t : Nat → ℝ) {i j n : Nat} (hj : j < 11) (hn : n < 256) :
    aOf g c s t (2816 * i + 256 * j + n) = -(t i) / 472433829120 * (((nu g (c i) s j).coeff n : Int) : ℝ) := by
  rw [aOf, show (2816 * i + 256 * j + n) / 2816 = i by omega, show (2816 * i + 256 * j + n) % 2816 / 256 = j by omega,
    show (2816 * i + 256 * j + n) % 256 = n by omega]

theorem cast_ipv (x y : Nat → NP Int) : ((ipv x y : Int) : ℝ)
    = sumTo 11 (fun j => sumTo 256 (fun n => (((x j).coeff n : Int) : ℝ) * (((y j).coeff n : Int) : ℝ))) := by
  rw [ipv, intCast_sumTo]
  exact sumTo_congr (fun j _ => by rw [ip, intCast_sumTo]; exact sumTo_congr (fun n _ => Ring.intCast_mul _ _))

theorem sum_theta (t : Nat → ℝ) (x : Nat → Int) :
    sumTo 4 (fun i => t i * θ g c s x i) = lin 11264 (aOf g c s t) x + -sumTo 4 (fun i => t i * β g c s i) := by
  rw [lin, reindex, ← sumTo_neg, ← sumTo_add]
  apply sumTo_congr; intro i _
  have e : sumTo 11 (fun j => sumTo 256 (fun n => aOf g c s t (2816 * i + 256 * j + n) * (x (2816 * i + 256 * j + n) : ℝ)))
      = -(t i) / 472433829120 * ((ipv (xA x i) (nu g (c i) s) : Int) : ℝ) := by
    rw [cast_ipv, ← sumTo_mul_left]
    apply sumTo_congr; intro j hj
    rw [← sumTo_mul_left]
    exact sumTo_congr (fun n hn => by rw [aOf_at g c s t hj hn, xA, coeff_ofCoeffs _ hn]; grind)
  rw [e, θ, RealForm.theta_eq, sixSigmaTheta, β, Ring.intCast_mul, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_neg,
    Ring.intCast_ofNat, Ring.intCast_ofNat]
  grind

theorem UOf_aOf (t : Nat → ℝ) : UOf (aOf g c s t) = sumTo 4 (fun i => t i * t i * β g c s i) := by
  rw [UOf, reindex, ← sumTo_mul_left]
  apply sumTo_congr; intro i _
  have e : sumTo 11 (fun j => sumTo 256 (fun n => aOf g c s t (2816 * i + 256 * j + n) * aOf g c s t (2816 * i + 256 * j + n)))
      = -(t i) / 472433829120 * (-(t i) / 472433829120) * ((ipv (nu g (c i) s) (nu g (c i) s) : Int) : ℝ) := by
    rw [cast_ipv, ← sumTo_mul_left]
    apply sumTo_congr; intro j hj
    rw [← sumTo_mul_left]
    exact sumTo_congr (fun n hn => by rw [aOf_at g c s t hj hn]; grind)
  rw [e, β]; grind

theorem theta_mgf_eq (t : Nat → ℝ) : blockR (fun x => exp (sumTo 4 (fun i => t i * θ g c s x i)))
    = exp (-sumTo 4 (fun i => t i * β g c s i)) * blockR (fun x => exp (lin 11264 (aOf g c s t) x)) := by
  rw [← mean_block.smul]
  congr 1; funext x
  rw [sum_theta, exp_add, CommSemiring.mul_comm]

variable (h : MgfFacts)
include h

theorem theta_mgf_le (t : Nat → ℝ) : blockR (fun x => exp (sumTo 4 (fun i => t i * θ g c s x i)))
    ≤ exp (sumTo 4 (fun i => (κ * (t i * t i) - t i) * β g c s i)) := by
  have a := mul_le_left (Std.le_of_lt (exp_pos (-sumTo 4 (fun i => t i * β g c s i)))) (block_mgf_le h (aOf g c s t))
  rw [← exp_add, UOf_aOf, ← sumTo_mul_left, ← sumTo_neg, ← sumTo_add] at a
  rw [theta_mgf_eq, ← sumTo_neg, sumTo_congr (f := fun i => (κ * (t i * t i) - t i) * β g c s i)
    (g := fun i => -(t i * β g c s i) + κ * (t i * t i * β g c s i)) (fun i _ => by grind)]
  exact a

end

theorem exp_half : exp (-(69316 / 100000)) ≤ 1 / 2 := by
  have a := (exp_neg_taylor (x := 69316 / 100000) (by grind) (by grind) 5).2
  have e := ofRat_S (-(69316 / 100000)) 11
  rw [ofRat_neg, ofRat_div] at e
  have b : ofRat (S (-(69316 / 100000) : Rat) 11) ≤ ofRat (1 / 2) := ofRat_le.2 (by decide +kernel)
  rw [e, ofRat_div] at b
  exact Std.le_trans a b

theorem exp_le_two_pow {y : ℝ} (m : Nat) (hy : y ≤ -(69316 / 100000 * (m : ℝ))) : exp y ≤ 1 / 2 ^ m := by
  have a := exp_le_exp (show y ≤ (m : ℝ) * -(69316 / 100000) by grind)
  rw [exp_nat_mul] at a
  refine Std.le_trans a ?_
  clear a hy
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ m ih =>
    have := mul_le_mul4 (Std.le_of_lt (Noise.pow_pos' (exp_pos _) m)) ih (Std.le_of_lt (exp_pos _)) exp_half
    have p : (0 : ℝ) < 2 ^ m := Noise.pow_pos' (by grind) m
    rw [Semiring.pow_succ, Semiring.pow_succ]
    refine Std.le_trans this (Std.le_of_eq ?_)
    grind

end Sig.Nonce
