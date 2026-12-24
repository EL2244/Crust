import Pins.Lattice
/-! Products in the ring, over the integers. -/
namespace MlDsa.Pins
open Lean.Grind Sig.Polys Problems Lattice Params
open Sig hiding q
attribute [local instance] Semiring.natCast Ring.intCast

theorem sum_range (n : Nat) (f : Nat → Int) : ((List.range n).map f).sum = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sumTo_succ]; simp
theorem cast_conv (f g : Nat → Int) {j : Nat} (hj : j < 256) : ((conv f g j : Int) : Sig.Fq) = (ofInts f * ofInts g).coeff j := by
  rw [conv, sum_range, intCast_sumTo, NP.coeff, NP.mul_f]
  refine sumTo_congr fun i hi => ?_
  have a : (ofInts f).f i = (f i : Sig.Fq) := NP.coeff_ofCoeffs _ hi
  rw [a]
  split
  · have b : (ofInts g).f ((j : Int) - i) = (g (j - i) : Sig.Fq) := by
      rw [show (j : Int) - i = (j - i : Nat) by omega]; exact NP.coeff_ofCoeffs _ (by omega)
    rw [b, Ring.intCast_mul]
  · have b : (ofInts g).f ((j : Int) - i) = -(g (256 + j - i) : Sig.Fq) := by
      rw [show (j : Int) - i = (256 + j - i : Nat) - 256 by omega, NP.anti']
      exact congrArg _ (NP.coeff_ofCoeffs _ (by omega))
    rw [b, Ring.intCast_neg, Ring.intCast_mul]; grind
theorem cast_times (A : Mat) (x : Nat → Int) (i : Nat) {j : Nat} (hj : j < 256) :
    ((times A x i j : Int) : Sig.Fq) = (matVec A (polysQ x) i).coeff j := by
  rw [times, sum_range, intCast_sumTo, matVec, NP.coeff, NP.sumTo_f]
  refine sumTo_congr fun m _ => ?_
  rw [cast_conv _ _ hj, ofInts_coef]; rfl
theorem coeff_poly (x : Nat → Int) (i : Nat) {j : Nat} (hj : j < 256) : (polysQ x i).coeff j = (x (256 * i + j) : Sig.Fq) := by
  unfold polysQ ofInts; rw [NP.coeff_ofCoeffs _ hj]
theorem cast_abar (A : Mat) (x : Nat → Int) (i : Nat) {j : Nat} (hj : j < 256) :
    ((times A x i j + x (256 * (l + i) + j) : Int) : Sig.Fq) = (abar A (polysQ x) i).coeff j := by
  rw [Ring.intCast_add, cast_times A x i hj, ← coeff_poly x (l + i) hj]; rfl
theorem cast_zero (a : Int) : (a : Sig.Fq) = 0 ↔ a % q = 0 := by
  rw [← Ring.intCast_zero (α := Sig.Fq), ZP.intCast_eq_iff]; rfl
theorem eq_iff (a b : Rq) : a = b ↔ ∀ j < 256, a.coeff j = b.coeff j := ⟨fun h _ _ => h ▸ rfl, NP.ext_coeff⟩
theorem tOf_eq (A : Mat) (s : Nat → Int) : tOf A s = sample A s := by
  refine List.map_congr_left fun n _ => ?_
  rw [← cast_abar A s _ (Nat.mod_lt _ (by decide)), show 256 * (l + n / 256) + n % 256 = 256 * l + n by omega]
end MlDsa.Pins
