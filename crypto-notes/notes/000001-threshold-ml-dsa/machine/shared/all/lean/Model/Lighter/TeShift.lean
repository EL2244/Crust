import Model.Lighter.TeSD
/-! The shifts: exponent, norms, kernels, vertices. -/
namespace Lighter.Row
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {R : Row} {ν : Sh} {B2 Bp2 D B12 c1 c2 : Rat}
theorem nu_supp (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) (j : Bool) : Supp R.p1.n (R.nu s c j).1 ∧ Supp R.p2.n (R.nu s c j).2 :=
  TeS.nu_supp R s c j
theorem tht_eq (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int × NP Int) {a : Nat} (ha : a < 32) (j : Bool) (x : XI) :
    R.tht (R.nu s c j) a x = ((R.tj s c a j x : Int) : ℝ) / ofRat R.Lp - R.xi (R.nu s c) a j / (2 * 16291530649) :=
  TeS.tht_eq h s c ha j x
theorem norms (h : R.Ok) {s : Nat → Int} {c : Nat → NP Int × NP Int} (hi : R.Input s c) {b b' : Nat} (hf : R.NormsFit B2 Bp2 D B12 c1 c2 b b') :
    R.Norms (R.nu s c) B2 Bp2 D B12 c1 c2 :=
  TeS.norms h hi hf
theorem ip0_bv (R : Row) (ν : Sh) (a : Nat) (e : Int × Int) : R.ip0 a (R.bv ν e) (R.bv ν e) = (e.1 : ℝ) * e.1 * R.xi ν a false
    + (e.2 : ℝ) * e.2 * R.xi ν a true + (e.1 : ℝ) * e.2 * (R.ip0 a (R.bv ν (1, 1)) (R.bv ν (1, 1)) - R.xi ν a false - R.xi ν a true) :=
  TeS.ip0_bv R ν a e
/-- The norm of a kernel. m1, m2 are slopes of ln cosh up to x² c_i. -/
theorem chb_le (h : R.Ok) (hn : R.Norms ν B2 Bp2 D B12 c1 c2) {x : Nat} {m1 m2 sl ex : Rat} (hm : 0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ ex)
    (h1 : cosh (ofRat (x * x * c1)) ≤ exp (ofRat (m1 * (x * x * c1)))) (h2 : cosh (ofRat (x * x * c2)) ≤ exp (ofRat (m2 * (x * x * c2))))
    (h3 : m2 * (1 + R.p2.al) ≤ sl) (h4 : (m1 * (1 + R.p1.al) - sl) * (x * x * B12) ≤ ex) {a : Nat} (ha : a < 32) (e : Int × Int)
    (he : e.1.natAbs + e.2.natAbs ≤ x) :
    0 ≤ R.chb a (R.bv ν e) (R.bv ν e) ∧ R.chb a (R.bv ν e) (R.bv ν e) ≤ exp (ofRat sl * R.ip0 a (R.bv ν e) (R.bv ν e) + ofRat ex) :=
  TeS.chb_le h hn hm h1 h2 h3 h4 ha e he
theorem bv_one (R : Row) (ν : Sh) : R.bv ν (1, 0) = R.dh (ν false) ∧ R.bv ν (0, 1) = R.dh (ν true) :=
  TeS.bv_one R ν
end Lighter.Row
namespace Lighter
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
/-- A sum of exponentials of affine functions is largest at a vertex of the hexagon. -/
theorem vertex {σ B D Z M u w z : ℝ} (x : Nat) (c : Nat → ℝ) (hc : ∀ i, 0 ≤ c i) (hσ : 0 ≤ σ) (hD : 0 ≤ D ∧ D ≤ B)
    (hu : 0 ≤ u ∧ u ≤ B) (hw : 0 ≤ w ∧ w ≤ B) (hd : u - w ≤ D ∧ w - u ≤ D) (hz : z ≤ Z)
    (h : ∀ p ∈ [((0 : ℝ), (0 : ℝ)), (D, 0), (0, D), (B, B - D), (B - D, B), (B, B)],
      sumTo (x + 1) (fun i => c i * exp (quad σ x i p.1 p.2 Z)) ≤ M) : sumTo (x + 1) (fun i => c i * exp (quad σ x i u w z)) ≤ M :=
  TeS.vertex x c hc hσ hD hu hw hd hz h
end Lighter
