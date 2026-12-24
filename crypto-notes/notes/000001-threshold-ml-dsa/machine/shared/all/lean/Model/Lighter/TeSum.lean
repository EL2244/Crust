import Model.Lighter.TeEnv
/-! The mass of the envelope. -/
set_option exponentiation.threshold 600
namespace Lighter.Te
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {R : Row} {T : Cert} {ν : Sh}
theorem qf_one (R : Row) (ν : Sh) (a : Nat) (e : Int) :
    (R.ip0 a (R.bv ν (e, 0)) (R.bv ν (e, 0)) = (e : ℝ) * e * R.xi ν a false ∧ R.qf ν a (e, 0) = ((e : ℝ) * e - e) * R.xi ν a false / 2) ∧
    R.ip0 a (R.bv ν (0, e)) (R.bv ν (0, e)) = (e : ℝ) * e * R.xi ν a true ∧ R.qf ν a (0, e) = ((e : ℝ) * e - e) * R.xi ν a true / 2 := by
  unfold Row.qf
  rw [Row.ip0_bv R ν a (e, 0), Row.ip0_bv R ν a (0, e)]
  unfold Row.xi
  simp only [Ring.intCast_zero]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
theorem qf_quad (R : Row) (ν : Sh) (a x i : Nat) (sl : ℝ) : R.qf ν a (i, (x - i : Nat)) + sl * R.ip0 a (R.bv ν (i, (x - i : Nat))) (R.bv ν (i, (x - i : Nat))) / 2
    = quad (1 + sl) x i (R.xi ν a false) (R.xi ν a true) (R.ip0 a (R.bv ν (1, 1)) (R.bv ν (1, 1))) := by
  unfold Row.qf quad
  rw [Row.ip0_bv R ν a (i, (x - i : Nat))]
  unfold Row.xi
  simp only [Ring.intCast_natCast]
  grind
theorem one_le {ξ B w sk ek e c : ℝ} {y q : Rat} (hξ : 0 ≤ ξ ∧ ξ ≤ B) (hc : 0 ≤ (1 + sk) * e * e - e) (hw : w ≤ (sk * (e * e * ξ) + ek) / 2)
    (hq : ofRat q = ((1 + sk) * e * e - e) * B / 2 + ek / 2) (h : In (y + q)) (c0 : 0 ≤ c) :
    c * exp (ofRat y) * exp ((e * e - e) * ξ / 2 + w) ≤ c * ofRat (eP (y + q)) := by
  rw [Semiring.mul_assoc, ← exp_add]
  refine mul_le_left c0 (Std.le_trans (exp_le_exp ?_) (eP_spec h))
  have := mul_le_left hc hξ.2
  rw [Real.ofRat_add, hq]; grind
theorem qP_cast (T : Cert) (sk ek : Rat) (k : Nat) : ofRat (qP T sk ek k) = ((1 + ofRat sk) * ((k : Int) : ℝ) * ((k : Int) : ℝ) - ((k : Int) : ℝ)) * ofRat T.B2 / 2 + ofRat ek / 2 := by
  unfold qP; simp only [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_div, Real.ofRat_sub, Ring.intCast_natCast]; rfl
theorem qM_cast (T : Cert) (sk ek : Rat) (k : Nat) : ofRat (qM T sk ek k)
    = ((1 + ofRat sk) * ((-(k : Int) : Int) : ℝ) * ((-(k : Int) : Int) : ℝ) - ((-(k : Int) : Int) : ℝ)) * ofRat T.B2 / 2 + ofRat ek / 2 := by
  have : ofRat (qM T sk ek k) = ((1 + ofRat sk) * (k : ℝ) * (k : ℝ) + (k : ℝ)) * ofRat T.B2 / 2 + ofRat ek / 2 := by
    unfold qM; simp only [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_div]; rfl
  rw [this, Ring.intCast_neg, Ring.intCast_natCast]; grind
theorem cP {sk : ℝ} (h : 0 ≤ sk) {k : Nat} (hk : 1 ≤ k) : 0 ≤ (1 + sk) * ((k : Int) : ℝ) * ((k : Int) : ℝ) - ((k : Int) : ℝ) := by
  have a : (1 : ℝ) ≤ (k : ℝ) := by have := Noise.cast_le (K := ℝ) hk; rwa [Noise.cast_one] at this
  rw [Ring.intCast_natCast]
  have b := mul_le_left (c := (k : ℝ)) (by grind) a
  have c := mul_nonneg' h (sq_nn (k : ℝ))
  grind
theorem cM {sk : ℝ} (h : 0 ≤ sk) (k : Nat) : 0 ≤ (1 + sk) * ((-(k : Int) : Int) : ℝ) * ((-(k : Int) : Int) : ℝ) - ((-(k : Int) : Int) : ℝ) := by
  have a := Noise.cast_nonneg (K := ℝ) k
  rw [Ring.intCast_neg, Ring.intCast_natCast]
  have c := mul_nonneg' h (sq_nn (k : ℝ))
  have d := sq_nn (k : ℝ)
  grind
theorem three_le (hK : 0 ≤ T.Kl ∧ 0 ≤ T.Ku) {ξ w1 w2 w3 : ℝ} {sk ek : Rat} {k1 k2 k3 : Nat} (hξ : 0 ≤ ξ ∧ ξ ≤ ofRat T.B2) (hs : 0 ≤ sk) (h1 : 1 ≤ k1) (h3 : 1 ≤ k3)
    (i1 : In (y1 R k1 + qP T sk ek k1)) (i2 : In (y2 R k2 + qM T sk ek k2)) (i3 : In (y3 R k3 + qP T sk ek k3))
    (v1 : w1 ≤ (ofRat sk * (((k1 : Int) : ℝ) * ((k1 : Int) : ℝ) * ξ) + ofRat ek) / 2)
    (v2 : w2 ≤ (ofRat sk * (((-(k2 : Int) : Int) : ℝ) * ((-(k2 : Int) : Int) : ℝ) * ξ) + ofRat ek) / 2)
    (v3 : w3 ≤ (ofRat sk * (((k3 : Int) : ℝ) * ((k3 : Int) : ℝ) * ξ) + ofRat ek) / 2) :
    cS R T k1 k2 k3 0 * exp ((((k1 : Int) : ℝ) * ((k1 : Int) : ℝ) - ((k1 : Int) : ℝ)) * ξ / 2 + w1)
      + cS R T k1 k2 k3 1 * exp ((((-(k2 : Int) : Int) : ℝ) * ((-(k2 : Int) : Int) : ℝ) - ((-(k2 : Int) : Int) : ℝ)) * ξ / 2 + w2)
      + cS R T k1 k2 k3 2 * exp ((((k3 : Int) : ℝ) * ((k3 : Int) : ℝ) - ((k3 : Int) : ℝ)) * ξ / 2 + w3)
      ≤ ofRat (kap * (T.Kl * Cx k1 * eP (y1 R k1 + qP T sk ek k1) + T.Kl * eP (y2 R k2 + qM T sk ek k2) + T.Ku * eP (y3 R k3 + qP T sk ek k3))) := by
  have s := ofRat_nonneg hs
  have a := one_le hξ (cP s h1) v1 (qP_cast T sk ek k1) i1 (ofRat_nonneg (Rat.mul_nonneg kap_pos (Rat.mul_nonneg hK.1 (Cx_nonneg k1))))
  have b := one_le hξ (cM s k2) v2 (qM_cast T sk ek k2) i2 (ofRat_nonneg (Rat.mul_nonneg kap_pos hK.1))
  have c := one_le hξ (cP s h3) v3 (qP_cast T sk ek k3) i3 (ofRat_nonneg (Rat.mul_nonneg kap_pos hK.2))
  unfold cS
  simp only [if_true, show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, if_false]
  simp only [Real.ofRat_mul, Real.ofRat_add] at a b c ⊢
  grind
/-- The logarithm of the weight of a term. -/
noncomputable def wj (R : Row) (ν : Sh) (a x : Nat) (sl ex sk ek : Rat) (e : Int × Int) (j : Nat) : ℝ :=
  if j < x + 1 then (ofRat sl * R.ip0 a (R.bv ν e) (R.bv ν e) + ofRat ex) / 2 else (ofRat sk * R.ip0 a (R.bv ν e) (R.bv ν e) + ofRat ek) / 2
theorem env_sum (hK : 0 ≤ T.Kl ∧ 0 ≤ T.Ku) (hn : R.Norms ν T.B2 T.Bp2 T.D T.B12 T.c1 T.c2) (hD : 0 ≤ T.D ∧ T.D ≤ T.B2) (hB : T.B2 ≤ 1 / 100)
    (hZ : 0 ≤ T.Bp2 ∧ T.Bp2 ≤ 1 / 50) {l : List Nat} {x k1 k2 k3 M : Nat} {sl ex sk ek B : Rat} (hx : x ≤ 500) (h1 : 1 ≤ k1) (h3 : 1 ≤ k3)
    (hsl : 0 ≤ sl ∧ sl ≤ 2) (hs : 0 ≤ sk) (hV : VOk l x (1 + sl) T.B2 T.D T.Bp2 M = true) (hS : SumOk R T x k1 k2 k3 M ex sk ek B)
    {a : Nat} (ha : a < 32) :
    sumTo (x + 7) (fun j => cfs R T l x k1 k2 k3 j * exp (R.qf ν a (exs x k1 k2 k3 j) + wj R ν a x sl ex sk ek (exs x k1 k2 k3 j) j)) ≤ ofRat B := by
  obtain ⟨i0, i1, i2, i3, hS⟩ := hS
  have v := V_le hV hx (by grind) hD hB hZ (hn.xi a false ha) (hn.xi a true ha) (hn.diff a ha) (hn.sum a ha)
  have s1 := three_le hK (hn.xi a false ha) hs h1 h3 i1 i2 i3 (Std.le_refl _) (Std.le_refl _) (Std.le_refl _)
  have s2 := three_le hK (hn.xi a true ha) hs h1 h3 i1 i2 i3 (Std.le_refl _) (Std.le_refl _) (Std.le_refl _)
  have b : sumTo (x + 1) (fun j => cfs R T l x k1 k2 k3 j * exp (R.qf ν a (exs x k1 k2 k3 j) + wj R ν a x sl ex sk ek (exs x k1 k2 k3 j) j))
      ≤ ofRat (aB R x) * exp (ofRat (yB R x + ex / 2)) * ofRat (M / (2 ^ 160 : Nat)) := by
    refine Std.le_trans ?_ (mul_le_left (mul_nonneg' (ofRat_nonneg (aB_nonneg R x)) (exp_nn _)) v)
    rw [← sumTo_mul_left]
    refine sumTo_le fun i hi => Std.le_of_eq ?_
    rw [exs_lt k1 k2 k3 hi, cfs_lt R T l k1 k2 k3 hi, Real.ofRat_add 1, show ofRat 1 = 1 from rfl, ← qf_quad, Real.ofRat_add, Real.ofRat_div,
      show ofRat 2 = 2 from rfl, exp_add (ofRat (yB R x))]
    unfold wj
    rw [if_pos hi, show ∀ q y z : ℝ, q + (y + z) / 2 = z / 2 + (q + y / 2) from fun _ _ _ => by grind, exp_add (ofRat ex / 2)]
    grind
  have b2 := mul_le_right (ofRat_nonneg (r := M / (2 ^ 160 : Nat)) (Skel.div_nonneg' Rat.natCast_nonneg Rat.natCast_nonneg))
    (mul_le_left (ofRat_nonneg (aB_nonneg R x)) (eP_spec i0))
  have f := Real.ofRat_le.2 hS
  rw [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_mul, Rat.mul_assoc 2, Real.ofRat_mul 2, show ofRat 2 = 2 from rfl] at f
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := exs_at x k1 k2 k3
  rw [sum_env, e1, e2, e3, e4, e5, e6, cfs_at R T l x k1 k2 k3 0, cfs_at R T l x k1 k2 k3 1, cfs_at R T l x k1 k2 k3 2,
    cfs_at R T l x k1 k2 k3 3, cfs_at R T l x k1 k2 k3 4, cfs_at R T l x k1 k2 k3 5]
  have n : ∀ j, ¬ x + (j + 1) < x + 1 := fun j => by omega
  unfold wj at b ⊢
  rw [if_neg (n 0), if_neg (n 1), if_neg (n 2), if_neg (n 3), if_neg (n 4), if_neg (n 5)]
  simp only [(qf_one R ν a _).1.1, (qf_one R ν a _).2.1, (qf_one R ν a _).1.2, (qf_one R ν a _).2.2, Nat.reduceMod]
  grind
theorem exs_abs (x k j : Nat) : (exs x k k k j).1.natAbs + (exs x k k k j).2.natAbs ≤ if j < x + 1 then x else k := by
  have o : ∀ r, (one k k k r).natAbs = k := fun r => by unfold one; split; · rfl
                                                        split <;> omega
  unfold exs; split
  · show (j : Int).natAbs + ((x - j : Nat) : Int).natAbs ≤ x; omega
  · split
    · show (one k k k _).natAbs + 0 ≤ k; rw [o]; omega
    · show 0 + (one k k k _).natAbs ≤ k; rw [o]; omega
end Lighter.Te
