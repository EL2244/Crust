import Refine.FlatRegistered.Proof.Own.Fields
import Refine.Flat.Proof.Math.Ext
import Aggregate.Flat3.Proof.Fields
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Fp
/-! # The facts on the fields over the primes that depend on the build -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Finset Polynomial Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Inner (point)

/-- The values of the generators at the degrees of their fields. -/
abbrev nq : ℕ := 2
@[inherit_doc nq]
abbrev np : ℕ := 2

theorem A_d : A.d = dq := rfl
theorem B_d : B.d = dp := rfl
theorem A_draws : A.draws = dq := rfl
theorem B_draws : B.draws = dp := rfl
theorem A_reads : A.reads = (dq + 1) / 2 := rfl
theorem B_reads : B.reads = dp := rfl
theorem A_ok : A.Ok 8380417 6 := Aggregate.Flat3.nine_ok
theorem B_ok : B.Ok Aggregate.Flat.p 2 := Aggregate.Flat3.five_ok
theorem root_pow {m d c : ℕ} : AdjoinRoot.root (X ^ d - C (c : ZMod m) : (ZMod m)[X]) ^ d = c := by
  have := AdjoinRoot.eval₂_root (X ^ d - C (c : ZMod m) : (ZMod m)[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_natCast] at this
  exact sub_eq_zero.1 this
theorem A_pow : A.x ^ A.d = nq := root_pow (m := 8380417) (d := dq) (c := nq)
theorem B_pow : B.x ^ B.d = np := root_pow (m := Aggregate.Flat.p) (d := dp) (c := np)
theorem A_read (w) : A.read w = A.of fun t => (point w (t / 2)).val / 2 ^ (32 * (t % 2)) % 2 ^ 23 := rfl
theorem A_draw (w : Fin dq → Word) :
    A.draw w = A.of fun t => (point w t).val % 2 ^ 23 + 8191 * ((point w t).val / 2 ^ 32 % 2 ^ 23) := by
  refine Eq.trans ?_ (sum_range (n := dq) fun t =>
    (((point w t).val % 2 ^ 23 + 8191 * ((point w t).val / 2 ^ 32 % 2 ^ 23) : ℕ) : Fq) * A.x ^ t).symm
  show ∑ t : Fin dq, (((w t).val % 2 ^ 23 + 8191 * ((w t).val / 2 ^ 32 % 2 ^ 23) : ℕ) : Fq) * A.x ^ t.val = _
  simp only [point, Fin.is_lt, dif_pos, Fin.eta]
theorem B_read (w : Fin dp → Word) : B.read w = B.of fun t => (point w t).val := by
  refine Eq.trans ?_ (sum_range (n := dp) fun t => ((point w t).val : Fp) * B.x ^ t).symm
  show ∑ t : Fin dp, ((w t).val : Fp) * B.x ^ t.val = _
  simp only [point, Fin.is_lt, dif_pos, Fin.eta]
theorem B_draw (w) : B.draw w = B.read w := rfl

theorem dq_range : 6 ≤ dq ∧ dq ≤ 9 := by decide
theorem dp_range : 4 ≤ dp ∧ dp ≤ 5 := by decide
theorem nq_le : nq ≤ 7 := by decide
theorem np_le : np ≤ 3 := by decide
theorem fq_DEGREE : fq.DEGREE.val = dq := by simp [fq.DEGREE]
theorem fp_DEGREE : fp.DEGREE.val = dp := by simp [fp.DEGREE]
theorem fq_NONRESIDUE : fq.NONRESIDUE.val = nq := by simp [fq.NONRESIDUE]
theorem fp_NONRESIDUE : fp.NONRESIDUE.val = np := by simp [fp.NONRESIDUE]
theorem F_length (a : fq.F) : a.val.length = dq := by simp
theorem G_length (a : fp.Fp) : a.val.length = dp := by simp

end Refine.FlatRegistered.Code
