import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.FieldFq
import Refine.MoulinMajorityFull.Proof.KeyT26
import Refine.MoulinMajorityFull.Proof.MovedWide
import Rust.MoulinMajorityFull.Funs.Moved
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

def valAt {F : Type} {m : ℕ} (val : F → ZMod m) (l : List F) (i : ℕ) : ZMod m := (l.map val).getD i 0
def weightAt (w : alloc.vec.Vec (Array I16 1280#usize)) (l i : ℕ) : ℤ :=
  ((w.val.getD l (Array.repeat 1280#usize 0#i16)).val.getD i 0#i16).val

theorem valAt_append_lt {F : Type} {m : ℕ} (val : F → ZMod m) {l : List F} (t : List F) {j : ℕ} (h : j < l.length) :
    valAt val (l ++ t) j = valAt val l j := by
  unfold valAt
  rw [List.map_append, List.getD_append _ _ _ _ (by simpa using h)]
theorem valAt_concat {F : Type} {m : ℕ} (val : F → ZMod m) {l : List F} (a : F) {k : ℕ} (h : l.length = k) :
    valAt val (l ++ [a]) k = val a := by
  subst h
  simp [valAt, List.getD_eq_getElem?_getD]
theorem valAt_getElem {F : Type} {m : ℕ} (val : F → ZMod m) (l : List F) {j : ℕ} (h : j < l.length) :
    valAt val l j = val l[j] := by
  simp [valAt, List.getD_eq_getElem?_getD, h]

@[step] theorem svec_push_spec {T : Type} (i : _root_.zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) : secret.SecretVec.push i v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]
  step as ⟨r, e⟩
  exact e

@[step] theorem of_wide_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (w : I128) (hm : 0 < m)
    (hm' : m ≤ 2 ^ 62) (lo : -((2 ^ 62 - m : ℕ) : ℤ) ≤ w.val) (hi : w.val < 2 ^ 62) :
    moved.of_wide I w ⦃ r => L.good r ∧ L.val r = (w.val : ZMod m) ⦄ := by
  obtain ⟨mm, em, hmm⟩ := spec_imp_exists L.modulus
  unfold moved.of_wide
  simp only [em, bind_tc_ok]
  step as ⟨i, hi1, hi2⟩
  have e62 : i.val = 2 ^ 62 := by rw [hi1]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  step as ⟨i2, h2⟩
  step as ⟨off, hoff⟩
  · rw [h2, e62, hmm]
    have := Nat.div_mul_le_self (2 ^ 62) m
    scalar_tac
  simp only [lift, bind_tc_ok]
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (L.reduce (core.num.U64.wrapping_add off (IScalar.hcast .U64 w)))
  rw [ey]
  refine (spec_ok _).2 ⟨hy.1, hy.2.trans ?_⟩
  have hoff' : off.val = wideOffset m := by rw [hoff, h2, e62, hmm]; rfl
  obtain ⟨flo, fhi⟩ := wide_fits m w.val hm hm' lo hi
  have key : (((core.num.U64.wrapping_add off (IScalar.hcast .U64 w)).val : ℕ) : ℤ) = wideSum m w.val := by
    rw [core.num.U64.wrapping_add_val_eq, IScalar.hcast_val_eq, hoff']
    unfold wideSum
    simp only [UScalar.size, UScalarTy.numBits]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  rw [← wideSum_cast m w.val flo fhi, ← key]
  push_cast
  rfl

@[step] theorem narrow_spec (x : field.Fp) (hx : FpOk x) :
    moved.narrow x ⦃ r => FqOk r ∧ fqOf r = narrowQ (fpOf x) ⦄ := by
  unfold moved.narrow
  step with fp_centred_spec x hx as ⟨i, hi⟩
  step with fq_from_i64_spec i as ⟨r, r1, r2⟩
  exact ⟨r1, by rw [r2, hi]; rfl⟩

end Refine.MoulinMajorityFull
