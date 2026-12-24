import Refine.MoulinUnaided.Proof.Read
import Refine.MoulinUnaided.Proof.Cubic
import Refine.MoulinCore.Proof.Field.Fp
import Refine.MoulinCore.Proof.Field.Fq
/-! # The field operations and secret vectors of moulin-core, in the readings of the statement -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core Finset

section Readings
open Refine.Moulin
theorem Word.okp {a : U64} {x : Fp} (h : Word a x) : FpOk a ∧ fpOf a = x :=
  ⟨Eq.trans_lt h x.val_lt, by rw [fpOf, h]; exact ZMod.natCast_zmod_val x⟩
theorem Word.ofp {r : U64} {x : Fp} (h : FpOk r ∧ fpOf r = x) : Word r x := by
  rw [← h.2]; exact (ZMod.val_cast_of_lt h.1).symm
theorem Word.okq {a : U32} {x : Fq} (h : Word a x) : FqOk a ∧ fqOf a = x :=
  ⟨Eq.trans_lt h x.val_lt, by rw [fqOf, h]; exact ZMod.natCast_zmod_val x⟩
theorem Word.ofq {r : U32} {x : Fq} (h : FqOk r ∧ fqOf r = x) : Word r x := by
  rw [← h.2]; exact (ZMod.val_cast_of_lt h.1).symm
end Readings

section Prime
open Refine.Moulin
variable {a b : U64} {x y : Fp}
theorem fp_add (ha : Word a x) (hb : Word b y) : field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => Word r (x + y) ⦄ :=
  spec_mono (fp_add_spec a b ha.okp.1 hb.okp.1) fun _ h => .ofp (ha.okp.2 ▸ hb.okp.2 ▸ h)
theorem fp_sub (ha : Word a x) (hb : Word b y) : field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => Word r (x - y) ⦄ :=
  spec_mono (fp_sub_spec a b ha.okp.1 hb.okp.1) fun _ h => .ofp (ha.okp.2 ▸ hb.okp.2 ▸ h)
theorem fp_mul (ha : Word a x) (hb : Word b y) : field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => Word r (x * y) ⦄ :=
  spec_mono (fp_mul_spec a b ha.okp.1 hb.okp.1) fun _ h => .ofp (ha.okp.2 ▸ hb.okp.2 ▸ h)
theorem fp_neg (ha : Word a x) : field.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => Word r (-x) ⦄ :=
  spec_mono (fp_neg_spec a ha.okp.1) fun _ h => .ofp (ha.okp.2 ▸ h)
theorem fp_from_i64 (v : I64) : field.Fp.from_i64 v ⦃ r => Word r (v.val : Fp) ⦄ :=
  spec_mono (fp_from_i64_spec v) fun _ h => .ofp h
theorem fp_reduce (v : U64) : field.Fp.reduce v ⦃ r => Word r (v.val : Fp) ⦄ :=
  spec_mono (fp_reduce_spec v) fun _ h => .ofp h
theorem fp_centred (ha : Word a x) : field.Fp.centred a ⦃ r => r.val = x.valMinAbs ⦄ :=
  spec_mono (fp_centred_spec a ha.okp.1) fun _ h => ha.okp.2 ▸ h
theorem fp_pow (ha : Word a x) (e : U64) : field.Fp.pow a e ⦃ r => Word r (x ^ e.val) ⦄ :=
  spec_mono (fp_pow_spec a e ha.okp.1) fun _ h => .ofp (ha.okp.2 ▸ h)
theorem fp_value (v : U64) : field.Fp.value v = ok v := rfl
theorem fp_zero : Word field.Fp.ZERO (0 : Fp) := by unfold field.Fp.ZERO; rfl
theorem fp_one : Word field.Fp.ONE (1 : Fp) := by unfold field.Fp.ONE; rfl
end Prime

section Small
open Refine.Moulin
variable {a b : U32} {x y : Fq}
theorem fq_add (ha : Word a x) (hb : Word b y) : field.Fq.Insts.CoreOpsArithAddFqFq.add a b ⦃ r => Word r (x + y) ⦄ :=
  spec_mono (fq_add_spec a b ha.okq.1 hb.okq.1) fun _ h => .ofq (ha.okq.2 ▸ hb.okq.2 ▸ h)
theorem fq_sub (ha : Word a x) (hb : Word b y) : field.Fq.Insts.CoreOpsArithSubFqFq.sub a b ⦃ r => Word r (x - y) ⦄ :=
  spec_mono (fq_sub_spec a b ha.okq.1 hb.okq.1) fun _ h => .ofq (ha.okq.2 ▸ hb.okq.2 ▸ h)
theorem fq_mul (ha : Word a x) (hb : Word b y) : field.Fq.Insts.CoreOpsArithMulFqFq.mul a b ⦃ r => Word r (x * y) ⦄ :=
  spec_mono (fq_mul_spec a b ha.okq.1 hb.okq.1) fun _ h => .ofq (ha.okq.2 ▸ hb.okq.2 ▸ h)
theorem fq_from_i64 (v : I64) : field.Fq.from_i64 v ⦃ r => Word r (v.val : Fq) ⦄ :=
  spec_mono (fq_from_i64_spec v) fun _ h => .ofq h
theorem fq_reduce (v : U64) : field.Fq.reduce v ⦃ r => Word r (v.val : Fq) ⦄ :=
  spec_mono (fq_reduce_spec v) fun _ h => .ofq h
theorem fq_value (v : U32) : field.Fq.value v = ok v := rfl
end Small

section Cubic
variable {a b : field.F3} {x y : F} {s : U64} {t : Fp}
theorem seven : Word 7#u64 (7 : Fp) := rfl
theorem f3_zero : Elt field.F3.ZERO 0 := by
  have : field.F3.ZERO = Array.make 3#usize [field.Fp.ZERO, field.Fp.ZERO, field.Fp.ZERO] := by unfold field.F3.ZERO; rfl
  rw [this]; exact Elt.make (by simpa using fp_zero) (by simpa using fp_zero) (by simpa using fp_zero)
theorem f3_of (hs : Word s t) : field.F3.of s ⦃ r => Elt r (algebraMap Fp F t) ⦄ :=
  (spec_ok _).2 (Elt.make (by rw [coords_algebraMap]; exact hs) (by rw [coords_algebraMap]; exact fp_zero)
    (by rw [coords_algebraMap]; exact fp_zero))
theorem f3_one : field.F3.ONE ⦃ r => Elt r 1 ⦄ := by
  unfold field.F3.ONE
  exact spec_mono (f3_of fp_one) fun _ h => h.congr (map_one _)
theorem f3_add (ha : Elt a x) (hb : Elt b y) : field.F3.Insts.CoreOpsArithAddF3F3.add a b ⦃ r => Elt r (x + y) ⦄ := by
  unfold field.F3.Insts.CoreOpsArithAddF3F3.add
  refine spec_bind (ha.index (i := 0#usize) (by decide)) fun a0 ha0 => ?_
  refine spec_bind (hb.index (i := 0#usize) (by decide)) fun b0 hb0 => ?_
  refine spec_bind (fp_add ha0 hb0) fun r0 hr0 => ?_
  refine spec_bind (ha.index (i := 1#usize) (by decide)) fun a1 ha1 => ?_
  refine spec_bind (hb.index (i := 1#usize) (by decide)) fun b1 hb1 => ?_
  refine spec_bind (fp_add ha1 hb1) fun r1 hr1 => ?_
  refine spec_bind (ha.index (i := 2#usize) (by decide)) fun a2 ha2 => ?_
  refine spec_bind (hb.index (i := 2#usize) (by decide)) fun b2 hb2 => ?_
  refine spec_bind (fp_add ha2 hb2) fun r2 hr2 => ?_
  exact (spec_ok _).2 (Elt.make (by simpa using hr0) (by simpa using hr1) (by simpa using hr2))
theorem f3_sub (ha : Elt a x) (hb : Elt b y) : field.F3.Insts.CoreOpsArithSubF3F3.sub a b ⦃ r => Elt r (x - y) ⦄ := by
  unfold field.F3.Insts.CoreOpsArithSubF3F3.sub
  refine spec_bind (ha.index (i := 0#usize) (by decide)) fun a0 ha0 => ?_
  refine spec_bind (hb.index (i := 0#usize) (by decide)) fun b0 hb0 => ?_
  refine spec_bind (fp_sub ha0 hb0) fun r0 hr0 => ?_
  refine spec_bind (ha.index (i := 1#usize) (by decide)) fun a1 ha1 => ?_
  refine spec_bind (hb.index (i := 1#usize) (by decide)) fun b1 hb1 => ?_
  refine spec_bind (fp_sub ha1 hb1) fun r1 hr1 => ?_
  refine spec_bind (ha.index (i := 2#usize) (by decide)) fun a2 ha2 => ?_
  refine spec_bind (hb.index (i := 2#usize) (by decide)) fun b2 hb2 => ?_
  refine spec_bind (fp_sub ha2 hb2) fun r2 hr2 => ?_
  exact (spec_ok _).2 (Elt.make (by simpa using hr0) (by simpa using hr1) (by simpa using hr2))
theorem f3_neg (ha : Elt a x) : field.F3.Insts.CoreOpsArithNegF3.neg a ⦃ r => Elt r (-x) ⦄ := by
  unfold field.F3.Insts.CoreOpsArithNegF3.neg
  refine spec_bind (ha.index (i := 0#usize) (by decide)) fun a0 ha0 => ?_
  refine spec_bind (fp_neg ha0) fun r0 hr0 => ?_
  refine spec_bind (ha.index (i := 1#usize) (by decide)) fun a1 ha1 => ?_
  refine spec_bind (fp_neg ha1) fun r1 hr1 => ?_
  refine spec_bind (ha.index (i := 2#usize) (by decide)) fun a2 ha2 => ?_
  refine spec_bind (fp_neg ha2) fun r2 hr2 => ?_
  exact (spec_ok _).2 (Elt.make (by simpa using hr0) (by simpa using hr1) (by simpa using hr2))
theorem f3_mul (ha : Elt a x) (hb : Elt b y) : field.F3.Insts.CoreOpsArithMulF3F3.mul a b ⦃ r => Elt r (x * y) ⦄ := by
  unfold field.F3.Insts.CoreOpsArithMulF3F3.mul
  refine spec_bind (ha.index (i := 0#usize) (by decide)) fun a1 ha1 => ?_
  refine spec_bind (hb.index (i := 0#usize) (by decide)) fun b1 hb1 => ?_
  refine spec_bind (fp_mul ha1 hb1) fun p1 hp1 => ?_
  refine spec_bind (ha.index (i := 1#usize) (by decide)) fun a2 ha2 => ?_
  refine spec_bind (hb.index (i := 2#usize) (by decide)) fun b2 hb2 => ?_
  refine spec_bind (fp_mul ha2 hb2) fun p2 hp2 => ?_
  refine spec_bind (ha.index (i := 2#usize) (by decide)) fun a3 ha3 => ?_
  refine spec_bind (hb.index (i := 1#usize) (by decide)) fun b3 hb3 => ?_
  refine spec_bind (fp_mul ha3 hb3) fun p3 hp3 => ?_
  refine spec_bind (fp_add hp2 hp3) fun s1 hs1 => ?_
  refine spec_bind (fp_mul seven hs1) fun s2 hs2 => ?_
  refine spec_bind (fp_add hp1 hs2) fun r0 hr0 => ?_
  refine spec_bind (ha.index (i := 0#usize) (by decide)) fun a4 ha4 => ?_
  refine spec_bind (hb.index (i := 1#usize) (by decide)) fun b4 hb4 => ?_
  refine spec_bind (fp_mul ha4 hb4) fun p4 hp4 => ?_
  refine spec_bind (ha.index (i := 1#usize) (by decide)) fun a5 ha5 => ?_
  refine spec_bind (hb.index (i := 0#usize) (by decide)) fun b5 hb5 => ?_
  refine spec_bind (fp_mul ha5 hb5) fun p5 hp5 => ?_
  refine spec_bind (fp_add hp4 hp5) fun s3 hs3 => ?_
  refine spec_bind (ha.index (i := 2#usize) (by decide)) fun a6 ha6 => ?_
  refine spec_bind (hb.index (i := 2#usize) (by decide)) fun b6 hb6 => ?_
  refine spec_bind (fp_mul ha6 hb6) fun p6 hp6 => ?_
  refine spec_bind (fp_mul seven hp6) fun s4 hs4 => ?_
  refine spec_bind (fp_add hs3 hs4) fun r1 hr1 => ?_
  refine spec_bind (ha.index (i := 0#usize) (by decide)) fun a7 ha7 => ?_
  refine spec_bind (hb.index (i := 2#usize) (by decide)) fun b7 hb7 => ?_
  refine spec_bind (fp_mul ha7 hb7) fun p7 hp7 => ?_
  refine spec_bind (ha.index (i := 1#usize) (by decide)) fun a8 ha8 => ?_
  refine spec_bind (hb.index (i := 1#usize) (by decide)) fun b8 hb8 => ?_
  refine spec_bind (fp_mul ha8 hb8) fun p8 hp8 => ?_
  refine spec_bind (fp_add hp7 hp8) fun s5 hs5 => ?_
  refine spec_bind (ha.index (i := 2#usize) (by decide)) fun a9 ha9 => ?_
  refine spec_bind (hb.index (i := 0#usize) (by decide)) fun b9 hb9 => ?_
  refine spec_bind (fp_mul ha9 hb9) fun p9 hp9 => ?_
  refine spec_bind (fp_add hs5 hp9) fun r2 hr2 => ?_
  exact (spec_ok _).2 (Elt.make (by rw [coords_mul]; exact hr0) (by rw [coords_mul]; exact hr1) (by rw [coords_mul]; exact hr2))
theorem f3_scale (ha : Elt a x) (hs : Word s t) : field.F3.scale a s ⦃ r => Elt r (x * algebraMap Fp F t) ⦄ := by
  unfold field.F3.scale
  refine spec_bind (ha.index (i := 0#usize) (by decide)) fun a0 ha0 => ?_
  refine spec_bind (fp_mul ha0 hs) fun r0 hr0 => ?_
  refine spec_bind (ha.index (i := 1#usize) (by decide)) fun a1 ha1 => ?_
  refine spec_bind (fp_mul ha1 hs) fun r1 hr1 => ?_
  refine spec_bind (ha.index (i := 2#usize) (by decide)) fun a2 ha2 => ?_
  refine spec_bind (fp_mul ha2 hs) fun r2 hr2 => ?_
  exact (spec_ok _).2 (Elt.make (by rw [coords_mul_algebraMap]; exact hr0) (by rw [coords_mul_algebraMap]; exact hr1)
    (by rw [coords_mul_algebraMap]; exact hr2))
end Cubic

section Secrets
variable {T : Type}
theorem secret_new (i : secret.Wipe T) (v : T) : secret.Secret.new i v = ok v := rfl
theorem secret_deref (i : secret.Wipe T) (v : T) : secret.Secret.Insts.CoreOpsDerefDeref.deref i v = ok v := rfl
variable [X : moulin_unaided.Ext]
theorem secret_push (i : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (a : T) (h : v.val.length < Usize.max) :
    secret.SecretVec.push i v a ⦃ r => r.val = v.val ++ [a] ⦄ := by
  unfold secret.SecretVec.push
  rw [show secret.SecretVec.room i v 1#usize = ok v from rfl, bind_tc_ok]
  exact spec_bind (alloc.vec.Vec.push_spec v a h) fun r hr => (spec_ok _).2 hr
/-- The values are copied, so the type's clone must be the identity. -/
theorem secret_extend (i : zeroize.DefaultIsZeroes T) (hc : ∀ a, i.coremarkerCopyInst.cloneInst.clone a = ok a)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice i v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold secret.SecretVec.extend_from_slice
  dsimp only
  rw [show secret.SecretVec.room i v s.len = ok v from rfl, bind_tc_ok]
  exact spec_bind (extend_spec' _ hc v s h) fun r hr => (spec_ok _).2 hr
end Secrets
end Refine.MoulinUnaided
