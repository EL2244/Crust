import Rust.Gen.Funs
import Rust.Spec.Contracts
import Rust.Proof.Views

/-! Aeneas's lists as Verus's sequences, and what the functions outside the translation return. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

@[simp, scalar_tac_simps, grind =] theorem usz_toNat (x : Usize) : (usz x).toNat = x.val := by
  have : x.val < 2 ^ 64 := by
    have := x.hBounds; rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.numBits] <;> omega
  simp only [usz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

@[simp, scalar_tac_simps, grind =] theorem len_by8 (l : List U8) : Seq.len (by8 l) = l.length := by
  simp [by8, Seq.len]
@[simp, grind =] theorem by8_append (l m : List U8) : by8 (l ++ m) = Seq.add (by8 l) (by8 m) := by
  simp [by8, Seq.add]
theorem by8_inj {l m : List U8} (h : by8 l = by8 m) : l = m :=
  List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)) h
@[grind =] theorem by8_set (l : List U8) (i : Nat) (x : U8) :
    by8 (l.set i x) = Seq.update (by8 l) i x.bv := by
  simp [by8, Seq.update, List.map_set]
@[grind =] theorem by8_replicate (n : Nat) (x : U8) :
    by8 (List.replicate n x) = Seq.new n fun _ => x.bv := by
  simp only [by8, Seq.new, List.map_replicate, List.map_const', List.length_range]

@[simp, scalar_tac_simps, grind =] theorem len_by64 (l : List U64) : Seq.len (by64 l) = l.length := by
  simp [by64, Seq.len]
@[simp, grind =] theorem by64_append (l m : List U64) : by64 (l ++ m) = Seq.add (by64 l) (by64 m) := by
  simp [by64, Seq.add]
theorem by64_inj {l m : List U64} (h : by64 l = by64 m) : l = m :=
  List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)) h
@[grind =] theorem by64_set (l : List U64) (i : Nat) (x : U64) :
    by64 (l.set i x) = Seq.update (by64 l) i x.bv := by
  simp [by64, Seq.update, List.map_set]
@[grind =] theorem by64_replicate (n : Nat) (x : U64) :
    by64 (List.replicate n x) = Seq.new n fun _ => x.bv := by
  simp only [by64, Seq.new, List.map_replicate, List.map_const', List.length_range]

variable [Unspecified]

@[grind =] theorem by8_take (l : List U8) {n : Nat} (h : n ≤ l.length) :
    by8 (l.take n) = Seq.take (by8 l) n := by
  simp [Seq.take, Seq.subrange, by8, h, List.map_take]
@[grind =] theorem by8_drop (l : List U8) {n : Nat} (h : n ≤ l.length) :
    by8 (l.drop n) = Seq.skip (by8 l) n := by
  simp [Seq.skip, Seq.subrange, Seq.len, by8, h, List.map_drop, List.take_of_length_le]
theorem index_by8 (l : List U8) (i : Nat) (h : i < l.length) : Seq.index (by8 l) i = l[i].bv := by
  rw [Seq.index_lt _ (by omega) (by simpa [by8] using h)]; simp [by8]
theorem bv_getElem8 (l : List U8) (i : Nat) (h : i < l.length) : l[i].bv = Seq.index (by8 l) i :=
  (index_by8 l i h).symm
grind_pattern bv_getElem8 => by8 l, l[i]

@[grind =] theorem by64_take (l : List U64) {n : Nat} (h : n ≤ l.length) :
    by64 (l.take n) = Seq.take (by64 l) n := by
  simp [Seq.take, Seq.subrange, by64, h, List.map_take]
@[grind =] theorem by64_drop (l : List U64) {n : Nat} (h : n ≤ l.length) :
    by64 (l.drop n) = Seq.skip (by64 l) n := by
  simp [Seq.skip, Seq.subrange, Seq.len, by64, h, List.map_drop, List.take_of_length_le]
theorem index_by64 (l : List U64) (i : Nat) (h : i < l.length) : Seq.index (by64 l) i = l[i].bv := by
  rw [Seq.index_lt _ (by omega) (by simpa [by64] using h)]; simp [by64]
theorem bv_getElem64 (l : List U64) (i : Nat) (h : i < l.length) : l[i].bv = Seq.index (by64 l) i :=
  (index_by64 l i h).symm
grind_pattern bv_getElem64 => by64 l, l[i]

/-! ## Outside the translation -/

@[step] theorem as_slice_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.as_slice A v ⦃ s => s.val = v.val ⦄ := by
  simp [alloc.vec.Vec.as_slice, alloc.vec.Vec.val]
@[step] theorem as_mut_slice_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.as_mut_slice A v ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := by
  simp [alloc.vec.Vec.as_mut_slice, alloc.vec.Vec.val]
@[step] theorem dit_spec : cpu.DitGuard.new ⦃ _ => True ⦄ := by simp [cpu.DitGuard.new]
@[step] theorem begin_spec : secret.Operation.begin ⦃ _ => True ⦄ := by simp [secret.Operation.begin]
@[step] theorem steady_spec : frodo.kernel.SteadyMultiply.begin ⦃ _ => True ⦄ := by
  simp [frodo.kernel.SteadyMultiply.begin]
@[step] theorem barrier_spec (x : U64) : ct.barrier.value_barrier_u64 x ⦃ y => y = x ⦄ := by
  simp [ct.barrier.value_barrier_u64]
@[step] theorem fenced_u64_spec (x : U64) : ct.barrier.fenced_u64 x ⦃ y => y = x ⦄ := by
  simp [ct.barrier.fenced_u64]
@[step] theorem declassify_word_spec (x : U64) : ct.audit.declassify_word x ⦃ y => y = x ⦄ := by
  simp [ct.audit.declassify_word]
@[step] theorem declassify_spec (x : Aeneas.Std.Slice U8) : ct.audit.declassify x ⦃ _ => True ⦄ := by
  simp [ct.audit.declassify]
@[step] theorem wipe_spec (s : Aeneas.Std.Slice U8) :
    secret.wipe_bytes s ⦃ t => t.val = List.replicate s.val.length 0#u8 ⦄ := by
  simp [secret.wipe_bytes]

variable [o : Outside]

/-- The engine holds the variants that were chosen. -/
def Engine.chosen (e : fastfrodo.frodo.hash.Engine) : Prop := e.form = o.form ∧ e.perm = .Kernel o.permutation

@[step] theorem detect_spec : frodo.kernel.detect ⦃ f => f = o.form ⦄ := by simp [frodo.kernel.detect]
@[step] theorem keccak_detect_spec : sha3.keccak_detect ⦃ p => p = .Kernel o.permutation ⦄ := by simp [sha3.keccak_detect]
@[step] theorem address_spec (s : Aeneas.Std.Slice U8) : frodo.buf.address s ⦃ _ => True ⦄ := by
  simp [frodo.buf.address]

attribute [step] Contracts.sample Contracts.aes_as Contracts.aes_sa Contracts.sponge2 Contracts.shake_rows Contracts.rows_as Contracts.rows_sa Contracts.prepare Contracts.sa_tile Contracts.as_tile Contracts.table_rows_as Contracts.table_rows_sa Contracts.squeeze_rows Contracts.kernel_permute Contracts.kernel_permute_pair

end FrodoAsm.Verus.Kem
