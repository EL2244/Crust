import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.Bits
import Refine.MoulinHelped.Core.Proof.Fips.BitsRead
import Refine.MoulinHelped.Core.Proof.Stream.Draw
open Common
/-! # The calls that fips.rs makes into fields, streams and packing -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core

theorem of_ok {r : U32} {x : Fq} (h : FqOk r ∧ fqOf r = x) : r.val = x.val := by rw [← h.2, fqOf, ZMod.val_cast_of_lt h.1]
theorem ok_of {a : U32} {x : Fq} (h : a.val = x.val) : FqOk a ∧ fqOf a = x :=
  ⟨h.trans_lt x.val_lt, by rw [fqOf, h, ZMod.natCast_zmod_val]⟩
theorem reduce_spec (x : U64) : field.Fq.reduce x ⦃ r => r.val = (x.val : Fq).val ⦄ := spec_mono (fq_reduce_spec x) fun _ => of_ok
theorem from_spec (x : I64) : field.Fq.from_i64 x ⦃ r => r.val = (x.val : Fq).val ⦄ := spec_mono (fq_from_i64_spec x) fun _ => of_ok
theorem add_spec {a b : U32} {x y : Fq} (ha : a.val = x.val) (hb : b.val = y.val) :
    field.Fq.Insts.CoreOpsArithAddFqFq.add a b ⦃ r => r.val = (x + y).val ⦄ :=
  spec_mono (fq_add_spec a b (ok_of ha).1 (ok_of hb).1) fun _ h => of_ok ((ok_of ha).2 ▸ (ok_of hb).2 ▸ h)
theorem sub_spec {a b : U32} {x y : Fq} (ha : a.val = x.val) (hb : b.val = y.val) :
    field.Fq.Insts.CoreOpsArithSubFqFq.sub a b ⦃ r => r.val = (x - y).val ⦄ :=
  spec_mono (fq_sub_spec a b (ok_of ha).1 (ok_of hb).1) fun _ h => of_ok ((ok_of ha).2 ▸ (ok_of hb).2 ▸ h)
theorem mul_spec {a b : U32} {x y : Fq} (ha : a.val = x.val) (hb : b.val = y.val) :
    field.Fq.Insts.CoreOpsArithMulFqFq.mul a b ⦃ r => r.val = (x * y).val ⦄ :=
  spec_mono (fq_mul_spec a b (ok_of ha).1 (ok_of hb).1) fun _ h => of_ok ((ok_of ha).2 ▸ (ok_of hb).2 ▸ h)

/-- A stream gives its first candidate below q. -/
theorem value_spec {s : hash.Stream} {t : Xof} (h : StreamIs s t) {j : ℕ} (hj : j < 1026) (low : t.word' 23 3 j < q)
    (high : ∀ i < j, q ≤ t.word' 23 3 i) : hash.Stream.value field.Fq.Insts.Moulin_coreFieldScalar s ⦃ r =>
      r.1.val = t.word' 23 3 j ∧ StreamIs r.2 (t.past (3 * (j + 1))) ⦄ := by
  have e : ∃ i, t.word' 23 3 i < q := ⟨j, low⟩
  have f : Nat.find e = j := (Nat.find_eq_iff e).2 ⟨low, fun i hi => (high i hi).not_gt⟩
  refine spec_mono (Helped.value_spec fqLaws h (bits := 23) (w := 3) (by decide +kernel) rfl (.inl rfl) e (by rw [f]; scalar_tac)) fun r hr => ?_
  rw [f] at hr
  exact ⟨(of_ok ⟨hr.1, hr.2.1⟩).trans (ZMod.val_cast_of_lt low), hr.2.2⟩

/-- Words are written as BitPack writes them. -/
theorem pack_spec {n : ℕ} (c : Usize) (b : U32) (out : alloc.vec.Vec U8) {v : Slice U64} {x : Fin n → ℕ} (hv : nats v.val = .ofFn x)
    (hc : c.val = n) (hb : b.val ≤ 20) (hn : n ≤ 1536) (ho : out.val.length ≤ 48) (h : n * b.val % 8 = 0)
    (hx : ∀ i, x i < 2 ^ b.val) : pack.Vector.write_words ⟨c, b, 0#u64⟩ out v ⦃ r => Rust.bytes r.val = Rust.bytes out.val ++ bitPack b.val x ⦄ := by
  have big : n * b.val ≤ 1536 * 20 := Nat.mul_le_mul hn hb
  have top : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  subst hc
  refine spec_mono (Bits.write_words_spec _ out v (by dsimp only; omega) (by simpa using congrArg List.length hv)
    (fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hv ▸ hy); exact hx i) (by dsimp only; omega) (by dsimp only; omega)) fun r hr => ?_
  rw [hr, hv, Bits.wrote, List.length_ofFn, Bits.packed_ofFn, Bits.le_ofFn, Nat.mul_comm b.val,
    show (c.val * b.val + 7) / 8 = c.val * b.val / 8 by omega, bitPack]
/-- Words are read back from their bits. -/
theorem unpack_spec {n : ℕ} (c : Usize) (b : U32) (s : Slice U8) (hc : c.val = n) (hb : b.val ≤ 20) (hn : n ≤ 1536)
    (hs : 8 * s.val.length = n * b.val) : pack.Vector.read_words ⟨c, b, 0#u64⟩ s ⦃ r => nats r.val =
      .ofFn fun i : Fin n => Nat.ofDigits 256 ((Rust.bytes s.val).map Fin.val) / 2 ^ (b.val * i.val) % 2 ^ b.val ⦄ := by
  have big : n * b.val ≤ 1536 * 20 := Nat.mul_le_mul hn hb
  have top : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have last : b.val * (n - 1) ≤ n * b.val := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left _ (by omega)
  subst hc
  exact Bits.read_words_spec _ s (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
end Refine.Helped.Fips
