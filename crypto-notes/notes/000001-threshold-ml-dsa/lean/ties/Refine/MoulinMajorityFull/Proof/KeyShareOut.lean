import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.LinkMath
import Refine.MoulinMajorityFull.Proof.WireBits
import Rust.MoulinMajorityFull.Funs.Link
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
open _root_.Rust MoulinMajority
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_majority_full

namespace Out
theorem len_k : fips.LEN_K ⦃ r => r.val = 1536 ⦄ := Fips.len_k_spec
theorem len_l : fips.LEN_L ⦃ r => r.val = 1280 ⦄ := Fips.len_l_spec
theorem size_le (h : Bool) {n : ℕ} (hn : n < 2 ^ 20) : 8 * Form.size [(h, n)] + 64 ≤ Usize.max ∧ 44 * n ≤ Usize.max := by
  have := Code.usize_big
  have : n * width h ≤ n * 44 := Nat.mul_le_mul_left _ (by cases h <;> decide)
  rw [Bits.size_one]; omega
theorem of_q (n : Usize) : wire.Vector.of field.Fq.Insts.Moulin_majority_fullFieldScalar n ⦃ v => FormIs v (true, n.val) ⦄ := Bits.of_q n
theorem of_p (n : Usize) : wire.Vector.of field.Fp.Insts.Moulin_majority_fullFieldScalar n ⦃ v => FormIs v (false, n.val) ⦄ := Bits.of_p n
theorem len_spec {v h n} (e : FormIs v (h, n)) (hn : n < 2 ^ 20) : wire.Vector.len v ⦃ r => r.val = Form.size [(h, n)] ⦄ :=
  Bits.form_len_spec e (by have := size_le h hn; omega)
theorem fits_spec {v h n} (e : FormIs v (h, n)) (hn : n < 2 ^ 20) (f : Slice wire.Vector) (hf : f.val = [v]) (b : Slice U8) :
    wire.fits f b ⦃ r => r = true ↔ ∃ x, bytes b.val = pack [(h, n)] x ⦄ := Bits.fits_forms f (hf ▸ .cons e .nil) (size_le h hn).1 b
theorem write_q {v : Slice U32} {n x} (h : HoldsQ v.val n x) (hn : n < 2 ^ 20) :
    wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar v ⦃ r => bytes r.val = pack [(true, n)] x ⦄ :=
  Bits.write_q h (by have := size_le true hn; omega)
theorem write_p {v : Slice U64} {n x} (h : HoldsP v.val n x) (hn : n < 2 ^ 20) :
    wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar v ⦃ r => bytes r.val = pack [(false, n)] x ⦄ := Bits.write_p h (size_le false hn).2
theorem length_of {b : Slice U8} {f x} (h : bytes b.val = pack f x) : b.val.length = Form.size f := by rw [← bytes_length, h, Byte.pack_length]
theorem read_q {b : Slice U8} {n x} (h : bytes b.val = pack [(true, n)] x) (hn : n < 2 ^ 20) :
    wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar b ⦃ r => HoldsQ r.val n x ⦄ :=
  spec_mono (Bits.read_q b (length_of h) (length_of h ▸ (size_le true hn).1)) fun _ e => Bits.holdsQ_pack.1 (h ▸ e)
theorem into_q {b : Slice U8} {n x} (h : bytes b.val = pack [(true, n)] x) (hn : n < 2 ^ 20) :
    wire.read_into field.Fq.Insts.Moulin_majority_fullFieldScalar b (alloc.vec.Vec.new _) ⦃ r => HoldsQ r.val n x ⦄ := read_q h hn
theorem into_p {b : Slice U8} {n x} (h : bytes b.val = pack [(false, n)] x) (hn : n < 2 ^ 20) :
    wire.read_into field.Fp.Insts.Moulin_majority_fullFieldScalar b (alloc.vec.Vec.new _) ⦃ r => HoldsP r.val n x ⦄ :=
  spec_mono (Bits.read_p b (length_of h) (length_of h ▸ (size_le false hn).1)) fun _ e => Bits.holdsP_pack.1 (h ▸ e)
theorem same_spec (a b : Slice U8) : link.same a b ⦃ r => r = true ↔ bytes a.val = bytes b.val ⦄ := by
  unfold link.same
  dsimp only
  split
  · exact (spec_ok _).2 (iff_of_false (by simp) fun e => by have := congrArg List.length e; simp only [bytes_length] at this; scalar_tac)
  have hl : a.val.length = b.val.length := by scalar_tac
  refine spec_bind (Pₘ := fun d => d = 0#u8 ↔ a.val = b.val) ?_ fun d hd => by
    simp only [Bits.black_box_eq, bind_tc_ok, spec_ok, decide_eq_true_eq, hd, bytes_inj]
  unfold link.same_loop
  refine loop.spec_decr_nat (fun s => a.val.length - s.2.val) (fun s => s.2.val ≤ a.val.length ∧
    (s.1 = 0#u8 ↔ a.val.take s.2.val = b.val.take s.2.val)) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨d, k⟩ ⟨h1, h2⟩
  unfold link.same_loop.body
  dsimp only at *
  by_cases hk : k.val < a.val.length
  · rw [if_pos (by scalar_tac)]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨k', ek⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [ek, List.take_succ_eq_append_getElem hk, List.take_succ_eq_append_getElem (hl ▸ hk), ← hx, ← hy,
      show ∀ l l' : List U8, l ++ [x] = l' ++ [y] ↔ l = l' ∧ x = y from fun _ _ => List.append_singleton_inj, ← h2]
    simp only [UScalar.eq_equiv_bv_eq]
    exact LinkMath.or_xor_eq_zero d.bv x.bv y.bv
  · rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 (by rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h2)
end Out
end Refine.MoulinMajorityFull
