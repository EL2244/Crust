import Refine.MoulinCore.Proof.Fips.Pure
import Refine.MoulinCore.Proof.Gauss.DrawBase
import Refine.MoulinCore.Proof.Gauss.ScanSmall
import Refine.MoulinCore.Proof.Hadamard.Layer
import Refine.MoulinCore.Proof.Pack.Base
import Refine.MoulinCore.Proof.Pack.Wide
import Refine.MoulinCore.Proof.Pick.Pure
import Refine.MoulinCore.Proof.Statistic.Math
import Refine.MoulinCore.Proof.Stream.Draws
import Refine.MoulinCore.Statement.Further
import Refine.MoulinCore.Statement.Joined
import Refine.MoulinCore.Statement.Standard
open Refine.Moulin.Circ MoulinMajority
noncomputable section
namespace Refine.MoulinCore
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core Refine.Moulin Refine.Moulin.Circ
open Rust (ints nats)

theorem three_at {x : field.F3} {u v w} (h : x.val = [u, v, w]) : x.index_usize 0#usize = ok u ∧ x.index_usize 1#usize = ok v ∧
    x.index_usize 2#usize = ok w := by
  simp [Array.index_usize, h]
theorem neg_fp (x : U64) (a : Moulin.Fp) (h : Fp1 x a) : field.Fp.Insts.CoreOpsArithNegFp.neg x ⦃ r => Fp1 r (-a) ⦄ := h.2 ▸ fp_neg_spec x h.1
theorem cubic : Cubic := by
  have seven : Fp1 7#u64 7 := ⟨by decide, rfl⟩
  refine ⟨⟨⟨_, _, _, by unfold field.F3.ZERO; rfl, zero_fp, zero_fp, zero_fp⟩, ?_, fun s t h => (spec_ok _).2 ⟨_, _, _, rfl, h, zero_fp, zero_fp⟩⟩,
    ?_, ?_⟩
  · unfold field.F3.ONE; exact (spec_ok _).2 ⟨_, _, _, rfl, one_fp, zero_fp, zero_fp⟩
  · rintro x a b c s t ⟨u, v, w, e, h1, h2, h3⟩ hs
    obtain ⟨i0, i1, i2⟩ := three_at e
    refine ⟨?_, ?_⟩
    · simp only [field.F3.Insts.CoreOpsArithNegF3.neg, i0, i1, i2, bind_tc_ok]
      exact spec_bind (neg_fp _ _ h1) fun _ a => spec_bind (neg_fp _ _ h2) fun _ b => spec_bind (neg_fp _ _ h3) fun _ c =>
        (spec_ok _).2 ⟨_, _, _, rfl, a, b, c⟩
    · simp only [field.F3.scale, i0, i1, i2, bind_tc_ok]
      exact spec_bind (mul_spec _ _ _ _ h1 hs) fun _ a => spec_bind (mul_spec _ _ _ _ h2 hs) fun _ b => spec_bind (mul_spec _ _ _ _ h3 hs) fun _ c =>
        (spec_ok _).2 ⟨_, _, _, rfl, a, b, c⟩
  · rintro x a b c y d e f ⟨u, v, w, ex, h1, h2, h3⟩ ⟨u', v', w', ey, g1, g2, g3⟩
    obtain ⟨i0, i1, i2⟩ := three_at ex
    obtain ⟨j0, j1, j2⟩ := three_at ey
    refine ⟨?_, ?_, ?_⟩
    · simp only [field.F3.Insts.CoreOpsArithAddF3F3.add, i0, i1, i2, j0, j1, j2, bind_tc_ok]
      exact spec_bind (Circ.add_spec _ _ _ _ h1 g1) fun _ a => spec_bind (Circ.add_spec _ _ _ _ h2 g2) fun _ b => spec_bind (Circ.add_spec _ _ _ _ h3 g3) fun _ c =>
        (spec_ok _).2 ⟨_, _, _, rfl, a, b, c⟩
    · simp only [field.F3.Insts.CoreOpsArithSubF3F3.sub, i0, i1, i2, j0, j1, j2, bind_tc_ok]
      exact spec_bind (sub_spec _ _ _ _ h1 g1) fun _ a => spec_bind (sub_spec _ _ _ _ h2 g2) fun _ b => spec_bind (sub_spec _ _ _ _ h3 g3) fun _ c =>
        (spec_ok _).2 ⟨_, _, _, rfl, a, b, c⟩
    · simp only [field.F3.Insts.CoreOpsArithMulF3F3.mul, i0, i1, i2, j0, j1, j2, bind_tc_ok]
      exact spec_bind (mul_spec _ _ _ _ h1 g1) fun _ p => spec_bind (mul_spec _ _ _ _ h2 g3) fun _ p1 => spec_bind (mul_spec _ _ _ _ h3 g2) fun _ p2 =>
        spec_bind (Circ.add_spec _ _ _ _ p1 p2) fun _ p3 => spec_bind (mul_spec _ _ _ _ seven p3) fun _ p4 => spec_bind (Circ.add_spec _ _ _ _ p p4) fun _ a =>
        spec_bind (mul_spec _ _ _ _ h1 g2) fun _ q => spec_bind (mul_spec _ _ _ _ h2 g1) fun _ q1 => spec_bind (Circ.add_spec _ _ _ _ q q1) fun _ q2 =>
        spec_bind (mul_spec _ _ _ _ h3 g3) fun _ q3 => spec_bind (mul_spec _ _ _ _ seven q3) fun _ q4 => spec_bind (Circ.add_spec _ _ _ _ q2 q4) fun _ b =>
        spec_bind (mul_spec _ _ _ _ h1 g3) fun _ r => spec_bind (mul_spec _ _ _ _ h2 g2) fun _ r1 => spec_bind (Circ.add_spec _ _ _ _ r r1) fun _ r2 =>
        spec_bind (mul_spec _ _ _ _ h3 g1) fun _ r3 => spec_bind (Circ.add_spec _ _ _ _ r2 r3) fun _ c => (spec_ok _).2 ⟨_, _, _, rfl, a, b, c⟩
theorem words : Words := by
  letI := Keccak.standard
  have cut (v : pack.Vector) (h : 0 < v.count.val) : v.count.val * v.bits.val = v.bits.val * (v.count.val - 1) + v.bits.val := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h, Nat.mul_comm]
  refine ⟨Bits.write_words_spec, fun v y hb h => Bits.read_words_spec v y hb ?_, Bits.write_wide_spec,
    fun v y hl hb h => Bits.read_wide_spec v y hl hb ?_, fun _ _ => rfl⟩ <;> unfold Bits.lenOf at h <;>
    rcases Nat.eq_zero_or_pos v.count.val with z | z
  · simp [z]
  · have := cut v z; omega
  · exact .inl z
  · have := cut v z; omega
theorem ints_iff {l : List I64} {n : ℕ} {f : ℕ → ℤ} : Ints l n f ↔ ints l = (List.range n).map f := by
  refine ⟨fun h => List.ext_getElem (by simp [ints, h.1]) fun i h1 h2 => ?_, fun h => ⟨by simpa [ints] using congrArg List.length h, fun i hi => ?_⟩⟩
  · have hi : i < l.length := by simpa [ints] using h1
    simpa [ints, hi] using h.2 i (h.1 ▸ hi)
  · have hl : l.length = n := by simpa [ints] using congrArg List.length h
    simpa [ints, hi, hl] using congrArg (·[i]?) h
theorem singles (X : moulin_core.Ext) : Singles X :=
  ⟨⟨Scan.At, Scan.start_spec, fun s _ _ h => Scan.next_spec s h⟩, ⟨Scan.SmallAt, Scan.small_start_spec, fun s _ _ h => Scan.small_next_spec s h⟩,
    spec_mono table_spec fun _ h a ha => ints_iff.1 (h a ha), fun x n _ hn h hb =>
      spec_mono (sylvester_spec_of x (by omega) (Nat.dvd_mul_right ..) (ints_iff.2 h) hb) fun _ e => ints_iff.1 e⟩
theorem keys (X : moulin_core.Ext) : Keys X :=
  ⟨fun _ _ => Draw.fresh_spec, Draw.empty_spec, fun key word n hn _ e => e ▸
    ⟨fun j => Draw.stream_spec key word n j hn, fun law count a b _ => Draw.wide_spec key word n law count hn a b⟩⟩
theorem joined : Joined := by
  letI := Keccak.standard
  have reads {t g} (h : Starts t g) : t.Reads g 0 := fun i hi => by rw [Nat.zero_add] at hi ⊢; exact h i hi
  refine ⟨fun _ _ _ H => Fips.verify_pure H, fun _ _ _ r H A mu w => Steer.steer_pure r H A mu w, Steer.modq_shiftInt, fun _ _ => rfl,
    fun t d c τ o => ?_, fun _ _ _ _ k h a b => (reads h).drawn a b k, fun _ _ _ _ h a b => Draw.gaOf_eq (fun j hj => reads (h j hj)) a b,
    fun k hk => (Run.c_eq k hk).symm, rfl, Bits.pack_one, fun h n y hl i hi => ?_⟩
  · rw [Gate.gvPoint_eq, show 3072 = 2816 + 256 from rfl, Finset.sum_range_add,
      Finset.sum_congr rfl fun n hn => by rw [Gate.gateOf, if_pos (Finset.mem_range.1 hn)],
      Finset.sum_congr (s₁ := Finset.range 256) rfl fun n _ => by rw [Gate.gateOf, if_neg (by omega), Nat.add_sub_cancel_left]]
  · have l : i < (Bits.taken (width h) n y).length := by simpa [Bits.taken] using hi
    rw [Bits.taken_unpack h hl l, List.getD_eq_getElem _ _ l]
end Refine.MoulinCore
