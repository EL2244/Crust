import Rust.Proof.Code.Buf
import Rust.Proof.Code.Codec
import Rust.Proof.Code.Hash
import Rust.Proof.Code.Params
import Rust.Proof.Code.Kernels
import Rust.Proof.Code.Window
import Rust.Proof.Math.Tail
import Rust.Proof.Math.Params

/-! The functions of frodo::tiles meet their Verus contracts. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

@[step] theorem frodo.tiles.working_spec (pair : Aeneas.Std.Array Std.U64 50#usize) (first : Bool) (second : Bool)  :
    fastfrodo.frodo.tiles.working pair first second ⦃ r back =>
      (by64 r.val) = Seq.subrange (by64 pair.val) (if first = true then 0 else 25) (if second = true then 50 else 25) ∧
      r.length = (if second = true then 50 else 25) - (if first = true then 0 else 25) ∧
      (∀ r' : (Aeneas.Std.Slice Std.U64), r'.length = r.length → (by64 (back r').val) = Seq.add (Seq.add (Seq.subrange (by64 pair.val) 0 (if first = true then 0 else 25)) (by64 r'.val)) (Seq.subrange (by64 pair.val) (if second = true then 50 else 25) 50)) ⦄ := by
  unfold fastfrodo.frodo.tiles.working
  have hp : Seq.len (by64 pair.val) = 50 := by simp
  step as ⟨s, back0, hs, hb⟩
  subst hb
  have hl : s.length = 50 := by scalar_tac
  cases first <;> cases second <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok] <;>
    step with split64_mut as ⟨front, s1, back, a1, a2, a3, a4, a5⟩ <;>
    step with split64_mut as ⟨s2, r, back1, b1, b2, b3, b4, b5⟩ <;>
    rw [hs] at a3 a4 <;>
    refine ⟨by rw [b4, a3, skip_take _ (by omega) (by omega) (by omega)]; rfl, by scalar_tac, fun t ht => ?_⟩ <;>
    obtain ⟨e1, l1⟩ := b5 s2 t b1 (by scalar_tac) <;>
    obtain ⟨e2, l2⟩ := a5 _ s1 (l1.trans a1) a2 <;>
    rw [from_slice64 _ _ (by scalar_tac), e2, e1, b3, a3, a4] <;>
    rw [take_take _ (by omega) (by omega) (by omega), skip_eq_sub, hp] <;> rfl

@[step] theorem frodo.tiles.sa_step_spec (layout : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.Layout) (out : Aeneas.Std.Slice Std.U8) (table : Aeneas.Std.Slice Std.U8) (rk : Aeneas.Std.Array Std.U8 176#usize) (n : Std.Usize) (first : Std.Usize) (pair : Aeneas.Std.Array Std.U64 50#usize) (squeezing : Bool) (absorbing : Bool) (s : Seq u8)
    (hc1 : Chosen.layout layout)
    (h1 : valid_n n.val)
    (h2 : (Seq.len (by8 table.val) : Int) = 32 * (n.val : Int) + 256)
    (h3 : (Seq.len s : Int) = 16 * (n.val : Int))
    (h4 : all_small s)
    (h5 : holds_operand (vLayout layout) (by8 table.val) s n.val)
    (h6 : holds_terms (vLayout layout) (by8 table.val) (by8 rk.val) false n.val)
    (h7 : (Seq.len (by8 out.val) : Int) = 16 * (n.val : Int))
    (h8 : first.val % 8 = 0)
    (h9 : first.val < n.val)
    (h10 : tiles_below n.val (aes_matrix (by8 rk.val)) s (by8 out.val) (first.val : Int)) :
    fastfrodo.frodo.tiles.sa_step layout out table rk n first pair squeezing absorbing ⦃ out' table' pair' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      Seq.len (by8 table'.val) = Seq.len (by8 table.val) ∧
      holds_operand (vLayout layout) (by8 table'.val) s n.val ∧
      holds_terms (vLayout layout) (by8 table'.val) (by8 rk.val) false n.val ∧
      tiles_below n.val (aes_matrix (by8 rk.val)) s (by8 out'.val) ((first.val : Int) + 8) ∧
      group (by64 pair'.val) 0 = (if squeezing = true then keccak_p (group (by64 pair.val) 0) else group (by64 pair.val) 0) ∧
      group (by64 pair'.val) 1 = (if absorbing = true then keccak_p (group (by64 pair.val) 1) else group (by64 pair.val) 1) ⦄ := by
  unfold fastfrodo.frodo.tiles.sa_step
  have := small_len
  have hp : Seq.len (by64 pair.val) = 50 := by simp
  have hn : first.val + 8 ≤ n.val := by unfold valid_n at h1; omega
  step as ⟨i, hi⟩
  step with split8_mut as ⟨s0, tile, back, a1, a2, a3, a4, a5⟩ by ar
  step with split8_mut as ⟨tile1, s1, back1, b1, b2, b3, b4, b5⟩ by ar
  obtain ⟨hw, hb⟩ := win8 (by ar) a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  step as ⟨states, wb, c1, c2, c3⟩
  step with Contracts.sa_tile layout tile1 table rk n first states s hc1 (by
    simp only [sa_tile.requires, usz_toNat]
    refine ⟨h1, h2, h3, h4, h5, h6, by ar, h8, h9, ?_⟩
    rw [len_by64]; cases squeezing <;> cases absorbing <;> simp at c2 <;> scalar_tac) as ⟨tile2, table1, states1, k⟩
  simp only [sa_tile.ensures, usz_toNat] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  obtain ⟨e, l⟩ := hb tile2 (by ar)
  have hpair := lemma_pair (by64 pair.val) (by64 states1.val) _ squeezing absorbing hp
    ⟨c1 ▸ k7, c3 states1 (by ar)⟩
  refine ⟨by ar, k2, k3, k4, ?_, hpair.1, hpair.2⟩
  refine lemma_tiles_next _ _ _ (by8 out.val) _ _ (by8 tile2.val) (by omega) (by omega) k1 (by omega) ?_ h10 k5
  rw [e, hi, this]; push_cast; rfl

@[step] theorem frodo.tiles.give_block_spec (pair : Aeneas.Std.Array Std.U64 50#usize) (stream : Aeneas.Std.Slice Std.U8) (written : Std.Usize) (rate : Std.Usize)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : (written.val : Int) + (rate.val : Int) ≤ (Seq.len (by8 stream.val) : Int)) :
    fastfrodo.frodo.tiles.give_block pair stream written rate ⦃ stream' =>
      (by8 stream'.val) = Seq.add (Seq.add (Seq.take (by8 stream.val) (written.val : Int)) (state_bytes (group (by64 pair.val) 0) rate.val)) (Seq.skip (by8 stream.val) ((written.val : Int) + (rate.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.tiles.give_block
  step with split8_mut as ⟨s0, block, back, a1, a2, a3, a4, a5⟩ by ar
  step with split8_mut as ⟨block1, s1, back1, b1, b2, b3, b4, b5⟩ by ar
  obtain ⟨hw, hb⟩ := win8 (by ar) a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  step as ⟨s2, hs⟩
  step with split64 as ⟨x, x', c1, c2, c3, c4⟩ by ar
  step with frodo.hash.store_whole_block_spec as ⟨block2, d⟩ by ar
  have hl : block2.length = rate.val := by
    have := congrArg Seq.len d
    simp only [state_bytes, Seq.len_new, len_by8] at this; scalar_tac
  rw [(hb block2 hl).1, d, c3, group0, len_by8, show block1.val.length = rate.val from b1]
  simp [hs]

@[step] theorem frodo.tiles.take_block_spec (pair : Aeneas.Std.Array Std.U64 50#usize) (input : Aeneas.Std.Slice Std.U8) (read : Std.Usize) (rate : Std.Usize)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : (read.val : Int) + (rate.val : Int) ≤ (Seq.len (by8 input.val) : Int)) :
    fastfrodo.frodo.tiles.take_block pair input read rate ⦃ pair' =>
      group (by64 pair'.val) 0 = group (by64 pair.val) 0 ∧
      group (by64 pair'.val) 1 = xor_block (group (by64 pair.val) 1) (Seq.subrange (by8 input.val) (read.val : Int) ((read.val : Int) + (rate.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.tiles.take_block
  have hp : Seq.len (by64 pair.val) = 50 := by simp
  step with split8 as ⟨x0, block, a1, a2, a3, a4⟩ by ar
  step with split8 as ⟨block1, x1, b1, b2, b3, b4⟩ by ar
  have hw := read8 (by ar) a4 b3
  step as ⟨s, back0, hs, hb⟩
  subst hb
  step with split64_mut as ⟨s1, y, back, c1, c2, c3, c4, c5⟩ by ar
  step with frodo.hash.add_whole_block_spec as ⟨y1, d⟩ by ar
  have hl : Seq.len (by64 y1.val) = 25 := by rw [d]; simp [xor_block, Seq.len_new]
  obtain ⟨e, l⟩ := c5 s1 y1 c1 (by ar)
  rw [from_slice64 _ _ (by scalar_tac), e]
  obtain ⟨g0, g1⟩ := group_add (by64 s1.val) (by64 y1.val) (by ar) hl
  rw [g0, g1, d, c3, c4, hs, hw, group0, group1 _ hp]
  exact ⟨rfl, rfl⟩

@[step] theorem frodo.tiles.join_spec (pair : Aeneas.Std.Array Std.U64 50#usize) (x : Aeneas.Std.Array Std.U64 25#usize) (y : Aeneas.Std.Array Std.U64 25#usize)  :
    fastfrodo.frodo.tiles.join pair x y ⦃ pair' =>
      group (by64 pair'.val) 0 = (by64 x.val) ∧
      group (by64 pair'.val) 1 = (by64 y.val) ⦄ := by
  unfold fastfrodo.frodo.tiles.join
  step as ⟨s, back0, hs, hb⟩
  subst hb
  step with split64_mut as ⟨s1, y1, back, c1, c2, c3, c4, c5⟩ by ar
  step as ⟨s2, h2⟩
  step as ⟨f, hf⟩ by ar
  step as ⟨s3, h3⟩
  step as ⟨g, hg⟩ by ar
  obtain ⟨e, l⟩ := c5 f g (by ar) (by ar)
  rw [from_slice64 _ _ (by scalar_tac), e]
  have := group_add (by64 x.val) (by64 y.val) (by simp) (by simp)
  simpa [hf, hg, h2, h3] using this

/-- The invariant of the loop of `mul_sa`. -/
def SaInv (layout : Layout) (rk s : Seq u8) (n r len : Nat) (b a : Seq u64) (input out table stream : Seq u8)
    (pair : Seq u64) (written read first : Nat) : Prop :=
  first % 8 = 0 ∧ first ≤ n ∧ Seq.len out = 16 * n ∧ Seq.len table = 32 * n + 256 ∧
  holds_operand layout table s n ∧ holds_terms layout table rk false n ∧
  tiles_below n (aes_matrix rk) s out first ∧ Seq.len stream = len ∧ written ≤ len ∧
  has_given b r written (group pair 0) ∧ tiles_agree stream (squeezed b r len) 0 written ∧
  has_taken a r input read (group pair 1)

theorem frodo.tiles.mul_sa_loop_spec (layout : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.Layout)
    (out : Aeneas.Std.Slice U8) (rk : Aeneas.Std.Array U8 176#usize) (table stream input : Aeneas.Std.Slice U8)
    (n rt : Usize) (pair : Aeneas.Std.Array U64 50#usize) (written read first : Usize) (s : Seq u8) (len : Nat)
    (b a : Seq u64) (hc : Chosen.layout layout) (h1 : valid_n n.val) (h2 : rt.val = 136 ∨ rt.val = 168)
    (h3 : Seq.len s = 16 * n.val) (h4 : all_small s) (h5 : len ≤ 65536) (h6 : mod (len : Int) rt.val = 0)
    (h7 : Seq.len (by8 input.val) ≤ 65536) (h8 : mod (Seq.len (by8 input.val) : Int) rt.val = 0)
    (inv : SaInv (vLayout layout) (by8 rk.val) s n.val rt.val len b a (by8 input.val) (by8 out.val) (by8 table.val)
      (by8 stream.val) (by64 pair.val) written.val read.val first.val) :
    fastfrodo.frodo.tiles.mul_sa_loop layout out rk table stream input n rt pair written read first
      ⦃ out' table' stream' pair' written' read' =>
        SaInv (vLayout layout) (by8 rk.val) s n.val rt.val len b a (by8 input.val) (by8 out'.val) (by8 table'.val)
          (by8 stream'.val) (by64 pair'.val) written'.val read'.val n.val ⦄ := by
  unfold fastfrodo.frodo.tiles.mul_sa_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, f) => n.val - f.val)
    (inv := fun (o, t, st, p, w, rd, f) =>
      SaInv (vLayout layout) (by8 rk.val) s n.val rt.val len b a (by8 input.val) (by8 o.val) (by8 t.val)
        (by8 st.val) (by64 p.val) w.val rd.val f.val) _ _ _ _ inv
  clear inv out table stream pair written read first
  rintro ⟨out, table, stream, pair, written, read, first⟩ inv
  unfold fastfrodo.frodo.tiles.mul_sa_loop.body
  dsimp only
  split
  swap
  · simp only [WP.spec_ok]
    have : first.val = n.val := by have := inv.2.1; scalar_tac
    exact this ▸ inv
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := inv
  have hn : n.val ≤ 1344 := by unfold valid_n at h1; omega
  have tk := lemma_taken _ _ _ _ _ i12
  have hA : (if read < input.len then do
        let a2 ← fastfrodo.frodo.tiles.take_block pair input read rt
        let read2 ← read + rt
        ok (a2, read2, true)
      else ok (pair, read, false)) ⦃ a1 read1 absorbing =>
      group (by64 a1.val) 0 = group (by64 pair.val) 0 ∧
      has_taken a rt.val (by8 input.val) read1.val
        (if absorbing = true then keccak_p (group (by64 a1.val) 1) else group (by64 a1.val) 1) ⦄ := by
    split
    · have := (lemma_room read.val (Seq.len (by8 input.val)) rt.val (by omega) tk.2.1 h8).1 (by ar)
      step with frodo.tiles.take_block_spec pair input read rt h2 this as ⟨a2, c1, c2⟩
      step as ⟨read2, c3⟩ by ar
      refine ⟨c1, ?_⟩
      rw [c2, c3]; push_cast
      exact lemma_taken_next _ _ _ _ _ h2 i12 this
    · simp only [WP.spec_ok]; exact ⟨rfl, i12⟩
  step with hA as ⟨a1, read1, absorbing, c1, c2⟩
  step with frodo.tiles.sa_step_spec layout out table rk n first a1 _ absorbing s hc h1 (by omega) (by omega) h4 i5 i6
    (by omega) i1 (by scalar_tac) i7 as ⟨out1, table1, a2, d1, d2, d3, d4, d5, d6, d7⟩
  rw [← d7] at c2; rw [c1] at d6
  have hB : (if written < stream.len then do
        let stream2 ← fastfrodo.frodo.tiles.give_block a2 stream written rt
        let written2 ← written + rt
        ok (stream2, written2)
      else ok (stream, written)) ⦃ stream1 written1 =>
      Seq.len (by8 stream1.val) = len ∧ written1.val ≤ len ∧ has_given b rt.val written1.val (group (by64 a2.val) 0) ∧
      tiles_agree (by8 stream1.val) (squeezed b rt.val len) 0 written1.val ⦄ := by
    split
    · rename_i hw
      rw [if_pos (by simpa using hw)] at d6
      obtain ⟨g1, g2, g3⟩ := lemma_given_next b rt.val written.val _ len h2 i10 h6 (by ar)
      step with frodo.tiles.give_block_spec a2 stream written rt h2 (by omega) as ⟨stream2, e⟩
      step as ⟨written2, c3⟩ by ar
      have hl : Seq.len (state_bytes (group (by64 a2.val) 0) rt.val) = rt.val := Seq.len_new _ _
      have := lemma_agree_next (by8 stream.val) (by8 stream2.val) (squeezed b rt.val len) 0 written.val
        (state_bytes (group (by64 a2.val) 0) rt.val) (by omega) (by omega)
        (by rw [lemma_squeezed_len]; omega) i11 (by rw [hl, d6]; exact g3) (by rw [hl]; exact e)
      rw [hl] at this
      rw [c3, d6]; push_cast
      exact ⟨by rw [e, len_splice _ _ (by omega) (by omega) (by omega), i8], by omega, g2, this⟩
    · rename_i hw
      rw [if_neg (by simpa using hw)] at d6
      simp only [WP.spec_ok]; exact ⟨i8, i9, d6 ▸ i10, i11⟩
  step with hB as ⟨stream1, written1, e1, e2, e3, e4⟩
  step as ⟨first1, f1⟩
  refine ⟨⟨by omega, by unfold valid_n at h1; scalar_tac, by omega, by omega, d3, d4, ?_, e1, e2, e3, e4, c2⟩, by scalar_tac⟩
  rw [f1]; exact_mod_cast d5

@[step] theorem frodo.tiles.mul_sa_spec (engine : fastfrodo.frodo.hash.Engine) (layout : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.Layout) (set : fastfrodo.frodo.params.ParamSet) (out : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (rk : Aeneas.Std.Array Std.U8 176#usize) (table : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (stream : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 25#usize) (input : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (hc2 : Chosen.layout layout)
    (h1 : Seq.len (by8 out.val) = 16 * (params (vParamSet set)).n)
    (h2 : Seq.len (by8 s.val) = 16 * (params (vParamSet set)).n)
    (h3 : all_small (by8 s.val))
    (h4 : Seq.len (by8 table.val) = 32 * (params (vParamSet set)).n + 256)
    (h5 : mod (Seq.len (by8 stream.val) : Int) (rate (vParamSet set) : Int) = 0)
    (h6 : Seq.len (by8 stream.val) ≤ 65536)
    (h7 : mod (Seq.len (by8 input.val) : Int) (rate (vParamSet set) : Int) = 0)
    (h8 : Seq.len (by8 input.val) ≤ 65536) :
    fastfrodo.frodo.tiles.mul_sa engine layout set out s rk table b stream a input ⦃ out' table' b' stream' a' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      Seq.len (by8 table'.val) = Seq.len (by8 table.val) ∧
      is_sa true (params (vParamSet set)).n (aes_matrix (by8 rk.val)) (by8 s.val) (by8 out'.val) ∧
      holds_operand (vLayout layout) (by8 table'.val) (by8 s.val) (params (vParamSet set)).n ∧
      Seq.len (by8 stream'.val) = Seq.len (by8 stream.val) ∧
      (by8 stream'.val) = squeezed (by64 b.val) (rate (vParamSet set)) (Seq.len (by8 stream.val)) ∧
      (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) (rate (vParamSet set)) ⦄ := by
  unfold fastfrodo.frodo.tiles.mul_sa
  obtain ⟨p1, -, p3, -⟩ := set_facts (vParamSet set)
  step as ⟨n, hn⟩
  step as ⟨rt, hrt⟩
  rw [← hn] at p1 h1 h2 h4 ⊢
  rw [← hrt] at p3 h5 h7 ⊢
  step with Contracts.prepare layout table s rk n false hc2 (by
    simp only [prepare.requires, usz_toNat]; exact ⟨p1, by omega, by omega, h3⟩) as ⟨table1, k⟩
  simp only [prepare.ensures, usz_toNat] at k
  obtain ⟨k1, k2, k3⟩ := k
  step as ⟨pair, _⟩
  step as ⟨a1, j1, j2⟩
  step with frodo.tiles.mul_sa_loop_spec layout out rk table1 stream input n rt a1 0#usize 0#usize 0#usize (by8 s.val)
    (Seq.len (by8 stream.val)) (by64 b.val) (by64 a.val) hc2 p1 p3 h2 h3 h6 h5 h8 h7
    ⟨rfl, by simp, h1, by omega, k2, k3, (lemma_tiles_ends _ _ _ _).1, rfl, by simp,
      by rw [j1]; exact lemma_given_start _ _ p3, lemma_agree_empty _ _ _, by rw [j2]; exact lemma_taken_start _ _ _ p3⟩
    as ⟨out1, table2, stream1, a2, written, read, inv⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := inv
  have hp : Seq.len (by64 a2.val) = 50 := by simp
  step as ⟨s1, e1⟩
  step with split64 as ⟨x, y, c1, c2, c3, c4⟩ by ar
  step as ⟨s2, back2, e2, hb2⟩
  step as ⟨s3, e3⟩ by ar
  step as ⟨s4, back4, e4, hb4⟩
  step as ⟨s5, e5⟩ by ar
  subst hb2 hb4
  have gx : by64 (Aeneas.Std.Array.from_slice b s3).val = group (by64 a2.val) 0 := by
    rw [from_slice64 _ _ (by ar), e3, c3, e1, group0]; simp
  have gy : by64 (Aeneas.Std.Array.from_slice a s5).val = group (by64 a2.val) 1 := by
    rw [from_slice64 _ _ (by ar), e5, c4, e1, group1 _ hp]; simp
  have tk := lemma_taken _ _ _ _ _ i12
  have r1 := (lemma_room written.val _ rt.val (by omega) (lemma_given _ _ _ _ i10).1 h5).2
  have r2 := (lemma_room read.val _ rt.val (by omega) tk.2.1 h7).2
  step with split8_mut as ⟨s6, left, back, a1, a2', a3, a4, a5⟩ by ar
  have ll : (Seq.len (by8 left.val) : Int) = Seq.len (by8 stream.val) - written.val := by ar
  step with frodo.hash.squeeze_spec engine _ rt left hc1 p3 (by rw [ll]; exact r1) (by omega) as ⟨b2, left1, m1, m2, _⟩
  step with split8 as ⟨x0, unread, d1, d2, d3, d4⟩ by ar
  have lu : (Seq.len (by8 unread.val) : Int) = Seq.len (by8 input.val) - read.val := by ar
  step with frodo.hash.absorb_spec engine _ rt unread hc1 p3 (by rw [lu]; exact r2) (by omega) as ⟨a4', m3⟩
  obtain ⟨e, l⟩ := a5 s6 left1 a1 (by ar)
  refine ⟨by omega, by omega, (lemma_tiles_ends _ _ _ _).2 i7, i5, by ar, ?_, ?_⟩
  · rw [e, a3, ← i8]
    refine lemma_given_rest _ _ _ _ _ _ p3 (by omega) (i8 ▸ h5) i10 (i8 ▸ i11) ?_
    rw [m2, gx, i8, ← ll, asNat_natCast]
  · have := lemma_absorb_blocks_append (by64 a.val) (Seq.take (by8 input.val) read.val) (by8 unread.val) rt.val (by omega)
      (by rw [len_take _ (by omega) (by omega)]; exact tk.2.1)
    rw [d4, take_add_skip _ (by omega) (by omega)] at this
    rw [m3, gy, tk.2.2, d4, this]

@[step] theorem frodo.tiles.pack_rows_spec (set : fastfrodo.frodo.params.ParamSet) (pk : Aeneas.Std.Slice Std.U8) (filled : Std.Usize) (rows : Aeneas.Std.Slice Std.U8) (before : Seq u8) (after : Seq u8) (first : Int)
    (h1 : 0 ≤ first)
    (h2 : first + 8 ≤ ((params (vParamSet set)).n : Int))
    (h3 : Seq.len (by8 pk.val) = pk_len (params (vParamSet set)))
    (h4 : (filled.val : Int) = 16 + (if (params (vParamSet set)).log_q = 15 then 15 * first else 16 * first : Int))
    (h5 : 16 * first + 128 ≤ (Seq.len before : Int))
    (h6 : Seq.len (by8 rows.val) = 128)
    (h7 : after = Seq.add (Seq.add (Seq.take before (16 * first)) (by8 rows.val)) (Seq.skip before (16 * first + 128)))
    (h8 : packed_below (params (vParamSet set)) before (by8 pk.val) first) :
    fastfrodo.frodo.tiles.pack_rows set pk filled rows ⦃ pk' =>
      Seq.len (by8 pk'.val) = Seq.len (by8 pk.val) ∧
      Seq.take (by8 pk'.val) (filled.val : Int) = Seq.take (by8 pk.val) (filled.val : Int) ∧
      packed_below (params (vParamSet set)) after (by8 pk'.val) (first + 8) ⦄ := by
  unfold fastfrodo.frodo.tiles.pack_rows
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := set_facts (vParamSet set)
  have hfit : filled.val + c2_len (params (vParamSet set)) ≤ pk.length := by
    simp only [len_by8, packed_width] at *; split at h4 <;> simp_all only [↓reduceIte] <;> scalar_tac
  step with split8_mut as ⟨s0, out, back, a1, a2, a3, a4, a5⟩ by ar
  step as ⟨i, hi⟩
  step with split8_mut as ⟨out1, s1, back1, b1, b2, b3, b4, b5⟩ by ar
  obtain ⟨hw, hb⟩ := win8 (by ar) a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  step with frodo.codec.pack_spec set out1 rows 8 8 (by ar) (by ar) (by ar) as ⟨out2, d1, d2, d3⟩
  obtain ⟨e, l⟩ := hb out2 (by ar)
  have ho : Seq.len (by8 out2.val) = i.val := by ar
  refine ⟨by ar, by rw [e]; exact take_splice _ _ _ (by omega) (by omega) (by ar), ?_⟩
  refine lemma_packed_next _ before after (by8 pk.val) _ first filled.val (by8 out2.val) p2 h1 h4 (by omega)
    (by ar) (by rw [e, ho]) h5 (by rw [h7]; exact len_splice _ _ (by omega) h5 (by omega)) (by rw [h7]; exact take_splice _ _ _ (by omega) (by omega) (by omega)) h8 ?_
  have : Seq.subrange after (16 * first) (16 * first + 128) = by8 rows.val := by
    rw [h7]; exact mid_splice _ _ _ (by omega) (by omega) (by omega)
  rw [this]; exact d3

@[step] theorem frodo.tiles.add_noise_spec (rows : Aeneas.Std.Slice Std.U8) (tile : Aeneas.Std.Slice Std.U8) (cdf : Aeneas.Std.Array Std.U8 24#usize) (n : Nat) (raw : Seq u8) (first : Int)
    (h1 : 0 ≤ first)
    (h2 : first + 8 ≤ (n : Int))
    (h3 : 16 * n ≤ Seq.len raw)
    (h4 : Seq.len (by8 tile.val) = 128)
    (h5 : (by8 rows.val) = Seq.subrange raw (16 * first) (16 * first + 128))
    (h6 : ∀ (i : Int), 0 ≤ i ∧ i < 12 → word (by8 cdf.val) i ≤ 32767) :
    fastfrodo.frodo.tiles.add_noise rows tile cdf ⦃ rows' =>
      Seq.len (by8 rows'.val) = 128 ∧
      (∀ (i : Int), 0 ≤ i ∧ i < 64 → word (by8 rows'.val) i = (word (samples_of (by8 cdf.val) (Seq.take raw (16 * (n : Int)))) (8 * first + i) + word (by8 tile.val) i) % 65536) ⦄ := by
  unfold fastfrodo.frodo.tiles.add_noise
  have hl : Seq.len (by8 rows.val) = 128 := by
    have := len_sub raw (i := 16 * first) (j := 16 * first + 128) (by omega) (by omega) (by omega)
    rw [h5]; omega
  step with Contracts.sample rows cdf ⟨by omega, by omega, h6⟩ as ⟨rows1, k⟩
  obtain ⟨k1, k2⟩ := k
  have := lemma_noise_rows n (by8 cdf.val) raw first (by8 rows1.val) h1 h2 h3 (h5 ▸ k2)
  step with frodo.codec.add_words_spec rows1 tile (by omega) (by omega) (by omega) as ⟨r, d1, d2⟩
  refine ⟨by omega, fun i h0 hi => ?_⟩
  rw [d2 i h0 (by omega), this i ⟨h0, hi⟩]

@[step] theorem frodo.tiles.finish_rows_spec (set : fastfrodo.frodo.params.ParamSet) (pk : Aeneas.Std.Slice Std.U8) (filled : Std.Usize) (rest : Aeneas.Std.Slice Std.U8) (first : Std.Usize) (tile : Aeneas.Std.Slice Std.U8) (cdf : Aeneas.Std.Array Std.U8 24#usize) (rk : Seq u8) (st : Seq u8) (raw : Seq u8) (written : Int)
    (h1 : (first.val : Int) + 8 ≤ ((params (vParamSet set)).n : Int))
    (h2 : first.val % 8 = 0)
    (h3 : Seq.len (by8 pk.val) = pk_len (params (vParamSet set)))
    (h4 : (filled.val : Int) = 16 + (if (params (vParamSet set)).log_q = 15 then 15 * (first.val : Int) else 16 * (first.val : Int) : Int))
    (h5 : is_table (vParamSet set) (by8 cdf.val))
    (h6 : Seq.len (by8 tile.val) = 128)
    (h7 : 16 * (params (vParamSet set)).n ≤ Seq.len (by8 rest.val) ∧ Seq.len (by8 rest.val) ≤ 65536)
    (h8 : Seq.len raw = Seq.len (by8 rest.val))
    (h9 : 16 * (first.val : Int) + 128 ≤ written ∧ written ≤ (Seq.len raw : Int))
    (h10 : tiles_agree (by8 rest.val) raw (16 * (first.val : Int)) written)
    (h11 : is_as (params (vParamSet set)).n (aes_matrix rk) (first.val : Int) 8 st (by8 tile.val))
    (h12 : rows_below (params (vParamSet set)).n (aes_matrix rk) st (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int)))) (by8 rest.val) (first.val : Int))
    (h13 : packed_below (params (vParamSet set)) (by8 rest.val) (by8 pk.val) (first.val : Int)) :
    fastfrodo.frodo.tiles.finish_rows set pk filled rest first tile cdf ⦃ pk' rest' =>
      Seq.len (by8 rest'.val) = Seq.len (by8 rest.val) ∧
      Seq.len (by8 pk'.val) = Seq.len (by8 pk.val) ∧
      Seq.take (by8 pk'.val) (filled.val : Int) = Seq.take (by8 pk.val) (filled.val : Int) ∧
      tiles_agree (by8 rest'.val) raw (16 * (first.val : Int) + 128) written ∧
      rows_below (params (vParamSet set)).n (aes_matrix rk) st (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int)))) (by8 rest'.val) ((first.val : Int) + 8) ∧
      packed_below (params (vParamSet set)) (by8 rest'.val) (by8 pk'.val) ((first.val : Int) + 8) ⦄ := by
  unfold fastfrodo.frodo.tiles.finish_rows
  have := small_len
  step as ⟨i, hi⟩ by ar
  step with split8_mut as ⟨s0, rows, back, a1, a2, a3, a4, a5⟩ by ar
  step with split8_mut as ⟨rows1, s1, back1, b1, b2, b3, b4, b5⟩ by ar
  obtain ⟨hw, hb⟩ := win8 (by ar) a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  rw [hi, this] at hw hb; push_cast at hw hb
  have hpart := lemma_agree_part (by8 rest.val) raw _ written (16 * first.val + 128) (by omega) (by omega) (by omega) h10
  step with frodo.tiles.add_noise_spec rows1 tile cdf (params (vParamSet set)).n raw first.val (by omega) h1 (by omega) h6
    (hw.trans hpart) h5.2.2 as ⟨rows2, c1, c2⟩
  obtain ⟨e, l⟩ := hb rows2 (by ar)
  step with frodo.tiles.pack_rows_spec set pk filled rows2 (by8 rest.val) _ first.val (by omega) h1 h3 h4 (by omega) c1
    e h13 as ⟨pk1, d1, d2, d3⟩
  refine ⟨by ar, d1, d2, ?_, ?_, d3⟩
  · have := lemma_agree_skip (by8 rest.val) (by8 (back (s0, back1 (rows2, s1))).val) raw _ written (by8 rows2.val) (by omega) (by omega) h10 (by rw [c1]; exact e)
    rwa [c1] at this
  · exact lemma_rows_next _ _ _ _ (by8 rest.val) _ _ (by8 tile.val) (by8 rows2.val) (by omega) c1 (by omega) e h12 h11
      fun i hi => c2 i hi.1 hi.2

@[step] theorem frodo.tiles.as_step_spec (layout : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.Layout) (tile : Aeneas.Std.Slice Std.U8) (table : Aeneas.Std.Slice Std.U8) (rk : Aeneas.Std.Array Std.U8 176#usize) (n : Std.Usize) (first : Std.Usize) (pair : Aeneas.Std.Array Std.U64 50#usize) (squeezing : Bool) (absorbing : Bool) (s : Seq u8)
    (hc1 : Chosen.layout layout)
    (h1 : valid_n n.val)
    (h2 : (Seq.len (by8 table.val) : Int) = 32 * (n.val : Int) + 256)
    (h3 : (Seq.len s : Int) = 16 * (n.val : Int))
    (h4 : all_small s)
    (h5 : holds_operand (vLayout layout) (by8 table.val) s n.val)
    (h6 : holds_terms (vLayout layout) (by8 table.val) (by8 rk.val) true n.val)
    (h7 : Seq.len (by8 tile.val) = 128)
    (h8 : (first.val : Int) + 8 ≤ (n.val : Int)) :
    fastfrodo.frodo.tiles.as_step layout tile table rk n first pair squeezing absorbing ⦃ tile' pair' =>
      Seq.len (by8 tile'.val) = 128 ∧
      is_as n.val (aes_matrix (by8 rk.val)) (first.val : Int) 8 s (by8 tile'.val) ∧
      group (by64 pair'.val) 0 = (if squeezing = true then keccak_p (group (by64 pair.val) 0) else group (by64 pair.val) 0) ∧
      group (by64 pair'.val) 1 = (if absorbing = true then keccak_p (group (by64 pair.val) 1) else group (by64 pair.val) 1) ⦄ := by
  unfold fastfrodo.frodo.tiles.as_step
  have hp : ∀ p : Aeneas.Std.Array U64 50#usize, Seq.len (by64 p.val) = 50 := by simp
  step as ⟨l, hl⟩
  subst hl
  cases l
  · step as ⟨states, wb, c1, c2, c3⟩
    step with Contracts.as_tile .Mla tile table rk n first states s hc1 (by
      simp only [as_tile.requires, usz_toNat]
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
      rw [len_by64]; cases squeezing <;> cases absorbing <;> simp [vLayout] at c2 ⊢ <;> scalar_tac) as ⟨tile1, states1, k⟩
    simp only [as_tile.ensures, usz_toNat] at k
    obtain ⟨k1, k2, k3, k4⟩ := k
    have hpair := lemma_pair (by64 pair.val) (by64 states1.val) _ squeezing absorbing (hp _)
      ⟨c1 ▸ k4, c3 states1 (by ar)⟩
    exact ⟨by omega, k2, hpair.1, hpair.2⟩
  · have h4' : tile_rows (vLayout .Dot) = 4 := rfl
    step with split8_mut as ⟨upper, lower, back, a1, a2, a3, a4, a5⟩ by ar
    step as ⟨states, wb, c1, c2, c3⟩
    step with Contracts.as_tile .Dot upper table rk n first states s hc1 (by
      simp only [as_tile.requires, usz_toNat, h4']
      refine ⟨h1, h2, h3, h4, h5, h6, by ar, by omega, ?_⟩
      rw [len_by64]; cases squeezing <;> simp at c2 <;> scalar_tac) as ⟨upper1, states1, k⟩
    simp only [as_tile.ensures, usz_toNat, h4'] at k
    obtain ⟨k1, k2, k3, k4⟩ := k
    have hpair := lemma_pair (by64 pair.val) (by64 states1.val) _ squeezing false (hp _)
      ⟨c1 ▸ k4, c3 states1 (by ar)⟩
    step as ⟨states2, wb1, d1, d2, d3⟩
    step as ⟨i, hi⟩ by (unfold valid_n at h1; scalar_tac)
    step with Contracts.as_tile .Dot lower table rk n i states2 s hc1 (by
      simp only [as_tile.requires, usz_toNat, h4']
      refine ⟨h1, h2, h3, h4, h5, h6, by ar, by omega, ?_⟩
      rw [len_by64]; cases absorbing <;> simp at d2 <;> scalar_tac) as ⟨lower1, states3, m⟩
    simp only [as_tile.ensures, usz_toNat, h4'] at m
    obtain ⟨m1, m2, m3, m4⟩ := m
    have hpair1 := lemma_pair (by64 (wb states1).val) (by64 states3.val) _ false absorbing (hp _)
      ⟨d1 ▸ m4, d3 states3 (by ar)⟩
    obtain ⟨e, l⟩ := a5 upper1 lower1 (by ar) (by ar)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpair hpair1
    refine ⟨by ar, ?_, by rw [hpair1.1, hpair.1], by rw [hpair1.2, hpair.2]⟩
    rw [e]
    refine lemma_halves _ _ _ _ _ _ (by ar) (by ar) k2 ?_
    rw [hi] at m2; exact_mod_cast m2

/-- The invariant of the loop of `public_matrix`. -/
def AsInv (p : Params) (r dn len : Nat) (rk st e raw k0 : Seq u8) (b : Seq u64) (pk tile rest : Seq u8)
    (pair : Seq u64) (written read filled first : Nat) : Prop :=
  first % 8 = 0 ∧ first ≤ p.n ∧ Seq.len tile = 128 ∧ Seq.len rest = len ∧ dn ≤ written ∧ written ≤ len ∧
  16 * first ≤ written ∧ has_given b r ((written : Int) - dn) (group pair 0) ∧
  tiles_agree rest raw (16 * (first : Int)) written ∧ rows_below p.n (aes_matrix rk) st e rest first ∧
  Seq.len pk = pk_len p ∧ Seq.take pk 16 = Seq.take k0 16 ∧
  (filled : Int) = 16 + (if p.log_q = 15 then 15 * (first : Int) else 16 * first : Int) ∧ read ≤ filled ∧
  has_taken zero_lanes r pk read (group pair 1) ∧ packed_below p rest pk first

set_option maxHeartbeats 800000 in
theorem frodo.tiles.public_matrix_loop_spec (layout : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.Layout)
    (set : fastfrodo.frodo.params.ParamSet) (pk : Aeneas.Std.Slice U8) (rk : Aeneas.Std.Array U8 176#usize)
    (cdf : Aeneas.Std.Array U8 24#usize) (table tile rest : Aeneas.Std.Slice U8) (n rt packed : Usize)
    (pair : Aeneas.Std.Array U64 50#usize) (written read filled first : Usize) (st front k0 : Seq u8) (dn len : Nat)
    (b : Seq u64) (hc : Chosen.layout layout) (hn : n.val = (params (vParamSet set)).n)
    (h2 : rt.val = 136 ∨ rt.val = 168) (hp : packed.val = c2_len (params (vParamSet set)))
    (h3 : Seq.len st = 16 * n.val) (h4 : all_small st) (h5 : is_table (vParamSet set) (by8 cdf.val))
    (h6 : Seq.len (by8 table.val) = 32 * n.val + 256) (h7 : holds_operand (vLayout layout) (by8 table.val) st n.val)
    (h8 : holds_terms (vLayout layout) (by8 table.val) (by8 rk.val) true n.val) (h9 : 16 * n.val ≤ len ∧ len ≤ 65536)
    (h10 : Seq.len front = dn) (h11 : mod ((len : Int) - dn) rt.val = 0) (raw : Seq u8)
    (hraw : raw = Seq.add front (squeezed b rt.val (asNat ((len : Int) - dn))))
    (inv : AsInv (params (vParamSet set)) rt.val dn len (by8 rk.val) st
      (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int)))) raw k0 b (by8 pk.val)
      (by8 tile.val) (by8 rest.val) (by64 pair.val) written.val read.val filled.val first.val) :
    fastfrodo.frodo.tiles.public_matrix_loop layout set pk rk cdf table tile rest n rt packed pair written read filled first
      ⦃ pk' tile' rest' pair' read' => ∃ w f, AsInv (params (vParamSet set)) rt.val dn len (by8 rk.val) st
        (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int)))) raw k0 b (by8 pk'.val)
        (by8 tile'.val) (by8 rest'.val) (by64 pair'.val) w read'.val f (params (vParamSet set)).n ⦄ := by
  unfold fastfrodo.frodo.tiles.public_matrix_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, f) => n.val - f.val)
    (inv := fun (k, t, rs, p, w, rd, fl, f) => AsInv (params (vParamSet set)) rt.val dn len (by8 rk.val) st
      (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int)))) raw k0 b (by8 k.val)
      (by8 t.val) (by8 rs.val) (by64 p.val) w.val rd.val fl.val f.val) _ _ _ _ inv
  clear inv pk tile rest pair written read filled first
  rintro ⟨pk, tile, rest, pair, written, read, filled, first⟩ inv
  unfold fastfrodo.frodo.tiles.public_matrix_loop.body
  dsimp only
  split
  swap
  · simp only [WP.spec_ok]
    have : first.val = (params (vParamSet set)).n := by have := inv.2.1; scalar_tac
    dsimp only at inv
    rw [this] at inv
    exact ⟨_, _, inv⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16⟩ := inv
  obtain ⟨p1, p2, -, p4, p5, p6, -⟩ := set_facts (vParamSet set)
  have h1 : valid_n n.val := hn ▸ p1
  have hf : first.val + 8 ≤ n.val ∧ n.val ≤ 1344 := by unfold valid_n at h1; scalar_tac
  have hfill : 16 ≤ filled.val ∧ filled.val + packed.val ≤ Seq.len (by8 pk.val) ∧ Seq.len (by8 pk.val) ≤ 65536 ∧
      ((filled.val + packed.val : Nat) : Int) = 16 + (if (params (vParamSet set)).log_q = 15 then
        15 * ((first.val + 8 : Nat) : Int) else 16 * ((first.val + 8 : Nat) : Int) : Int) := by
    unfold packed_width at p5
    rcases p2 with h | h <;> simp only [h, ↓reduceIte, Nat.reduceEqDiff] at p4 p5 i13 ⊢ <;> omega
  have ht0 := asNat_cast ((len : Int) - dn) (by omega)
  have hlo := lemma_squeezed_len b rt.val (asNat ((len : Int) - dn))
  have hlr : Seq.len raw = len := by rw [hraw, Seq.len_add]; omega
  step as ⟨j1, e1⟩ by ar
  have hA : (if j1 ≤ filled then do
        let a2 ← fastfrodo.frodo.tiles.take_block pair pk read rt
        ok (a2, j1, true)
      else ok (pair, read, false)) ⦃ a1 read1 absorbing =>
      group (by64 a1.val) 0 = group (by64 pair.val) 0 ∧ read1.val ≤ filled.val ∧
      has_taken zero_lanes rt.val (by8 pk.val) read1.val
        (if absorbing = true then keccak_p (group (by64 a1.val) 1) else group (by64 a1.val) 1) ⦄ := by
    split
    · have : (read.val : Int) + rt.val ≤ Seq.len (by8 pk.val) := by ar
      step with frodo.tiles.take_block_spec pair pk read rt h2 this as ⟨a2, c1, c2⟩
      refine ⟨c1, by scalar_tac, ?_⟩
      rw [c2, e1]; push_cast
      exact lemma_taken_next _ _ _ _ _ h2 i15 this
    · simp only [WP.spec_ok]; exact ⟨rfl, i14, i15⟩
  step with hA as ⟨a1, read1, absorbing, c1, c0, c2⟩
  step with frodo.tiles.as_step_spec layout tile table rk n first a1 _ absorbing st hc h1 (by omega) (by omega) h4 h7 h8
    i3 (by omega) as ⟨tile1, a2, d1, d2, d6, d7⟩
  rw [← d7] at c2; rw [c1] at d6
  have hB : (if written < rest.len then do
        let rest2 ← fastfrodo.frodo.tiles.give_block a2 rest written rt
        let written2 ← written + rt
        ok (rest2, written2)
      else ok (rest, written)) ⦃ rest1 written1 =>
      Seq.len (by8 rest1.val) = len ∧ dn ≤ written1.val ∧ written1.val ≤ len ∧ 16 * first.val + 128 ≤ written1.val ∧
      has_given b rt.val ((written1.val : Int) - dn) (group (by64 a2.val) 0) ∧
      tiles_agree (by8 rest1.val) raw (16 * (first.val : Int)) written1.val ∧
      Seq.take (by8 rest1.val) (16 * first.val) = Seq.take (by8 rest.val) (16 * first.val) ⦄ := by
    split
    · rename_i hw
      rw [if_pos (by simpa using hw)] at d6
      obtain ⟨g1, g2, g3⟩ := lemma_given_next b rt.val _ _ (asNat ((len : Int) - dn)) h2 i8 (ht0 ▸ h11) (by ar)
      step with frodo.tiles.give_block_spec a2 rest written rt h2 (by omega) as ⟨rest2, e⟩
      step as ⟨written2, c3⟩ by ar
      have hl : Seq.len (state_bytes (group (by64 a2.val) 0) rt.val) = rt.val := Seq.len_new _ _
      rw [show (written.val : Int) - dn + rt.val = written.val + rt.val - dn by omega] at g2 g3
      rw [← sub_add front _ (d := dn) (by omega) (by omega) (by omega) (by omega), ← hraw] at g3
      have := lemma_agree_next (by8 rest.val) (by8 rest2.val) raw _ written.val
        (state_bytes (group (by64 a2.val) 0) rt.val) (by omega) (by omega)
        (by omega) i9 (by rw [hl, d6]; exact g3) (by rw [hl]; exact e)
      rw [hl] at this
      rw [c3, d6]; push_cast
      exact ⟨by rw [e, len_splice _ _ (by omega) (by omega) (by omega), i4], by omega, by omega, by omega, g2, this,
        by rw [e]; exact take_splice _ _ _ (by omega) (by omega) (by omega)⟩
    · rename_i hw
      rw [if_neg (by simpa using hw)] at d6
      simp only [WP.spec_ok]; exact ⟨i4, i5, i6, by ar, d6 ▸ i8, i9, rfl⟩
  step with hB as ⟨rest1, written1, g1, g2, g3, g4, g5, g6, g7⟩
  step with frodo.tiles.finish_rows_spec set pk filled rest1 first tile1 cdf (by8 rk.val) st raw written1.val (by omega) i1
    i11 i13 h5 d1 (by omega) (by omega) (by omega) g6 (hn ▸ d2)
    (lemma_rows_same _ _ _ _ _ _ _ (by omega) (by omega) g7 i10) (lemma_packed_same _ _ _ _ _ (by omega) (by omega) g7 i16)
    as ⟨pk1, rest2, m1, m2, m3, m4, m5, m6⟩
  step as ⟨filled1, f0⟩ by ar
  step as ⟨first1, f1⟩
  rw [f0, f1]
  refine ⟨⟨by omega, by omega, d1, by omega, g2, g3, by omega, g5, ?_, by exact_mod_cast m5, by omega, ?_, hfill.2.2.2,
    by omega, lemma_taken_same _ _ _ _ _ filled.val _ c2 (by omega) m2 m3, by exact_mod_cast m6⟩, by omega⟩
  · rw [show 16 * ((first.val + 8 : Nat) : Int) = 16 * first.val + 128 by omega]; exact m4
  · rw [← i12, ← take_take (by8 pk1.val) (i := filled.val) (by omega) (by omega) (by omega), m3,
      take_take _ (by omega) (by omega) (by omega)]

@[step] theorem frodo.tiles.public_matrix_spec (layout : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.Layout) (set : fastfrodo.frodo.params.ParamSet) (pk : Aeneas.Std.Slice Std.U8) (st : Aeneas.Std.Slice Std.U8) (rk : Aeneas.Std.Array Std.U8 176#usize) (cdf : Aeneas.Std.Array Std.U8 24#usize) (table : Aeneas.Std.Slice Std.U8) (tile : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Array Std.U64 25#usize) (rest : Aeneas.Std.Slice Std.U8) (done_ : Std.Usize) (a : Aeneas.Std.Array Std.U64 25#usize)
    (hc1 : Chosen.layout layout)
    (h1 : Seq.len (by8 pk.val) = pk_len (params (vParamSet set)))
    (h2 : Seq.len (by8 st.val) = 16 * (params (vParamSet set)).n)
    (h3 : all_small (by8 st.val))
    (h4 : is_table (vParamSet set) (by8 cdf.val))
    (h5 : Seq.len (by8 table.val) = 32 * (params (vParamSet set)).n + 256)
    (h6 : Seq.len (by8 tile.val) = 128)
    (h7 : 16 * (params (vParamSet set)).n ≤ Seq.len (by8 rest.val) ∧ Seq.len (by8 rest.val) ≤ 65536)
    (h8 : done_.val ≤ Seq.len (by8 rest.val))
    (h9 : mod ((Seq.len (by8 rest.val) : Int) - (done_.val : Int)) (rate (vParamSet set) : Int) = 0)
    (h10 : (by64 a.val) = zero_lanes) :
    fastfrodo.frodo.tiles.public_matrix layout set pk st rk cdf table tile b rest done_ a ⦃ r pk' table' tile' rest' a' =>
      Seq.len (by8 pk'.val) = Seq.len (by8 pk.val) ∧
      Seq.len (by8 rest'.val) = Seq.len (by8 rest.val) ∧
      Seq.take (by8 pk'.val) 16 = Seq.take (by8 pk.val) 16 ∧
      adds_as (params (vParamSet set)).n (aes_matrix (by8 rk.val)) (by8 st.val) (samples_of (by8 cdf.val) (Seq.take (Seq.add (Seq.take (by8 rest.val) (done_.val : Int)) (squeezed (by64 b.val) (rate (vParamSet set)) (asNat ((Seq.len (by8 rest.val) : Int) - (done_.val : Int))))) (16 * ((params (vParamSet set)).n : Int)))) (Seq.take (by8 rest'.val) (16 * ((params (vParamSet set)).n : Int))) ∧
      Seq.skip (by8 pk'.val) 16 = pack (params (vParamSet set)) (mat (params (vParamSet set)) (Seq.take (by8 rest'.val) (16 * ((params (vParamSet set)).n : Int))) (params (vParamSet set)).n 8) (params (vParamSet set)).n 8 ∧
      r.val ≤ Seq.len (by8 pk'.val) ∧
      mod (r.val : Int) (rate (vParamSet set) : Int) = 0 ∧
      (by64 a'.val) = absorb_blocks zero_lanes (Seq.take (by8 pk'.val) (r.val : Int)) (rate (vParamSet set)) ⦄ := by
  unfold fastfrodo.frodo.tiles.public_matrix
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := set_facts (vParamSet set)
  have hs : fastfrodo.frodo.params.SEED_A_LEN.val = 16 := by unfold fastfrodo.frodo.params.SEED_A_LEN; rfl
  step as ⟨n, hn⟩
  step as ⟨rt, hrt⟩
  step as ⟨packed, hp⟩
  rw [← hrt] at p3 h9 ⊢
  step with Contracts.prepare layout table st rk n true hc1 (by
    simp only [prepare.requires, usz_toNat]; exact ⟨hn ▸ p1, by omega, by omega, h3⟩) as ⟨table1, k⟩
  simp only [prepare.ensures, usz_toNat] at k
  obtain ⟨k1, k2, k3⟩ := k
  step as ⟨pair, _⟩
  step as ⟨a1, j1, j2⟩
  have hf := len_take (by8 rest.val) (i := done_.val) (by omega) (by omega)
  have ends := fun w k h1 h2 h3 => lemma_packed_ends (params (vParamSet set)) w k h1 h2 h3
  step with frodo.tiles.public_matrix_loop_spec layout set pk rk cdf table1 tile rest n rt packed a1 done_ 0#usize
    fastfrodo.frodo.params.SEED_A_LEN 0#usize (by8 st.val) (Seq.take (by8 rest.val) done_.val) (by8 pk.val) done_.val
    (Seq.len (by8 rest.val)) (by64 b.val) hc1 hn p3 hp (by omega) h3 h4 (by omega) k2 k3 (by omega) (by omega) h9 _ rfl
    ⟨rfl, by simp, h6, rfl, le_rfl, h8, by simp, by rw [Int.sub_self, j1]; exact lemma_given_start _ _ p3,
      lemma_agree_front _ _ _ (by omega), (lemma_rows_ends _ _ _ _ _ h7.1).1, h1, rfl, by simp [hs], by simp,
      by rw [j2, h10]; exact lemma_taken_start _ _ _ p3, (ends _ _ h7.1 (by omega) (by omega)).1⟩
    as ⟨pk1, tile1, rest1, a2, read, w, f, inv⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16⟩ := inv
  have hp : Seq.len (by64 a2.val) = 50 := by simp
  step as ⟨s1, e1⟩
  step with split64 as ⟨x, y, c1, c2, c3, c4⟩ by ar
  step as ⟨s4, back4, e4, hb4⟩
  step as ⟨s5, e5⟩ by ar
  subst hb4
  have gy : by64 (Aeneas.Std.Array.from_slice a s5).val = group (by64 a2.val) 1 := by
    rw [from_slice64 _ _ (by ar), e5, c4, e1, group1 _ hp]; simp
  have tk := lemma_taken _ _ _ _ _ i15
  exact ⟨by omega, i4, i12, (lemma_rows_ends _ _ _ _ _ (by omega)).2 i10,
    (ends _ _ (by omega) (by omega) (by omega)).2 i16, by omega, tk.2.1, gy.trans tk.2.2⟩

end FrodoAsm.Verus.Kem
