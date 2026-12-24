import Refine.PingoHelped.Proof.Ahead.Binary
import Refine.Pingo.Proof.Engine.Draw.Kept
/-! # Helpers ahead: streams of four sets at a time, and eight planes -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open ControlFlow Rust.Scalar
open pingo.engine (ext.Ext)
open Refine.Pingo.Eng (extVal poly plane planes bitE wd getA updA getS addU subU mulU lit15 lit8 up_loop wireAt)
open Refine.Pingo.Eng.Dr (vget vmut sget set_bang rep_bang lanes4 words17 low_bit cell field_bit wordOf word_bit)
variable {Γ : Family}

namespace Bn
/-- The set of lane l, from the number n on. -/
def laneOf (s : seeds.Seeds) (n l : ℕ) : ℕ := if n + l < s.sets.val.length then n + l else n
theorem lanes_spec (s : seeds.Seeds) (n : Usize) (hn : n.val < 2 ^ 30) : binary.lanes s n ⦃ r => ∀ l < 4, (r.val[l]!).val = laneOf s n.val l ⦄ := by
  unfold binary.lanes binary.lanes_loop
  refine index_loop _ (fun k (r : Std.Array Usize 4#usize) => ∀ l < 4, (r.val[l]!).val = if l < k then laneOf s n.val l else n.val) _ _ _ _ (by simp)
    (fun l hl => by rw [Sq.rep_get _ _ hl]; simp) ?_ ?_
  · intro k it it' r hk e h
    rw [lanes4] at hk
    obtain ⟨i, e1, v1⟩ := addU n k (by omega)
    simp only [binary.lanes_loop.body, e, bind_tc_ok, uncurry_apply_pair, e1]
    split_ifs with c
    · rw [updA (M := 4#usize) _ _ _ hk, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
      rw [Sq.set_get _ _ _ _ hk]
      by_cases d : l = k.val
      · rw [if_pos d, if_pos (by omega), laneOf, if_pos (by scalar_tac), v1, d]
      · rw [if_neg d, h l hl]; simp only [show l < k.val + 1 ↔ l < k.val by omega]
    · refine (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
      rw [h l hl]
      by_cases d : l = k.val
      · rw [if_neg (by omega), if_pos (by omega), laneOf, if_neg (by scalar_tac)]
      · simp only [show l < k.val + 1 ↔ l < k.val by omega]
  · intro it it' r e h
    simp only [binary.lanes_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun l hl => by rw [h l hl, if_pos (by rw [lanes4]; exact hl)]⟩
theorem turn_spec (s : seeds.Seeds) (hs : Sd.Wf s) (a : Std.Array Usize 4#usize) (ha : ∀ l < 4, (a.val[l]!).val < s.sets.val.length) {on l x}
    (h : Starts on l x) (four) : binary.turn s a on four ⦃ y => Ahead y (fun m => Sd.flowOf s l x (a.val[m]!).val) 0 ⦄ := by
  have l2 : s.groups.val.length = s.sets.val.length := hs.groups
  have l3 : s.seeds.val.length = s.sets.val.length := hs.seeds
  have a0 := ha (0#usize).val (by decide); have a1 := ha (1#usize).val (by decide)
  have a2 := ha (2#usize).val (by decide); have a3 := ha (3#usize).val (by decide)
  unfold binary.turn
  simp (disch := decide) only [getA, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  step with vget s.seeds _ (l3 ▸ a0) as ⟨s0, c0⟩
  step with vget s.seeds _ (l3 ▸ a1) as ⟨s1, c1⟩
  step with vget s.seeds _ (l3 ▸ a2) as ⟨s2, c2⟩
  step with vget s.seeds _ (l3 ▸ a3) as ⟨s3, c3⟩
  step with vget s.groups _ (l2 ▸ a0) as ⟨g0, f0⟩
  step with vget s.groups _ (l2 ▸ a1) as ⟨g1, f1⟩
  step with vget s.groups _ (l2 ▸ a2) as ⟨g2, f2⟩
  step with vget s.groups _ (l2 ▸ a3) as ⟨g3, f3⟩
  refine spec_mono (Bd.start_spec four on _ _) fun y hy => h.ahead (seed := fun m => bytes (s.seeds.val[(a.val[m]!).val]!).val)
    (group := fun m => (s.groups.val[(a.val[m]!).val]!).val) (fun _ _ => by simp) fun m hm => ?_
  rw [hy m hm]
  subst c0 c1 c2 c3 f0 f1 f2 f3
  interval_cases m <;> rfl

/-- Whether the set u gives bit i of its stream. -/
def keep (S u i : ℕ) : Bool := S = 0 || !u.testBit (i / 16 % S)
theorem kept_spec (hw : Words64) (u : U32) (w S : Usize) (hl : w.val < 2 ^ 40) (hS : S.val ≤ 17) :
    binary.kept u w S ⦃ r => ∀ b < 64, r.val.testBit b = keep S.val u.val (64 * w.val + b) ⦄ := by
  have big := hw.max
  unfold binary.kept
  split_ifs with c
  · refine (spec_ok _).2 fun b hb => ?_
    rw [show core.num.U64.MAX.val = 2 ^ 64 - 1 by simp [U64.rMax], Nat.testBit_two_pow_sub_one, keep, c]; simp [hb]
  have pos : S.val ≠ 0 := fun h => c (UScalar.eq_of_val_eq h)
  unfold binary.kept_loop
  refine index_loop _ (fun k (r : U64) => ∀ q < 4, ∀ j < 16, r.val.testBit (16 * q + j) = (decide (q < k) && !u.val.testBit ((4 * w.val + q) % S.val)))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro x it it' o hx e h
    replace hx : x.val < 4 := hx
    simp only [binary.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨pl, hpl⟩
    have lt : pl.val < 17 := by have := Nat.mod_lt i2.val (show S.val > 0 by omega); omega
    step as ⟨y, hy⟩
    have lk : (UScalar.cast .U64 y &&& 1#u64).val = (!u.val.testBit pl.val).toNat := by
      have : (UScalar.cast .U64 y).val = (~~~u).val >>> pl.val := by rw [← hy]; simp
      rw [UScalar.val_and, this, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
      congr 1
      show (~~~u.bv).getLsbD pl.val = !u.bv.getLsbD pl.val
      rw [BitVec.getLsbD_not, decide_eq_true (show pl.val < 32 by omega), Bool.true_and]
    have lk1 : (UScalar.cast .U64 y &&& 1#u64).val ≤ 1 := lk ▸ Bool.toNat_le _
    step as ⟨q', hq'⟩
    step as ⟨v, hv, _⟩
    have vl : v.val < 2 ^ 64 := U64.lt_succ_max _
    step as ⟨m, hm⟩
    refine ⟨_, rfl, fun q hq j hj => ?_⟩
    have f := field_bit true x.val q j hx hq hj
    rw [Bool.toNat_true, one_mul, ← hq', ← hv] at f
    rw [UScalar.val_or, Nat.testBit_or, h q hq j hj, hm, lk, hpl, h2, h1]
    by_cases d : q = x.val
    · subst d
      cases u.val.testBit ((4 * w.val + x.val) % S.val) <;> simp [f]
    · rw [show decide (q < x.val + 1) = decide (q < x.val) by simp; omega]
      cases u.val.testBit ((4 * w.val + x.val) % S.val) <;> simp [f, d]
  · intro it it' o e h
    simp only [binary.kept_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, fun b hb => ?_⟩
    have := h (b / 16) (by omega) (b % 16) (by omega)
    rw [Nat.div_add_mod] at this
    rw [this, keep, show (64 * w.val + b) / 16 = 4 * w.val + b / 16 by omega]
    simp [pos]; omega

variable (τ : Tower) (hw : Words64) (W : Usize) (hW : W.val < 2 ^ 32)
abbrev Kept := zeroize.Zeroizing (alloc.vec.Vec U64)
/-- r holds what o holds, plus g at each place of eight planes of W words. -/
def Adds (W : ℕ) (o r : Kept) (g : ℕ → τ.E) : Prop := r.val.val.length = 8 * W ∧ ∀ i < 64 * W, wireAt τ r.val.val W i = wireAt τ o.val.val W i + g i
theorem Adds.trans {W o r r' g g' g''} (h : Adds τ W o r g) (h' : Adds τ W r r' g') (e : ∀ i < 64 * W, g i + g' i = g'' i) : Adds τ W o r' g'' :=
  ⟨h'.1, fun i hi => by rw [h'.2 i hi, h.2 i hi, add_assoc, e i hi]⟩
theorem wire_set (r : List U64) {W c q : ℕ} (hr : r.length = 8 * W) (hc : c < 8) (hq : q < W) (x : U64) (i : ℕ) (hi : i < 64 * W) :
    wireAt τ (r.set (c * W + q) (r[c * W + q]! ^^^ x)) W i = wireAt τ r W i + if i / 64 = q then bitE τ x.val (i % 64) * τ.z ^ c else 0 := by
  have e (d) (hd : d ∈ Finset.range 8) : bitE τ (wd (r.set (c * W + q) (r[c * W + q]! ^^^ x)) (d * W + i / 64)) (i % 64) * τ.z ^ d =
      bitE τ (wd r (d * W + i / 64)) (i % 64) * τ.z ^ d + if d = c then (if i / 64 = q then bitE τ x.val (i % 64) * τ.z ^ c else 0) else 0 := by
    rw [Eng.wd_set _ _ _ _ (hr ▸ Eng.place_lt hc hq)]
    simp only [Eng.place_eq (show i / 64 < W by omega) hq]
    by_cases a : d = c <;> by_cases b : i / 64 = q <;> simp only [a, b, and_self, and_true, and_false, false_and, if_true, if_false, add_zero]
    rw [UScalar.val_xor, Eng.bitE_xor, add_mul]; rfl
  rw [Eng.wireAt_eq, Eng.wireAt_eq, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hc)]
include hw hW
theorem add_word (o : Kept) (ho : o.val.val.length = 8 * W.val) (n w : Usize) (h : n.val + w.val < W.val) (phi : U8) (x : U64) :
    binary.planes_loop0_loop0_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ W o n phi w x ⦃ r =>
      Adds τ W.val o r fun i => if i / 64 = n.val + w.val then τ.byte phi.val * bitE τ x.val (i % 64) else 0 ⦄ := by
  have big := hw.max
  unfold binary.planes_loop0_loop0_loop0_loop0_loop0
  refine index_loop _ (fun k r => Adds τ W.val o r fun i => if i / 64 = n.val + w.val then
    (∑ c ∈ Finset.range k, bitE τ phi.val c * τ.z ^ c) * bitE τ x.val (i % 64) else 0) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨h1, h2⟩
    replace hc : c.val < 8 := hc
    have b2 : c.val * W.val ≤ 7 * W.val := Nat.mul_le_mul_right _ (by omega)
    simp only [binary.planes_loop0_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
      alloc.vec.Vec.index_mut_slice_index]
    step as ⟨y, hy⟩
    have b := low_bit phi y (y &&& 1#u8) c.val hy 1#u8 rfl rfl
    split
    · rename_i q
      have q : bitE τ phi.val c.val = 1 := by rw [bitE, ← b, q]; simp
      step as ⟨i2, g2⟩
      step as ⟨i3, g3⟩
      step as ⟨i4, g4⟩
      step with vmut r.val i4 (by omega) as ⟨u, back, g5, g6⟩
      refine ⟨_, rfl, by simp [g6, h1], fun i hi => ?_⟩
      dsimp only
      rw [g6, g5, g4, g3, g2, add_assoc, wire_set τ _ h1 hc h _ i hi, h2 i hi, Finset.sum_range_succ, q]
      beta_reduce
      split_ifs <;> ring
    · rename_i q
      have q : bitE τ phi.val c.val = 0 := by
        have : (y &&& 1#u8).val ≠ 1 := fun h => q (UScalar.eq_of_val_eq h)
        rw [bitE]; cases h : phi.val.testBit c.val <;> simp_all
      exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by rw [h2 i hi, Finset.sum_range_succ, q]; simp⟩
  · rintro it it' r e h
    simp only [binary.planes_loop0_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
/-- Bit i of the stream f, if the set u gives it. -/
def given (S u : ℕ) (f : Flow) (i : ℕ) : τ.E := (bitsOf f i && keep S u i).toNat
variable (v : alloc.vec.Vec U32) (S : Usize) (hS : S.val ≤ 17) (a : Std.Array Usize 4#usize) (ha : ∀ l < 4, (a.val[l]!).val < v.val.length)
  {f : ℕ → Flow} (b : Slice Lanes) (n m : Usize) (hb : b.val.length = 17 ∧ WordsOf b.val f n.val) (hm : m.val ≤ 17 ∧ n.val + m.val ≤ W.val)
include hS ha hb hm
theorem add_lane (o : Kept) (ho : o.val.val.length = 8 * W.val) (l : Usize) (hl : l.val < 4) (phi : U8) :
    binary.planes_loop0_loop0_loop0_loop0 ⟨0#usize, m⟩ v W S o a b n l phi ⦃ r => Adds τ W.val o r fun i =>
      if n.val ≤ i / 64 ∧ i / 64 < n.val + m.val then τ.byte phi.val * given τ S.val (v.val[(a.val[l.val]!).val]!).val (f l.val) i else 0 ⦄ := by
  have big := hw.max
  unfold binary.planes_loop0_loop0_loop0_loop0
  refine index_loop _ (fun k r => Adds τ W.val o r fun i => if n.val ≤ i / 64 ∧ i / 64 < n.val + k then
    τ.byte phi.val * given τ S.val (v.val[(a.val[l.val]!).val]!).val (f l.val) i else 0) _ _ _ _ (by simp) ⟨ho, fun i _ => by dsimp only; rw [if_neg (by simp), add_zero]⟩ ?_ ?_
  · intro w it it' r hk e h
    simp only [binary.planes_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair, getS b w (by omega), getA (M := 4#usize) _ l hl,
      alloc.vec.Vec.index_slice_index]
    step with vget v _ (ha _ hl) as ⟨u, hu⟩
    step as ⟨k, hk'⟩
    step with kept_spec hw u k S (by omega) hS as ⟨y, hy⟩
    step with add_word τ hw W hW r h.1 n w (by omega) phi as ⟨r', g⟩
    refine ⟨_, rfl, h.trans τ g fun i hi => ?_⟩
    by_cases c : i / 64 = n.val + w.val
    · rw [if_neg (by omega), if_pos c, if_pos (by omega), zero_add, bitE, UScalar.val_and, Nat.testBit_and, hy _ (Nat.mod_lt _ (by norm_num)),
        hb.2 _ hl _ (by omega), given, ← hu, hk', ← c, Nat.div_add_mod, ← wordOf, word_bit _ _ _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]
    · rw [if_neg c, add_zero]; simp only [show i / 64 < n.val + (w.val + 1) ↔ i / 64 < n.val + w.val by omega]
  · intro it it' r e h
    simp only [binary.planes_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
variable (phi : Slice U8) (hp : phi.val.length = v.val.length) (s : Usize) (hs : s.val < 2 ^ 16)
omit hw hW hS ha hb hm in
/-- What lane l of step s adds. -/
def added (l i : ℕ) : τ.E := if 4 * s.val + l < v.val.length then
  τ.byte (phi.val[(a.val[l]!).val]!).val * given τ S.val (v.val[(a.val[l]!).val]!).val (f l) i else 0
include hp hs
theorem add_block (o : Kept) (ho : o.val.val.length = 8 * W.val) :
    binary.planes_loop0_loop0_loop0 ⟨0#usize, stream.LANES⟩ v phi W S o s a b n m ⦃ r => Adds τ W.val o r fun i =>
      if n.val ≤ i / 64 ∧ i / 64 < n.val + m.val then ∑ l ∈ Finset.range 4, added τ v S a (f := f) phi s l i else 0 ⦄ := by
  have big := hw.max
  have four := lanes4
  unfold binary.planes_loop0_loop0_loop0
  refine index_loop _ (fun k r => Adds τ W.val o r fun i => if n.val ≤ i / 64 ∧ i / 64 < n.val + m.val then
    ∑ l ∈ Finset.range k, added τ v S a (f := f) phi s l i else 0) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · intro l it it' r hl e h
    rw [four] at hl
    simp only [binary.planes_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, getA (M := 4#usize) _ l hl, getS phi _ (hp ▸ ha _ hl)]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    split
    · rename_i c
      rw [bind_tc_ok]
      step with add_lane τ hw W hW v S hS a ha b n m hb hm r h.1 l hl as ⟨r', g⟩
      refine ⟨_, rfl, h.trans τ g fun i _ => ?_⟩
      rw [Finset.sum_range_succ, added, if_pos (show 4 * s.val + l.val < v.val.length by scalar_tac)]
      split_ifs <;> simp
    · rename_i c
      rw [bind_tc_ok]
      step with add_lane τ hw W hW v S hS a ha b n m hb hm r h.1 l hl as ⟨r', g⟩
      refine ⟨_, rfl, h.trans τ g fun i _ => ?_⟩
      rw [Finset.sum_range_succ, added, if_neg (show ¬ 4 * s.val + l.val < v.val.length by scalar_tac), Eng.byte_zero]
      split_ifs <;> simp
  · intro it it' r e h
    simp only [binary.planes_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, four ▸ h⟩
omit hb hm in
theorem add_streams (o : Kept) (ho : o.val.val.length = 8 * W.val) (P : Usize) (hP : P.val = (W.val + 16) / 17) {four} (h4 : Ahead four f 0) :
    binary.planes_loop0_loop0 ⟨0#usize, P⟩ v phi W S four o s a ⦃ _ r => Adds τ W.val o r fun i =>
      ∑ l ∈ Finset.range 4, added τ v S a (f := f) phi s l i ⦄ := by
  have big := hw.max
  have w17 := words17
  unfold binary.planes_loop0_loop0
  refine index_loop _ (fun k (y : stream.Four × Kept) => Ahead y.1 f k ∧ Adds τ W.val o y.2 fun i => if i / 64 < 17 * k then
    ∑ l ∈ Finset.range 4, added τ v S a (f := f) phi s l i else 0) _ _ _ _ (by simp) ⟨h4, ho, by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, r⟩ hk e ⟨h0, h⟩
    dsimp only at h0 h
    simp only [binary.planes_loop0_loop0.body, e, bind_tc_ok]
    step with block_spec (laws hw) h0 as ⟨b, x', b1, b2, b3⟩
    step as ⟨n, hn⟩
    step as ⟨i, hi⟩
    have c : (if i < stream.WORDS then W - n else ok stream.WORDS) ⦃ m => m.val = min (n.val + 17) W.val - n.val ⦄ := by
      split
      · step as ⟨m, hm⟩; scalar_tac
      · simp only [spec_ok]; scalar_tac
    step with c as ⟨m, hm⟩
    rw [w17] at hn
    step with add_block τ hw W hW v S hS a ha b n m ⟨b1, hn ▸ b2⟩ (by omega) phi hp s hs r h.1 as ⟨r', g⟩
    refine ⟨_, rfl, b3, h.trans τ g fun j hj => ?_⟩
    split_ifs <;> first | omega | simp
  · rintro it it' ⟨x, r⟩ e ⟨_, h⟩
    simp only [binary.planes_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.1, fun i hi => by rw [h.2 i hi]; dsimp only; rw [if_pos (by omega)]⟩
end Bn

end Refine.PingoHelped.Ahead
