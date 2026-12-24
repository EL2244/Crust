import Refine.PingoHelped.Proof.Dealt.Binary
import Refine.PingoHelped.Proof.Dealt.Claim
/-! # The points of a checker in L -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Finset (range)
open AdjoinRoot (of)
open ControlFlow Rust.Scalar Gf
open Refine.Pingo.Eng (getS and_one_shift testBit_number)

namespace Gf
theorem weighed_eq (f : Flow) (g : ℕ → B) (n i : ℕ) : weighed f ((List.range n).map g) i =
    some (∑ l ∈ range n, ofL (number (read f (i + 32 * l) 32)) * of _ (g l), i + 32 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weighed, List.range_succ, List.map_append, List.foldlM_append]
    show (weighed f ((List.range n).map g) i).bind _ = _
    rw [ih, Finset.sum_range_succ, Nat.mul_succ, ← Nat.add_assoc]; rfl
theorem ofB_bit (b : Bool) : ofB b.toNat = if b then 1 else 0 := by cases b; exacts [ofB_zero, isB_one.2]
theorem nats_at (s : Slice U8) (i : ℕ) (h : i < s.val.length) : (nats s.val)[i]! = (s.val[i]!).val := by simp [nats, h]
/-- One weight times one gap. -/
theorem weigh_step {s f i o v} (h : Gives s f i) (ho : IsL o v) (gap : U8) {γ : Type} (k : gf.Big → mldsa.keccak.Stream → Result γ) (post : γ → Prop)
    (hk : ∀ o' s', IsL o' (v + ofL (number (read f i 32)) * of _ (ofB gap.val)) → Gives s' f (i + 32) → k o' s' ⦃ post ⦄) :
    (do let (b, s') ← gf.Big.draw s
        let b1 ← gf.Big.times_small b gap
        let o' ← gf.Big.plus o b1
        k o' s') ⦃ post ⦄ :=
  spec_bind (draw_spec h) fun _ ⟨h1, h2⟩ => spec_bind (times_small_any h1 gap) fun _ h3 => spec_bind (plus_spec ho h3) fun _ h4 => hk _ _ h4 h2
theorem small_runs {s f i} (mask tw : Slice U8) (h : Gives s f i) (chi : U16) (h1 : 13 ≤ mask.length) (h2 : 13 ≤ tw.length) :
    Runs (relation.small chi mask tw s) (smallOf chi.val (nats mask.val) (nats tw.val) f i) (Drew IsL f) := by
  have sb : pingo.params.SCORE_BITS.val = 13 := by simp [pingo.params.SCORE_BITS]
  rw [smallOf, weighed_eq]
  unfold relation.small relation.small_loop
  refine Glaze.Runs.some (index_loop _ (fun k (x : mldsa.keccak.Stream × gf.Big) => Gives x.1 f (i + 32 * k) ∧ IsL x.2 (∑ l ∈ range k,
    ofL (number (read f (i + 32 * l) 32)) * of _ (ofB (nats mask.val)[l]! + ofB (nats tw.val)[l]! + if chi.val.testBit l then 1 else 0)))
    _ _ _ _ (by simp) ⟨by simpa using h, by simpa using isL_zero⟩ ?_ ?_)
  · rintro l it it' ⟨w, o⟩ hl e ⟨g1, g2⟩
    rw [sb] at hl
    have m1 : l.val < mask.val.length := by simp at h1; omega
    have m2 : l.val < tw.val.length := by simp at h2; omega
    have sh : chi >>> l ⦃ r => r.val = chi.val >>> l.val ⦄ := by clear g2; step as ⟨r, hr, _⟩; exact hr
    simp only [relation.small_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, getS mask l m1, getS tw l m2]
    refine spec_bind sh fun r hr => weigh_step g1 g2 _ _ _ fun o' s' k1 k2 => (spec_ok _).2 ⟨_, rfl, by rwa [Nat.mul_succ, ← Nat.add_assoc], ?_⟩
    have b : (UScalar.cast .U8 r &&& 1#u8).val = (chi.val.testBit l.val).toNat := by
      rw [UScalar.val_and, UScalar.cast_val_eq, hr, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow,
        Nat.mod_mod_of_dvd _ (by decide)]
    rwa [Finset.sum_range_succ, nats_at _ _ m1, nats_at _ _ m2, ← ofB_bit, ← b, ← ofB_xor, ← ofB_xor, ← UScalar.val_xor, ← UScalar.val_xor]
  · rintro it it' ⟨w, o⟩ e ⟨g1, g2⟩
    rw [sb] at g1 g2
    simp only [relation.small_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, g2, g1⟩
theorem body_length {s h n k b y} (e : (body s h n k b).run = some (.ok y)) : h ≤ b.length := by
  by_contra c
  rw [body, run_bind, run_get] at e
  simp only [Option.bind_eq_bind, Option.bind_some] at e
  rw [run_bind, run_take, if_neg c] at e
  cases e
theorem parity_spec {m b y} (h : IsLinkBody m b y) (t : Usize) (ht : t.val < 160) : link.Body.parity b t ⦃ r => r.val = (parity y t.val).toNat ⦄ := by
  have l : 20 ≤ b.bytes.val.length := by simpa [← h.2.1] using body_length h.2.2.2.2.2
  unfold link.Body.parity
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨j, hj⟩
  step as ⟨s, hs, _⟩
  rw [and_one_shift s 1#u8 rfl _ _ hs, parity, testBit_number, ← h.2.1, List.getD_eq_getElem _ _ (by simp; omega), hj, hv]
  simp [bytes, hi]
theorem mask_any : ∀ b : Bool, ∀ x < 256, x &&& (256 - b.toNat) % 256 = if b then x else 0 := by decide +kernel
theorem gap_spec (tw : Slice U8) (row : alloc.vec.Vec I32) (m : Usize) (S : Finset ℕ) (hm : m.val ≤ tw.length)
    (hr : ints row.val = (List.range m.val).map fun s => if s ∈ S then 1 else 0) (g : U8) :
    link.small_loop0_loop0 ⟨0#usize, m⟩ tw row g ⦃ r => ofB r.val = ofB g.val + ∑ s ∈ range m.val with s ∈ S, ofB (nats tw.val)[s]! ⦄ := by
  have len : row.val.length = m.val := by simpa [ints] using congrArg List.length hr
  unfold link.small_loop0_loop0
  refine index_loop _ (fun k (r : U8) => ofB r.val = ofB g.val + ∑ s ∈ range k with s ∈ S, ofB (nats tw.val)[s]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro s it it' r hs e h
    have m1 : s.val < tw.val.length := by simp at hm; omega
    have v : (row.val[s.val]'(by omega)).val = if s.val ∈ S then 1 else 0 := by
      have := congrArg (·[s.val]?) hr
      simpa [ints, hs, len] using this
    simp only [link.small_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, getS tw s m1]
    have ix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice I32) row s ⦃ x => x = row.val[s.val]'(by omega) ⦄ := by
      clear h; step as ⟨x, hx⟩; exact hx
    refine spec_bind ix fun x hx => spec_bind (neg8 _) fun n hn => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have c : (IScalar.hcast .U8 x).val = (decide (s.val ∈ S)).toNat := by
      rw [IScalar.hcast_val_eq, hx, v]; by_cases q : s.val ∈ S <;> simp [q]
    rw [UScalar.val_xor, UScalar.val_and, hn, c, mask_any _ _ (U8.lt_succ_max _), ofB_xor, h, Finset.range_add_one, Finset.filter_insert]
    by_cases q : s.val ∈ S
    · rw [if_pos q, if_pos (decide_eq_true q), Finset.sum_insert (by simp), nats_at _ _ m1]; ring
    · rw [if_neg q, if_neg (by simpa using q), ofB_zero, add_zero]
  · intro it it' r e h
    simp only [link.small_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
theorem link_small_runs (hw : Words64) {s f i} (tw : Slice U8) (h : Gives s f i) {m} (tr : Digest) (party : Usize) {b y} (hm : m < 2 ^ 20)
    (hb : IsLinkBody m b y) (hl : m + 160 ≤ tw.length) :
    Runs (link.small tr party b tw s) (linkSmall (bytes tr.val) party.val m y (nats tw.val) f i) (Drew IsL f) := by
  obtain rfl : b.m.val = m := hb.1
  have tv : link.TESTS.val = 160 := by simp [link.TESTS]
  have big := hw.max
  rw [linkSmall, weighed_eq]
  unfold link.small link.small_loop0
  refine Glaze.Runs.some (spec_bind (Pt.tests_new tr party b.m) fun t0 ht0 => ?_)
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec I32 => r.length = b.m.val) (by step as ⟨r, hr⟩; simp [hr]) fun r0 hr0 => ?_
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × link.Tests × alloc.vec.Vec I32 × gf.Big) => Gives x.1 f (i + 32 * k) ∧
    Pt.Tested x.2.1 (bytes tr.val) party.val b.m.val k ∧ x.2.2.1.length = b.m.val ∧ IsL x.2.2.2 (∑ t ∈ range k,
    ofL (number (read f (i + 32 * t) 32)) * of _ (ofB (nats tw.val)[b.m.val + t]! + ∑ s ∈ picked (bytes tr.val) party.val b.m.val t, ofB (nats tw.val)[s]! +
      if parity y t then 1 else 0))) _ _ _ _ (by simp) ⟨by simpa using h, ht0, hr0, by simpa using isL_zero⟩ ?_ ?_
  · rintro t it it' ⟨w, ts, row, o⟩ ht e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    rw [tv] at ht
    simp only [link.small_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (Pt.tests_row g2 _ g3) ?_
    rintro ⟨ts', r⟩ ⟨k1, k2⟩
    have add : b.m + t ⦃ j => j.val = b.m.val + t.val ⦄ := by clear g4; step as ⟨j, hj⟩; exact hj
    refine spec_bind add fun j hj => ?_
    have m1 : j.val < tw.val.length := by simp at hl; omega
    simp only [getS tw j m1, bind_tc_ok]
    refine spec_bind (parity_spec hb t ht) fun q hq => spec_bind (gap_spec tw _ b.m _ (by omega) k2 _) fun g hg =>
      weigh_step g1 g4 _ _ _ fun o' s' k3 k4 => (spec_ok _).2 ⟨_, rfl, by rwa [Nat.mul_succ, ← Nat.add_assoc], k1,
        by simpa [ints] using congrArg List.length k2, ?_⟩
    have sub : (range b.m.val).filter (· ∈ picked (bytes tr.val) party.val b.m.val t.val) = picked (bytes tr.val) party.val b.m.val t.val := by
      ext s; simp [picked]
    rw [sub, UScalar.val_xor, ofB_xor, hq, ofB_bit, ← nats_at _ _ m1, hj, add_right_comm] at hg
    rwa [Finset.sum_range_succ, ← hg]
  · rintro it it' ⟨w, ts, row, o⟩ e ⟨g1, -, -, g2⟩
    rw [tv] at g1 g2
    simp only [link.small_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, g2, g1⟩
end Gf

theorem smallPoints : SmallPoints := by
  intro hw s f i mask tw h
  exact ⟨Gf.small_runs mask tw h, fun m tr party b y => @Gf.link_small_runs hw s f i tw h m tr party b y⟩

end Refine.PingoHelped.Dealt
