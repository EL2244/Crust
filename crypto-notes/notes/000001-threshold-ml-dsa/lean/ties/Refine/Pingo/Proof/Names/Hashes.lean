import Refine.Pingo.Statement.Names
import Refine.Pingo.Proof.Hash
import Refine.Mldsa.Proof.Wipe
import Refine.Mldsa.Proof.Basic
/-! # The hashes of a pool and a block -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem Nm.two_length (n : ℕ) : (two n).length = 2 := by simp [two]
theorem Nm.put16_length (v : ℤ) : (put16 v).length = 16 := by simp [put16]
theorem Nm.flat_length {α : Type} (g : α → Bytes) (n : ℕ) (h : ∀ a, (g a).length = n) (l : List α) : (l.flatMap g).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, h, Nat.mul_succ, Nat.add_comm]
theorem Nm.wipe_bytes (v : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
theorem Nm.wipe_array {N : Usize} (v : Std.Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) v
  rw [hm]; exact (spec_ok _).2 trivial

/-- A loop that appends the w bytes g x for each item x of the list l. -/
theorem Nm.append_loop {α : Type} (hw : Words64) (l : List α) (g : α → Bytes) (w : ℕ) (hg : ∀ a, (g a).length = w) (hb : w ≤ 16)
    (body) (n : Usize) (out : alloc.vec.Vec U8) (hn : n.val = l.length) (hl : l.length < 2 ^ 32) (ho : out.length < 2 ^ 60)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec U8) (h : i.val < l.length), nextOf it = ok (some i, it') → v.length + w ≤ Usize.max →
      body (it, v) ⦃ r => ∃ v', r = .cont (it', v') ∧ bytes v'.val = bytes v.val ++ g l[i.val] ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done v)) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => bytes r.val = bytes out.val ++ l.flatMap g ⦄ := by
  refine index_loop body (fun k v => bytes v.val = bytes out.val ++ (l.take k).flatMap g) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have hi' : i.val < l.length := by omega
    have lv : v.length = out.length + w * i.val := by
      have := congrArg List.length hv
      rw [bytes_length, List.length_append, bytes_length, Nm.flat_length g w hg, List.length_take, min_eq_left hi'.le] at this
      exact this
    refine spec_mono (hs i it it' v hi' e ?_) ?_
    · rw [hw.max, lv]; have : w * i.val ≤ 16 * 2 ^ 32 := Nat.mul_le_mul hb (by omega); omega
    · rintro r ⟨v', rfl, h⟩
      refine ⟨v', rfl, ?_⟩
      rw [h, hv, List.take_succ_eq_append_getElem hi', List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · intro it it' v e hv
    rw [hd it it' v e, spec_ok]
    exact ⟨v, rfl, by rw [hv, hn, List.take_length]⟩

theorem input_spec (hw : Words64) (x : Digest) (n : Slice Usize) (hn : n.length < 2 ^ 32) :
    names.input x n ⦃ r => bytes r.val = input (bytes x.val) (nats n.val) ⦄ := by
  unfold names.input names.input_loop
  simp only [lift, bind_tc_ok]
  step as ⟨v, hv⟩
  refine spec_mono (Nm.append_loop hw n.val (fun a => two a.val) 2 (fun _ => Nm.two_length _) (by omega) _ _ v (by simp) hn (by simp [hv]) ?_ ?_) ?_
  · intro i it it' v h e hl
    simp only [names.input_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    exact ⟨c, rfl, by rw [hc, bytes_append, to_slice_val, hb, ha]⟩
  · intro it it' v e
    simp [names.input_loop.body, e]
  · intro r hr
    rw [hr, hv, to_slice_val, input, nats, List.flatMap_map]
theorem request_spec (hw : Words64) (n : Slice Usize) (ℓ : engine.Layout) (hn : n.length < 2 ^ 32) :
    names.request n ℓ ⦃ r => bytes r.val = request (nats n.val) ℓ.blocks.val ℓ.attempts.val ⦄ := by
  have m := hw.max
  unfold names.request names.request_loop
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (Nm.append_loop hw n.val (fun a => two a.val) 2 (fun _ => Nm.two_length _) (by omega) _ _ _ (by simp) hn (by simp) ?_ ?_) ?_
  · intro i it it' v h e hl
    simp only [names.request_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    exact ⟨c, rfl, by rw [hc, bytes_append, to_slice_val, hb, ha]⟩
  · intro it it' v e
    simp [names.request_loop.body, e]
  · intro r hr
    have lr : r.val.length = 2 * n.val.length := by
      simpa [Nm.flat_length _ 2 (fun a : Usize => Nm.two_length a.val)] using congrArg List.length hr
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    rw [hd, hb, bytes_append, bytes_append, to_slice_val, to_slice_val, ha, hc, hr, request, nats, List.flatMap_map]
    simp
theorem statement_spec (hw : Words64) (s : Slice U8) (x : Digest) (a : Usize) (t : Slice U8) (hs : Short s) (ht : Short t) :
    names.statement s x a t ⦃ r => bytes r.val = statement (bytes s.val) (bytes x.val) a.val (bytes t.val) ⦄ := by
  have m := hw.max
  unfold names.statement
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨b, hb⟩
  have lv : v.val.length = s.val.length + 64 := by simp [hv, hu]
  step as ⟨w, hw⟩
  have lw : w.val.length = s.val.length + 66 := by simp [hw, lv]
  step as ⟨y, hy⟩
  simp [hy, hw, hv, hu, hb, statement]

variable (hx : Laws)
include hx
theorem pool_spec (x : Digest) (s t : Slice U8) (hs : Short s) (ht : Short t) :
    names.pool x s t ⦃ r => bytes r.val = poolName (bytes x.val) (bytes s.val) (bytes t.val) ⦄ := by
  unfold names.pool
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec hx (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, poolName] using hr
theorem sum_spec (x : Digest) (a : Usize) (s : Slice U8) (hs : Short s) :
    names.sum x a s ⦃ r => bytes r.val = sumName (bytes x.val) a.val (bytes s.val) ⦄ := by
  unfold names.sum
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  refine spec_mono (digest_spec hx (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, sumName, hb] using hr
theorem content_spec (x : Digest) (a : Usize) (y : Digest) (s : Slice U8) (z : Digest) (hs : Short s) :
    names.content x a y s z ⦃ r => bytes r.val = content (bytes x.val) a.val (bytes y.val) (bytes s.val) (bytes z.val) ⦄ := by
  unfold names.content
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  refine spec_mono (digest_spec hx (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, content, hb] using hr
theorem lock_spec (x : Digest) (a : Usize) (key) (hk : Canon key) :
    names.lock x a key ⦃ r => Gives r (lockOf (bytes x.val) a.val (fe key)) 0 ⦄ := by
  unfold names.lock
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  refine spec_mono (hx.xof _ _ (named _ (by simp)) _ (by simp)) fun r hr => ?_
  simpa [parts, lockOf, hb, hc] using hr
theorem turn_name_spec (hw : Words64) (x : Digest) (c : engine.Coins) (s : Slice U8) (hc : c.masked.length < 2 ^ 32) (hs : Short s) :
    names.turn x c s ⦃ r => bytes r.val = turnName (bytes x.val) (bytes c.digest.val) (nats c.masked.val) (bytes s.val) ⦄ := by
  have m := hw.max
  unfold names.turn names.turn_loop
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (Nm.append_loop hw c.masked.val (fun a => two a.val) 2 (fun _ => Nm.two_length _) (by omega) _ _ _ (by simp) hc (by simp) ?_ ?_) ?_
  · intro i it it' v h e hl
    simp only [names.turn_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    exact ⟨b, rfl, by rw [hb, bytes_append, to_slice_val, u16_to_le, ha]; rfl⟩
  · intro it it' v e
    simp [names.turn_loop.body, e]
  · intro r hr
    have lr : r.val.length = 2 * c.masked.val.length := by
      simpa [Nm.flat_length _ 2 (fun a : U16 => Nm.two_length a.val)] using congrArg List.length hr
    refine spec_mono (digest_spec hx (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr' => ?_
    simpa [parts, turnName, hr, nats, List.flatMap_map] using hr'
theorem leaf_spec (hw : Words64) (s : Slice U8) (a : Usize) (salt) (v : Slice I128) (hs : Short s) (hv : v.length < 2 ^ 32) :
    names.leaf s a salt v ⦃ r => bytes r.val = leafName (bytes s.val) a.val (bytes salt.val) (ints v.val) ⦄ := by
  have m := hw.max
  unfold names.leaf names.leaf_loop
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (Nm.append_loop hw v.val (fun a => put16 a.val) 16 (fun _ => Nm.put16_length _) (by omega) _ _ _ (by simp) hv (by simp) ?_ ?_) ?_
  · intro i it it' u h e hl
    simp only [names.leaf_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    exact ⟨b, rfl, by rw [hb, bytes_append, to_slice_val, put16_bytes, ha]⟩
  · intro it it' v e
    simp [names.leaf_loop.body, e]
  · intro r hr
    have lr : r.val.length = 16 * v.val.length := by
      simpa [Nm.flat_length _ 16 (fun a : I128 => Nm.put16_length a.val)] using congrArg List.length hr
    step as ⟨b, hb⟩
    refine spec_bind (digest_spec hx (named _ (by simp)) _ (by simp; scalar_tac)) fun d hd => ?_
    step with Nm.wipe_bytes r
    simpa [parts, leafName, hr, hb, ints, List.flatMap_map] using hd
theorem cover_spec (x : Digest) (a b : Usize) (s : Slice U8) (sd) (hs : Short s) :
    names.cover x a b s sd ⦃ r => bytes r.val = covered (bytes x.val) a.val b.val (bytes s.val) (bytes sd.val) ⦄ := by
  unfold names.cover names.cover_loop
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  refine spec_bind (bytes_spec hx _ (named _ (by simp)) _ (by simp; scalar_tac)) fun c hc => ?_
  have e : names.SD.val = 48 := by simp [names.SD]
  refine spec_mono (fill_loop _ (fun j y => y = sd.val[j]! ^^^ c.val[j]!) _ _ _ (by simp) (by simp [e]) ?_ ?_) ?_
  · intro i it it' y _ hi h _ h2
    simp only [names.cover_loop.body, h, bind_tc_ok]
    step with Mldsa.read_spec c i (by simp; omega) as ⟨p, hp⟩
    step with Mldsa.read_spec y i (by simp; omega) as ⟨q, hq⟩
    simp only [lift, bind_tc_ok]
    step as ⟨z, hz⟩
    rw [hz, hq, hp, h2 _ (.inr le_rfl)]
  · intro it it' y h
    simp [names.cover_loop.body, h]
  · rintro r ⟨hr, -⟩
    simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, hu, hv] at hc
    have hc' : bytes c.val = read (stream cshake "pingo/cover" [bytes x.val, two a.val, two b.val, bytes s.val]) 0 48 := hc
    rw [covered, ← hc']
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < 48 := by simpa using h1
    have := hr i (by simp) (by omega)
    rw [getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi)] at this
    simp only [bytes, List.getElem_map, List.getElem_zipWith, this]
    refine Fin.ext ?_
    simp only [byte_val, UScalar.val_xor]
    exact (Fin.xor_val_of_two_pow (w := 8) _ _).symm

end Refine.Pingo
