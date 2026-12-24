import Refine.PingoHelped.Statement.DealtDeals
import Refine.PingoHelped.Proof.Dealt.Prime
import Refine.PingoHelped.Proof.Dealt.Binary
import Refine.Pingo.Proof.Bodies
import Refine.Pingo.Proof.Names
import Refine.Pingo.Proof.Locks.Views
/-! # The names that read no group -/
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

theorem namedD (l : String) (h : l ∈ ["pingo/dealt-leaf", "pingo/dealt-block", "pingo/dealt-toss", "pingo/dealt-turn", "pingo/dealt-linked",
    "pingo/dealt-view", "pingo/dealt-lock", "pingo/dealt-part", "pingo/dealt-node", "pingo/dealt-root"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem wipe_u8 (v : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := Nm.wipe_bytes v
theorem AreFp.map_fpOf {l w} (h : AreFp l w) : l.map fpOf = w := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, a.2, ih]
theorem AreFp.mem_fpOf {l w} (h : AreFp l w) : ∀ x ∈ l, IsFp x (fpOf x) := by
  induction h with
  | nil => simp
  | cons a _ ih => exact fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ⟨a.1, rfl⟩) (ih x)
theorem putFp_len (x : Fp) : (putFp x).length = 10 := by simp [putFp]
theorem bytes10 : fp.BYTES.val = 10 := by simp [fp.BYTES]

variable (hw : Words64)
include hw
theorem leaf_is (s : Slice U8) (k : Usize) (salt) (v : Slice fp.Fp) (w) (hs : Short s) (h : AreFp v.val w) (hv : v.length < 2 ^ 32) :
    dealt.names.leaf s k salt v ⦃ r => bytes r.val = leafOf (bytes s.val) k.val (bytes salt.val) w ⦄ := by
  have m := hw.max
  have b := bytes10
  unfold dealt.names.leaf dealt.names.leaf_loop
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (index_loop _ (fun k (u : alloc.vec.Vec U8) => bytes u.val = (v.val.take k).flatMap fun a => putFp (fpOf a))
    (fun u : alloc.vec.Vec U8 => bytes u.val = v.val.flatMap fun a => putFp (fpOf a)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' u hi e hu
    have hi : i.val < v.val.length := by simpa using hi
    have lu : u.val.length = 10 * i.val := by
      simpa [Nm.flat_length _ 10 (fun a => putFp_len (fpOf a)), hi.le] using congrArg List.length hu
    simp only [dealt.names.leaf_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ia := h.mem_fpOf a (ha ▸ List.getElem_mem _)
    step with ((residue_calls hw).1 a a _ _ ia ia).2.2.2.2.2 u (by scalar_tac) as ⟨c, hc⟩
    exact ⟨c, rfl, by rw [hc, hu, List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton, ha]⟩
  · intro it it' u e hu
    simpa [dealt.names.leaf_loop.body, e] using hu
  · intro r hr
    have lr : r.val.length = 10 * v.val.length := by
      simpa [Nm.flat_length _ 10 (fun a => putFp_len (fpOf a))] using congrArg List.length hr
    step as ⟨b, hb⟩
    refine spec_bind (digest_spec (laws hw) (namedD _ (by simp)) _ (by simp; scalar_tac)) fun d hd => ?_
    step with wipe_u8 r
    simpa [parts, leafOf, hr, hb, ← h.map_fpOf, List.flatMap_map] using hd
theorem block_root_is (s : Slice U8) (x y : Digest) (hs : Short s) :
    dealt.names.block_root s x y ⦃ r => bytes r.val = blockRoot (bytes s.val) (bytes x.val) (bytes y.val) ⦄ := by
  unfold dealt.names.block_root
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec (laws hw) (namedD _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, blockRoot] using hr
theorem sealed_is (x : Digest) (k : Usize) (s : Slice U8) (hs : Short s) :
    dealt.names.sealed x k s ⦃ r => bytes r.val = sealed (bytes x.val) k.val (bytes s.val) ⦄ := by
  unfold dealt.names.sealed
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  refine spec_mono (digest_spec (laws hw) (namedD _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, sealed, hb] using hr
theorem turn_is (x : Digest) (c : pingo.engine.Coins) (s : Slice U8) (hc : c.masked.length < 2 ^ 32) (hs : Short s) :
    dealt.names.turn x c s ⦃ r => bytes r.val = turnOf (bytes x.val) (bytes c.digest.val) (nats c.masked.val) (bytes s.val) ⦄ := by
  have m := hw.max
  unfold dealt.names.turn dealt.names.turn_loop
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (Nm.append_loop hw c.masked.val (fun a => two a.val) 2 (fun _ => Nm.two_length _) (by omega) _ _ _ (by simp) hc (by simp) ?_ ?_) ?_
  · intro i it it' v h e hl
    simp only [dealt.names.turn_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    exact ⟨b, rfl, by rw [hb, bytes_append, to_slice_val, u16_to_le, ha]; rfl⟩
  · intro it it' v e
    simp [dealt.names.turn_loop.body, e]
  · intro r hr
    have lr : r.val.length = 2 * c.masked.val.length := by
      simpa [Nm.flat_length _ 2 (fun a : U16 => Nm.two_length a.val)] using congrArg List.length hr
    refine spec_mono (digest_spec (laws hw) (namedD _ (by simp)) _ (by simp; scalar_tac)) fun r hr' => ?_
    simpa [parts, turnOf, hr, nats, List.flatMap_map] using hr'
omit hw in
theorem linked_is (x : Digest) (m : Slice (alloc.vec.Vec U8)) (hm : ∀ v ∈ m.val, v.length < 2 ^ 56) :
    dealt.names.linked x m ⦃ r z => let f := linkedOf (bytes x.val) (owned m.val); bytes r.val = read f 0 64 ∧ Gives z f 64 ⦄ := by
  unfold dealt.names.linked
  simp only [lift, bind_tc_ok]
  step with xof_two_spec (namedD "pingo/dealt-linked" (by simp)) (Array.make 1#usize [x.to_slice]).to_slice (by simp) m
    (fun v hv => (hm v hv).trans (by norm_num)) as ⟨s, hs⟩
  have e : parts (Array.make 1#usize [x.to_slice]).to_slice.val ++ owned m.val = bytes x.val :: owned m.val := by simp [parts]
  rw [e] at hs
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, u, h1, h2, h3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2 h3
  exact ⟨by rw [back_val _ _ h1, h2]; rfl, h3⟩
omit hw in
theorem view_is (x : Digest) (c : Slice U8) (m : Slice (alloc.vec.Vec U8)) (hc : Short c) (hm : ∀ v ∈ m.val, v.length < 2 ^ 56) :
    dealt.names.view x c m ⦃ r z => let f := viewOf (bytes x.val) (bytes c.val) (owned m.val); bytes r.val = read f 0 64 ∧ Gives z f 64 ⦄ := by
  unfold dealt.names.view
  simp only [lift, bind_tc_ok]
  step with xof_two_spec (namedD "pingo/dealt-view" (by simp)) (Array.make 2#usize [x.to_slice, c]).to_slice
    (by simpa using hc.trans (show 2 ^ 56 < 2 ^ 61 by norm_num)) m (fun v hv => (hm v hv).trans (by norm_num)) as ⟨s, hs⟩
  have e : parts (Array.make 2#usize [x.to_slice, c]).to_slice.val ++ owned m.val = bytes x.val :: bytes c.val :: owned m.val := by simp [parts]
  rw [e] at hs
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, u, h1, h2, h3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2 h3
  exact ⟨by rw [back_val _ _ h1, h2]; rfl, h3⟩
theorem lock_is (x : Digest) (k : Usize) (a b u v) (ha : IsK a u) (hb : IsL b v) :
    dealt.names.lock x k a b ⦃ r => Gives r (lockOf (bytes x.val) k.val (u, v)) 0 ⦄ := by
  have m := hw.max
  have e1 : fp.EXT_BYTES.val = 30 := by simp [fp.EXT_BYTES]
  have e2 : gf.BYTES.val = 32 := by simp [gf.BYTES]
  unfold dealt.names.lock
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step with ((elements hw).1 a a u u ha ha).2.2.2.2.2 (alloc.vec.Vec.with_capacity U8 i) (by simp) as ⟨k1, h1⟩
  have l1 : k1.val.length = 30 := by simpa [putK, putFp] using congrArg List.length h1
  step with ((binary hw).2.2.1 b b v v hb hb).2.2.2 k1 (by scalar_tac) as ⟨k2, h2⟩
  have l2 : k2.val.length = 62 := by simpa [putL, l1] using congrArg List.length h2
  step as ⟨c, hc⟩
  refine spec_bind ((laws hw).xof _ _ (namedD _ (by simp)) _ (by simp [l2])) fun r hr => ?_
  step with wipe_u8 k2
  simpa [parts, lockOf, hc, h1, h2] using hr
omit hw in
theorem getAll_none' {n k : ℕ} {b : Bytes} (h : getAll k b = none) (hk : k ≤ n) : getAll n b = none := by
  induction hk with
  | refl => exact h
  | step _ ih => rw [getAll_succ, ih]; rfl
omit hw in
theorem getAll_take' {n k : ℕ} (b : Bytes) (h : 10 * n ≤ k) : getAll n (b.take k) = getAll n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [getAll_succ, getAll_succ, ih (by omega), List.drop_take, List.take_take, min_eq_left (by omega)]
theorem residue_reads {r s} (h : Left r s) : dealt.names.residue r ⦃ x r' => Read IsFp 10 getFp r s x r' ⦄ := by
  unfold dealt.names.residue
  refine spec_bind (array_spec h 10#usize) ?_
  rintro ⟨x, r'⟩ ⟨h1, h2⟩
  simp only [uncurry_apply_pair] at h1 h2 ⊢
  by_cases c : 10 ≤ s.length
  · rw [if_pos (by simpa using c)] at h2
    rcases x with a | e
    · simp only [branch_ok, bind_tc_ok]
      step with (residue_calls hw).2.2.2.1 a as ⟨o, ho⟩
      have ea : bytes a.val = s.take 10 := h2.1
      rw [ea] at ho
      have k : ∀ z, Res IsFp z (formed (getFp (s.take 10))) → Read IsFp 10 getFp r s z r' := fun z hz => ⟨h1, by rw [if_pos c]; exact ⟨hz, h2.2⟩⟩
      generalize getFp (s.take 10) = q at ho k
      cases ho <;> simp only [core.option.Option.ok_or, bind_tc_ok, spec_ok]
      · exact k _ ‹IsFp _ _›
      · exact k _ rfl
    · exact h2.1.elim
  · rw [if_neg (by simpa using c)] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, by rw [if_neg c]; exact ⟨rfl, rfl⟩⟩
theorem residues_runs (b : Slice U8) (n : Usize) (hn : n.val < 2 ^ 32) :
    Runs (dealt.names.residues b n) (within (bytes b.val) (residues n.val) []).run (Res fun r z => AreFp r.val z.1) := by
  have m := hw.max
  obtain ⟨B, hB⟩ : ∃ B, B = bytes b.val := ⟨_, rfl⟩
  rw [← hB]
  have e : (within B (residues n.val) []).run = some (if B.length = 10 * n.val then (getAll n.val B).elim (.error .Malformed) fun v => .ok (v, [])
      else .error .Malformed) := by
    rw [run_within, residues, run_bind, run_take]
    by_cases c : 10 * n.val ≤ B.length
    · rw [if_pos c]
      simp only [Option.bind_eq_bind, Option.bind_some, run_orElse, getAll_take' B le_rfl]
      rcases getAll n.val B with _ | v
      · simp
      · simp only [Option.elim, Option.map_some, List.drop_eq_nil_iff]
        by_cases d : B.length = 10 * n.val
        · rw [if_pos d, if_pos d.le]
        · rw [if_neg d, if_neg (by omega)]
    · rw [if_neg c, if_neg (by omega)]; rfl
  rw [e]
  refine Runs.some ?_
  unfold dealt.names.residues dealt.names.residues_loop
  step with reader_new_spec as ⟨r, _, l0⟩
  rw [← hB] at l0
  refine span_loop stepsSize _ (fun k (x : pingo.wire.Reader × alloc.vec.Vec fp.Fp) => 10 * k ≤ B.length ∧ Left x.1 (B.drop (10 * k)) ∧
    x.2.length = k ∧ ∃ w, getAll k B = some w ∧ AreFp x.2.val w) _ _ _ _ ⟨by simp, l0, rfl, [], rfl, .nil⟩ ?_ ?_
  · rintro i it it' ⟨r, v⟩ - hi e ⟨h1, h2, h3, w, h4, h5⟩
    simp only [dealt.names.residues_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with residue_reads hw h2 as ⟨x, r', hx⟩
    obtain ⟨-, hx⟩ := hx
    rw [List.length_drop] at hx
    split at hx
    · rcases eg : getFp ((B.drop (10 * i.val)).take 10) with _ | y <;> rw [eg] at hx <;> rcases x with a | er <;> try exact hx.1.elim
      · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
        refine .inr ⟨_, rfl, ?_⟩
        rw [getAll_none' (k := i.val + 1) (by rw [getAll_succ, h4, eg]; rfl) hi]
        split <;> exact hx.1
      · simp only [branch_ok, bind_tc_ok]
        step as ⟨v1, hv⟩
        refine .inl ⟨_, rfl, by omega, by simpa [Nat.mul_succ] using hx.2, by simp [hv]; exact h3, w ++ [y], by rw [getAll_succ, h4, eg]; rfl, ?_⟩
        rw [hv]; exact List.rel_append h5 (.cons hx.1 .nil)
    · obtain ⟨rfl, rfl⟩ := hx
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      rw [if_neg (by omega)]; rfl
  · rintro it it' ⟨r, v⟩ e ⟨h1, h2, h3, w, h4, h5⟩
    have mx : max (0#usize).val n.val = n.val := by simp
    simp only [mx] at h1 h2 h4
    simp only [dealt.names.residues_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with done_spec h2 as ⟨d, hd⟩
    subst hd
    split
    · rename_i c
      simp only [branch_ok, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [if_pos (by rw [List.drop_eq_nil_iff] at c; omega), h4]; exact h5
    · rename_i c
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [if_neg (by rw [List.drop_eq_nil_iff] at c; omega)]; rfl

omit hw in
theorem hashes' : Hashes := fun hw x y s _ k m hs _ hm =>
  ⟨fun salt v w h hv => leaf_is hw s k salt v w hs h hv, block_root_is hw s x y hs, sealed_is hw x k s hs, fun c hc => turn_is hw x c s hc hs,
    linked_is x m hm, view_is x s m hs hm, lock_is hw x k, residues_runs hw⟩

end Refine.PingoHelped.Dealt
