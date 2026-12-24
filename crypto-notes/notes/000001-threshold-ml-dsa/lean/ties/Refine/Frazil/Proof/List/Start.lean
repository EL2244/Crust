import Refine.Frazil.Proof.List.Tags
/-! # The entry List, and the terms for the keys of the coin -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext]

theorem room_val : sources.ROOM.val = 4352 := by unfold sources.ROOM; rfl
theorem coin_spec (W : Words64) (y : Usize) (h : y.val < 128) : sources.coin y ⦃ r => r.val = coinAt y.val ⦄ := by
  have := umax W; have := room_val
  unfold sources.coin coinAt
  refine spec_bind (Pₘ := fun a => a.val = 2097152) ?_ fun a ha => ?_
  · refine spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by simp) (by rw [show System.Platform.numBits = 64 from W]; simp)) fun a ha => ?_
    rw [ha.1, Usize.size, Usize.numBits, UScalarTy.numBits, W]; rfl
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  scalar_tac
theorem coin_key_spec (W : Words64) (y i : Usize) (h : y.val < 128) (hi : i.val < 32) :
    sources.coin_key y i ⦃ r => r.val = coinKeyAt y.val i.val ⦄ := by
  have := umax W
  unfold sources.coin_key coinKeyAt
  refine spec_bind (coin_spec W y h) fun a ha => ?_
  have : a.val < 2 ^ 40 := by rw [ha, coinAt]; omega
  step*
/-- A wanted value as its block, slot and owner. -/
def wanted (w : sources.Want) : ℕ × ℕ × ℕ := (w.block.val, w.slot.val, w.owner.val)
def gateOf (y l : ℕ) : List (ℕ × ℕ × ℕ) := [(coinKeyAt y l, 0, 2 ^ l), (coinKeyAt y l + 2, 0, 0), (coinKeyAt y l + 4, 0, 0)]
theorem coin_wants_spec (W : Words64) (all : Slice Usize) (me y : Usize) (h : y.val < 128) (ha : ∀ x ∈ all.val, x.val < 32)
    (hl : all.val.length ≤ 32) (hm : me ∈ all.val) : list.coin_wants all me y ⦃ w own =>
      w.val.map wanted = [(coinAt y.val, 0, 0), (coinAt y.val + 2, 0, 0)] ++ (nats all.val).flatMap (gateOf y.val) ∧
      (w.val.map wanted)[own.val]? = some (coinKeyAt y.val me.val, 0, 2 ^ me.val) ⦄ := by
  have := umax W
  unfold list.coin_wants
  refine spec_bind (coin_spec W y h) fun a ea => ?_
  have : a.val < 2 ^ 40 := by rw [ea, coinAt]; omega
  have hl' : (Slice.len all).val ≤ 32 := by simpa using hl
  step as ⟨i, hi⟩
  step as ⟨_, _⟩
  refine spec_bind (push_at W _ _ (by simp)) fun w1 e1 => ?_
  step as ⟨b, eb⟩
  refine spec_bind (push_at W _ _ (by simp [e1])) fun w2 e2 => ?_
  unfold list.coin_wants_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec sources.Want × Usize) => x.1.val.length = 2 + 3 * k ∧
    x.1.val.map wanted = [(coinAt y.val, 0, 0), (coinAt y.val + 2, 0, 0)] ++ (nats (all.val.take k)).flatMap (gateOf y.val) ∧
    (me ∈ all.val.take k → (x.1.val.map wanted)[x.2.val]? = some (coinKeyAt y.val me.val, 0, 2 ^ me.val))) _ _ _ _ (by simp)
    ⟨by simp [e1, e2], by simp [e1, e2, wanted, ea, eb, nats], by simp⟩ ?_ ?_
  · rintro j it it' ⟨v, own⟩ hj e ⟨h1, h2, h3⟩
    have hj : j.val < all.val.length := by simpa using hj
    dsimp only at h1 h2 h3
    have lt := ha _ (List.getElem_mem hj)
    simp only [list.coin_wants_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.slice_index_eq all j hj]
    refine spec_bind (coin_key_spec W y _ h lt) fun block hb => ?_
    have : block.val < 2 ^ 40 := by rw [hb, coinKeyAt, coinAt]; omega
    refine spec_bind (Pₘ := fun o => o = if all.val[j.val] = me then v.len else own) (by split <;> simp) fun o ho => ?_
    refine spec_bind (shl_one _ lt) fun bit hbit => ?_
    refine spec_bind (push_at W _ _ (by omega)) fun v1 e1 => ?_
    step as ⟨b1, f1⟩
    refine spec_bind (push_at W _ _ (by simp [e1]; omega)) fun v2 e2 => ?_
    step as ⟨b2, f2⟩
    refine spec_bind (push_at W _ _ (by simp [e1, e2]; omega)) fun v3 e3 => (spec_ok _).2 ?_
    have all3 : v3.val.map wanted = v.val.map wanted ++ gateOf y.val all.val[j.val].val := by
      simp [e1, e2, e3, wanted, gateOf, hb, hbit, f1, f2]
    refine ⟨_, rfl, by simp [e1, e2, e3, h1]; omega, ?_, fun hm => ?_⟩
    · rw [all3, h2, List.take_succ_eq_append_getElem hj, nats_append, List.flatMap_append, List.append_assoc]; simp [nats]
    · rw [all3, ho]
      split <;> rename_i c
      · rw [List.getElem?_append_right (by simp), c]; simp [gateOf]
      · rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at hm
        have := h3 (hm.resolve_right (Ne.symm c))
        rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]
  · rintro it it' ⟨v, own⟩ e ⟨-, h2, h3⟩
    simp only [list.coin_wants_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h2, h3 (by simpa using hm)⟩

theorem wanted_coin {k : seed_engine.keys.Keys} {w : List sources.Want} {y : ℕ} {all : List ℕ} (hk : Seeded k) (hy : y < 128)
    (ha : ∀ x ∈ all, x < 32) (hl : all.length ≤ 32)
    (e : w.map wanted = [(coinAt y, 0, 0), (coinAt y + 2, 0, 0)] ++ all.flatMap (gateOf y)) : Wanted k w ∧ w.length = 2 + 3 * all.length := by
  have len : w.length = 2 + 3 * all.length := by
    have := congrArg List.length e
    rw [List.length_map, List.length_append, List.length_flatMap, show (fun a => (gateOf y a).length) = fun _ => 3 from rfl] at this
    simpa [Nat.mul_comm] using this
  refine ⟨⟨by omega, fun x hx => ?_⟩, len⟩
  have : wanted x ∈ w.map wanted := List.mem_map_of_mem hx
  have s := hk.valid.2.2.2.2.1
  simp only [e, List.mem_append, List.mem_cons, List.mem_flatMap, gateOf, wanted, Prod.mk.injEq, List.not_mem_nil, or_false, coinKeyAt,
    coinAt] at this
  rcases this with (h | h) | ⟨l, hl, h | h | h⟩ <;> first | omega | (have := ha l hl; omega)

theorem start_spec : Starts := by
  intro aes hX s hs S μ rid coin positions digests out waits index hS hi hc hp hd ho x
  have W := hX.words
  have := umax W
  have sizes := wide_sizes hs.row
  unfold list.List.start
  simp only [uncurry_apply_pair]
  step as ⟨all, ha⟩
  have small : ∀ x ∈ nats all.val, x < 32 := fun x hx => (mem_rising.1 (ha ▸ hx)).1
  have la : all.val.length = s.share.group.profile.t.val := by rw [← nats_length, ha, hS.1]
  have mem : s.share.me ∈ all.val := by
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (show s.share.me.val ∈ nats all.val from ha ▸ signs_mem hs.row hS)
    exact UScalar.eq_of_val_eq e ▸ hx
  refine spec_bind (coin_wants_spec W all.deref s.share.me coin.index hc (fun x hx => small _ (List.mem_map_of_mem (by simpa using hx)))
    (by simp; omega) (by simpa using mem)) fun ⟨wants, own⟩ ⟨e1, e2⟩ => ?_
  rw [deref_val] at e1
  obtain ⟨good, len⟩ := wanted_coin hs.seeded.1 hc small (by simp; omega) e1
  simp only [uncurry_apply_pair, lift, seeds_eq, bind_tc_ok]
  refine spec_bind (expand_spec hX (seedKeys s) hs.seeded.1 rid wants.deref _ _ (by simpa using good) ⟨by simp, by simp [Std.Array.empty]⟩) fun drawn ⟨k1, k2, _⟩ => ?_
  rw [deref_val] at k1 k2
  have pts : elsK drawn.k.val = x.1.points := by
    have := List.map_map (f := wanted) (g := fun z : ℕ × ℕ × ℕ => (ofBatch aes (seedKeys s) (bytes rid.val)).pointK z.1 z.2.1 z.2.2) (l := wants.val)
    rw [k1, ← show _ = wants.val.map fun w => (ofBatch aes (seedKeys s) (bytes rid.val)).pointK w.block.val w.slot.val w.owner.val from this, e1, ha]
    simp [x, starts, gateOf, List.map_flatMap, ident]
  obtain ⟨lo, eo⟩ := List.getElem?_eq_some_iff.1 e2
  have lk : drawn.own_k.val.length = wants.val.length := by simpa [elsK] using congrArg List.length k2
  have lp : drawn.k.val.length = 2 + 3 * s.share.group.profile.t.val := by
    have := congrArg List.length k1; simp only [elsK, List.length_map] at this; simp at len; omega
  refine spec_bind (list_spec s.share.group S μ coin digests W (by omega)) fun first0 hf0 => ?_
  unfold rule.HIDDEN_COIN
  simp only [holds_eq, zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Pₘ := fun b => index = b) (by split <;> step* <;> simp_all) ?_
  rintro _ rfl
  refine spec_bind (formed_spec _ first0 _) fun first hf => ?_
  rw [hf0] at hf
  step as ⟨_, _⟩
  simp only [if_true, bind_tc_ok, bind_assoc]
  rw [Shelf.index_eq' drawn.own_k own (by simpa [lk] using lo)]
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    uncurry_apply_pair, bind_assoc]
  refine spec_bind (encodeK_spec _ _ (by simp; omega)) fun key hk => ?_
  have eown : elK (drawn.own_k.val[own.val]'(by simpa [lk] using lo)) =
      (ofBatch aes (seedKeys s) (bytes rid.val)).ownK (coinKeyAt coin.index.val s.share.me.val) (2 ^ s.share.me.val) := by
    have := List.getElem_of_eq k2 (i := own.val) (by simpa [elsK, lk] using lo)
    simp only [elsK, List.getElem_map, wanted, Prod.mk.injEq] at this eo
    rw [this, eo.1, eo.2.2]
  rw [tags_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun z : zeroize.Zeroizing (alloc.vec.Vec U8) => bytes z.val.val = if Guarded s.share.group.profile then [] else bytes key.val) ?_ fun z hz => ?_
  · obtain ⟨m, em⟩ := wipe_u8 key.val
    by_cases g : Guarded s.share.group.profile <;> simp [g, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, em]
  step as ⟨chain, hch⟩
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
  rw [Shelf.index_eq' drawn.own_k own (by simpa [lk] using lo), bind_tc_ok]
  let l : list.List := ⟨coin, positions, S, μ, first, first, 0#usize, chain, drawn.k, alloc.vec.Vec.new U8,
    alloc.vec.Vec.with_capacity _ positions.len, alloc.vec.Vec.with_capacity _ positions.len, alloc.vec.Vec.with_capacity _ positions.len, waits,
    drawn.own_k.val[own.val]'(by simpa [lk] using lo), index, alloc.vec.Vec.with_capacity _ positions.len⟩
  have el : opened l = x.1 := by
    simp only [opened, l, pts, hf, hch, deref_val, hz, hk, eown]
    simp [x, starts, ident, nats, owned]
  refine spec_bind (weight_spec W s hs l 0#usize hS.2.1 (by simp; omega)) fun w hw => ?_
  step as ⟨a, ea⟩
  step as ⟨a', ea'⟩
  step as ⟨b, eb⟩
  step as ⟨b', eb'⟩
  step as ⟨out', eo'⟩
  subst eo'
  refine spec_bind (put_k_spec W s hs l list.COIN 0#usize _ out' hS (by simp) (by omega)) fun ⟨_, r⟩ ⟨_, hr⟩ => (spec_ok _).2 ⟨el, ?_, ?_, ?_⟩
  · have p0 := List.getElem_of_eq pts (i := 0) (by simp [elsK]; omega)
    have p1 := List.getElem_of_eq pts (i := 1) (by simp [elsK]; omega)
    simp only [elsK, List.getElem_map] at p0 p1
    rw [hr, el, show list.COIN.val = 0 by unfold list.COIN; rfl]
    simp only [elsK, Array.to_slice, Array.make, Slice.from_val, Array.from_val, List.map_cons, List.map_nil, ea', eb', ea, eb, hw, el]
    simp [p0, p1, x, starts]
  · simp [x, starts, paddedK_length]
  · refine ⟨hS, ?_, by simp [x, starts, hp], by simp [x, starts], by simp [x, starts], by simp [x, starts], hi, by simp [x, starts]⟩
    rw [← pts, elsK, List.length_map, lp]

theorem gates_spec (W : Words64) (x : alloc.vec.Vec seed_engine.k.K) (w a b : seed_engine.k.K) (terms : alloc.vec.Vec seed_engine.k.K)
    (h : x.val.length = 2 + 3 * terms.val.length) (ht : terms.val.length ≤ 32) :
    list.List.keys_loop ⟨0#usize, terms.len⟩ x w ⟨Array.make 2#usize [a, b]⟩ terms ⦃ r => r.val.length = terms.val.length ∧
      ∀ n < terms.val.length, elK r.val[n]! =
        (elK x.val[2 + 3 * n]! + (elK x.val[3 + 3 * n]! * elK a + elK x.val[4 + 3 * n]! * elK b)) * elK w ⦄ := by
  have := umax W
  unfold list.List.keys_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec seed_engine.k.K) => r.val.length = terms.val.length ∧ ∀ n < k, elK r.val[n]! =
    (elK x.val[2 + 3 * n]! + (elK x.val[3 + 3 * n]! * elK a + elK x.val[4 + 3 * n]! * elK b)) * elK w) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < terms.val.length := by simpa using hj
    simp only [list.List.keys_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Keys.full_slice]
    step as ⟨i0, f0⟩
    step as ⟨i1, f1⟩
    step as ⟨k, ek⟩
    step as ⟨i2, f2⟩
    step as ⟨i3, f3⟩
    step as ⟨i4, f4⟩
    step as ⟨i5, f5⟩
    step as ⟨two, e2, l2⟩
    have two' : two.val = [x.val[3 + 3 * j.val]!, x.val[4 + 3 * j.val]!] := by
      rw [e2, getElem!_pos x.val _ (by omega), getElem!_pos x.val _ (by omega), List.slice, f5, f4, f3, f2,
        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), show 5 + 3 * j.val - (3 + 3 * j.val) = 2 by omega]
      simp only [show 3 + 3 * j.val + 1 = 4 + 3 * j.val by omega, List.take_succ_cons, List.take_zero]
    refine spec_bind (dotK_spec _ _ (by simp [two'])) fun d hd => ?_
    step as ⟨k2, e3⟩
    step as ⟨k3, e4⟩
    rw [Shelf.index_mut_eq' r j (by omega), bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using h1, fun n hn => ?_⟩
    by_cases c : n = j.val
    · subst c
      simp only [alloc.vec.Vec.set_val_eq]
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, e4, e3, hd, ek, two', getElem!_pos x.val (2 + 3 * j.val) (by omega)]
      simp [dot, elsK, f1, f0, Array.make]
    · have := h2 n (by omega)
      simpa only [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
  · rintro it it' r e ⟨h1, h2⟩
    simp only [list.List.keys_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2⟩

theorem keys_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (l : list.List) (out : alloc.vec.Vec U8)
    (hS : Signs s.share.group.profile s.share.me.val l.signers.val) (hp : l.points.val.length = 2 + 3 * s.share.group.profile.t.val)
    (hc : l.shown.val.length = 64) (ho : out.val.length < 2 ^ 50) : list.List.keys l s out ⦃ r =>
      bytes r.val = bytes out.val ++ (opened l).coinKeys s ∧ ((opened l).coinKeys s).length = 32 * s.share.group.profile.t.val ⦄ := by
  have := umax W
  have sizes := wide_sizes hs.row
  refine spec_mono (P₀ := fun r => bytes r.val = bytes out.val ++ (opened l).coinKeys s) ?_ fun r hr =>
    ⟨hr, by simp [Opened.coinKeys, paddedK_length]⟩
  unfold list.List.keys
  refine spec_bind (weight_spec W s hs l 0#usize hS.2.1 (by simp; omega)) fun w hw => ?_
  have get (i : ℕ) (h : i < l.points.val.length) : elK l.points.val[i] = (opened l).points.getD i 0 := by
    simp [opened, elsK, h]
  step as ⟨x0, e0⟩
  step as ⟨s0, f0, _⟩
  step as ⟨y0, g0⟩
  step as ⟨z0, h0⟩
  step as ⟨x1, e1⟩
  step as ⟨s1, f1, _⟩
  step as ⟨y1, g1⟩
  step as ⟨z1, h1⟩
  have gap0 : elK z0 = (opened l).points.getD 0 0 + kOf (((opened l).shown.drop (32 * 0)).take 32) := by
    rw [h0, e0, get, g0, f0]; simp [opened, List.slice, bytes_take, List.take_take]
  have gap1 : elK z1 = (opened l).points.getD 1 0 + kOf (((opened l).shown.drop (32 * 1)).take 32) := by
    rw [h1, e1, get, g1, f1]; simp [opened, bytes_drop]
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO s.share.group.profile.t rfl as ⟨t0, _, lt⟩
  have lt : t0.val.length = s.share.group.profile.t.val := lt
  refine spec_bind (gates_spec W l.points w z0 z1 t0 (by omega) (by omega)) fun terms ⟨l1, ht⟩ => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (add_tags_spec s hs l terms.slice hS (l1.trans lt)) fun t ⟨l2, tags⟩ => ?_
  have l2 : t.val.length = terms.val.length := l2
  refine spec_bind (put_k_spec W s hs l list.KEYS 0#usize t out hS (by omega) ho) fun ⟨_, r⟩ ⟨_, hr⟩ => (spec_ok _).2 ?_
  rw [hr, show list.KEYS.val = 1 by unfold list.KEYS; rfl, Opened.coinKeys]
  congr 2
  refine Gaps.elsK_ext (by simp; omega) fun n hn => ?_
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  dsimp only
  rw [← gap0, ← gap1, ← get _ (by omega), ← get _ (by omega), ← get _ (by omega), tags n (l2 ▸ hn), show terms.slice.val = terms.val from rfl, ht n (by omega), hw,
    getElem!_pos l.points.val _ (by omega), getElem!_pos l.points.val _ (by omega), getElem!_pos l.points.val _ (by omega)]
  rfl

end Refine.Frazil.Proof.Lists
