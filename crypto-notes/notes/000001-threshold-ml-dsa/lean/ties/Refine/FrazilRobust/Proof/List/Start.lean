import Refine.FrazilRobust.Proof.List.Pads
import Refine.FrazilRobust.Proof.List.Tale
/-! # The entry List, shut, and the terms for the keys of the coin -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open Refine.Frazil.Proof.Lists (wanted gateOf wanted_coin wipe_each elK_at)

theorem onSource_eq {R : Type} [Zero R] {aes k} {l : List items.Source} {b s} (e : l[b]? = some s) (f : Streams → R) :
    onSource aes k l b f = f (ofBatch aes k (bytes s.rid.val)) := by rw [onSource, e]; rfl
theorem fit_shut {g j o} (h : FitList g j o) : FitList g j o.shut := by
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3, a4, a5⟩, a6, a7⟩, b1, b2, b3⟩, c, -, d, e, f⟩ := h
  have n (q : o.tale.steps ≠ []) : o.shut.tale.shown.length = 64 := by simp only [Opened.shut, if_neg q]; exact b3 q
  exact ⟨⟨⟨⟨⟨a1, a2⟩, a3, a4, a5⟩, fun q => n fun z => by have := (counts_nil z).2; exact absurd this (Nat.ne_of_gt q), a7⟩, b1, b2, n⟩, c,
    fun q => absurd rfl q, d, e, f⟩
theorem placed_of {k l} (h : Frazil.Proof.Lists.Wanted k l) : Placed l :=
  ⟨h.1.trans (by norm_num), fun w hw => (h.2 w hw).1.trans (by norm_num)⟩
theorem sent_kind {g j o} (h : FitList g j o) {k : ℕ} (hk : k < 5) :
    ∃ x, o.sent[k]? = some x ∧ (x.k.length, x.p.length) = ofKind (o.tale.sheaves g.profile 0) k := by
  have := congrArg (·[k]?) h.sent
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some] at this
  exact Option.map_eq_some_iff.1 this

variable [X : Ext]
theorem wipe_bytes {n : Usize} (a : Array U8 n) :
    ∃ b, Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a = ok b := by
  obtain ⟨m, e⟩ := wipe_each (zeroize.Zeroize.Blanket.zeroize U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a.val
  simp [Array.Insts.ZeroizeZeroize.zeroize, e]
theorem wipe_vec {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ a, ∃ b, i.zeroize a = ok b) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v = ok (.new Z) := by
  obtain ⟨m, e⟩ := wipe_each i.zeroize h v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]
theorem shut_spec {l o} (h : IsList l o) : list.List.shut l ⦃ l' => IsList l' o.shut ⦄ := by
  obtain ⟨b, e⟩ := wipe_bytes l.chain
  unfold list.List.shut
  rw [e, bind_tc_ok, wipe_vec _ fun _ => (spec_imp_exists SeedEngine.Proof.defaultK_spec).imp fun _ h => h.1, bind_tc_ok,
    wipe_vec _ fun _ => ⟨_, rfl⟩, bind_tc_ok, shut_eq h]
  exact (spec_ok _).2 ⟨rfl, h.2⟩
theorem bodies_eq {l o} (h : IsList l o) : o.bodies = l.bodies.val.map sealedOf := by rw [← h.1, opened_eq]; split <;> rfl
theorem accepts_spec {l o} (h : IsList l o) (i : Usize) (key : Slice U8) :
    list.List.accepts l i key ⦃ r => (r = true ↔ ∃ a ∈ o.bodies[i.val]?, a.accept = bytes key.val) ⦄ := by
  unfold list.List.accepts
  rw [bodies_eq h]
  dsimp only
  split <;> rename_i c
  · have c : i.val < l.bodies.val.length := by scalar_tac
    simp only [index_eq _ i c, bind_tc_ok, lift, ct.open]
    refine spec_bind (SeedEngine.Proof.same_spec _ _) fun b hb => (spec_ok _).2 ?_
    simp [hb, c, sealedOf]
  · have c : l.bodies.val.length ≤ i.val := by scalar_tac
    simp [c]

theorem start_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) (s : story.Story) (μ : Digest) (coin positions born) (out : alloc.vec.Vec U8)
    (hy : (tale s).Public h.share.group 0) (h0 : (tale s).steps = []) (hj : (tale s).signers.testBit h.keys.me.val) (hc : (tale s).coin.2 = coin.index.val)
    (hp : (tale s).seats.length = positions.val.length) (h16 : positions.val.length ≤ 16) (ho : out.val.length < 2 ^ 40) :
    list.List.start h (s, μ) (coin, positions, born) out ⦃ l r => ∃ x ∈ starts aes h (tale s) (bytes μ.val) (ident coin) (Desk.pairs positions.val) born.val,
      IsList l x.1 ∧ bytes r.val = bytes out.val ++ x.2 ∧ x.2.length = 64 ∧ FitList h.share.group h.keys.me.val x.1 ⦄ := by
  have W := hX.words
  have := umax W
  have z := hh.sizes
  have zt := z.t; have zf := z.f; have zs := z.slots
  have hS : Signing _ _ s.signers.val := signing_of hy.toSized hj
  obtain ⟨src, es, lc⟩ := hy.counts.2.2.2.2
  have lc : coin.index.val < 128 := by
    have := (hy.signers.2.2 src (List.mem_of_getElem? es)).1.body.1.2.2.1
    rw [hc] at lc; simp at lc; omega
  unfold list.List.start
  simp only [uncurry_apply_pair, me_eq, bind_tc_ok]
  refine spec_bind (Frazil.Proof.rising_spec _) fun all ha => ?_
  have small : ∀ x ∈ nats all.val, x < 32 := fun x hx => (mem_rising.1 (ha ▸ hx)).1
  have la : all.val.length = h.share.group.profile.t.val := by rw [← nats_length, ha, hS.1]
  have mem : h.keys.me ∈ all.val := by
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (show h.keys.me.val ∈ nats all.val from ha ▸ mem_rising.2 ⟨hh.terms.2.2.2.1, hj⟩)
    exact UScalar.eq_of_val_eq e ▸ hx
  refine spec_bind (Frazil.Proof.Lists.coin_wants_spec W all.deref h.keys.me coin.index lc
    (fun x hx => small _ (List.mem_map_of_mem (by simpa using hx))) (by simp; omega) (by simpa using mem)) fun ⟨wants, own⟩ ⟨e1, e2⟩ => ?_
  rw [deref_val] at e1
  obtain ⟨good, len⟩ := wanted_coin hh.seeded lc small (by simp; omega) e1
  obtain ⟨ci, cj, ec⟩ : ∃ a b, s.coin = (a, b) := ⟨_, _, rfl⟩
  have es' : s.sources.val[ci.val]? = some src := by simpa [tale, pairIn, ec] using es
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 es'
  simp only [uncurry_apply_pair, lift, bind_tc_ok, ec, index_eq _ ci li, ei]
  refine spec_bind (expand_spec hX hh src.rid wants.deref _ (by simpa using placed_of good) ⟨by simp, by simp [Std.Array.empty]⟩
    (by simpa [hh.terms.2.1] using fun w hw => (good.2 w hw).2)) fun drawn ⟨k1, k2, _, _⟩ => ?_
  rw [deref_val] at k1 k2
  set σ := ofBatch aes h.keys (bytes src.rid.val) with eσ
  have coinOf (b w) : (tale s).ofCoin aes h.keys b w = σ.pointK b 0 w := onSource_eq es (·.pointK b 0 w)
  have pts : elsK drawn.k.val = [(tale s).kappa aes h.keys 0, (tale s).kappa aes h.keys 1] ++ (rising s.signers.val).flatMap fun l =>
      (List.range 3).map fun n => (tale s).ofCoin aes h.keys (coinKeyAt (tale s).coin.2 l + 2 * n) (if n = 0 then 2 ^ l else 0) := by
    have := List.map_map (f := wanted) (g := fun z : ℕ × ℕ × ℕ => σ.pointK z.1 z.2.1 z.2.2) (l := wants.val)
    rw [k1, ← show _ = wants.val.map fun w => σ.pointK w.block.val w.slot.val w.owner.val from this, e1, ha]
    simp [gateOf, List.map_flatMap, Tale.kappa, coinOf, hc, List.range_succ]
  obtain ⟨lo, eo⟩ := List.getElem?_eq_some_iff.1 e2
  have lk : drawn.own_k.val.length = wants.val.length := by simpa [elsK] using congrArg List.length k2
  have lp : drawn.k.val.length = 2 + 3 * h.share.group.profile.t.val := by
    have := congrArg List.length k1; simp only [elsK, List.length_map] at this; simp at len; omega
  obtain ⟨ru, er⟩ := shift_ok 26#i32 (by simp)
  simp only [rule.COIN_KEY, er, holds_eq, zeroize.Zeroizing.new, bind_tc_ok, if_true, bind_assoc, index_eq drawn.own_k own (by simpa [lk] using lo),
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
  refine spec_bind (SeedEngine.Proof.encodeK_spec _ _ (by simp; omega)) fun key hk => ?_
  have own' : elK (drawn.own_k.val[own.val]'(by simpa [lk] using lo)) = σ.ownK (coinKeyAt coin.index.val h.keys.me.val) (2 ^ h.keys.me.val) := by
    have := List.getElem_of_eq k2 (i := own.val) (by simpa [elsK, lk] using lo)
    simp only [elsK, List.getElem_map, wanted, Prod.mk.injEq] at this eo
    rw [this, eo.1, eo.2.2]
  refine spec_bind (Frazil.Proof.chain_start_spec _ _ _) fun chain hch => ?_
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (opens_holds W).1 fun sent hs => ?_
  have five : sent.val.map both = .replicate 5 ⟨[], []⟩ := List.eq_replicate_iff.2 ⟨by simp, fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact (hs a ha).1⟩
  generalize hl : list.List.mk coin positions false born _ μ chain drawn.k _ _ _ sent none 0#u64 = l
  have ls : l.story = s := by rw [← hl]
  refine spec_bind (weight_spec h hh l 0#usize (ls ▸ hS.2.1) (by simp; omega)) fun w hw => ?_
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO 2#usize rfl as ⟨t0, et, lt⟩
  have lt : t0.val.length = 2 := lt
  simp only [index_eq' drawn.k 0#usize (by simp; omega), index_eq' drawn.k 1#usize (by simp; omega), bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.timesK_spec _ _) fun a ea => spec_bind (SeedEngine.Proof.timesK_spec _ _) fun b eb => ?_
  simp only [index_mut_eq' t0 0#usize (by simp; omega), index_mut_eq' (t0.set 0#usize a) 1#usize (by simp; omega), bind_tc_ok, uncurry_apply_pair,
    alloc.vec.Vec.deref_mut]
  refine spec_bind (pad_spec W hh l (ls ▸ hS) story.COIN 0#usize _ (by simp [story.COIN, OverP])) fun t ⟨l1, pad⟩ => ?_
  have two : elsK ((t0.set 0#usize a).set 1#usize b).val = [(tale s).kappa aes h.keys 0 * elK w, (tale s).kappa aes h.keys 1 * elK w] := by
    obtain ⟨x, y, e⟩ := List.length_eq_two.1 lt
    have p0 := elK_at pts (i := 0) (by omega) rfl
    have p1 := elK_at pts (i := 1) (by omega) rfl
    simp [e, elsK, ea, eb, p0, p1]
  have l2 : t.val.length = 2 := by rw [l1]; simpa using lt
  have el : raw l = ⟨ident coin, Desk.pairs positions.val, false, born.val, tale s, bytes μ.val, chainStart (tale s).first h.keys.me.val
      (kBytes (σ.ownK (coinKeyAt coin.index.val h.keys.me.val) (2 ^ h.keys.me.val))), elsK drawn.k.val, [], [], [], .replicate 5 ⟨[], []⟩, none, 0⟩ := by
    rw [raw, ls, ← hl]; simp only [five, hch, deref_val, hk, own']; simp [nats, tale]
  refine spec_mono (show_spec W l story.COIN ⟨t⟩ out (by simp [story.COIN]) (by simp [l2]) (by omega) (by simp [el, story.COIN])
    (by rw [← hl]; exact ⟨fun x hx => (hs x hx).2, nofun⟩)) fun ⟨l', r⟩ ⟨a1, a2, a3, a4⟩ => ?_
  simp only [story.COIN, UScalar.ofNatCore_val_eq] at pad a3
  erw [two, hw] at pad
  refine ⟨(raw l).show' 0 ⟨elsK t.val, []⟩, ?_, ?_, by simpa [Opened.show', Both.bytes] using a4, by simp [Opened.show', Both.bytes, flatK_length, elsK, l2, -List.length_flatMap], ?_⟩
  · rw [Option.mem_def, starts, onSource_eq es, hc, ← eσ, ← hc]
    rw [el, pts, ← hc] at pad ⊢
    exact congrArg _ pad
  · exact a3 ▸ isList_raw (by rw [a1, ← hl]) a2
  · obtain ⟨m0, r0⟩ := counts_nil h0
    rw [el]
    refine ⟨⟨hy, hj, hc, fun q => absurd h0 q⟩, by simpa [Opened.show', Desk.pairs] using ⟨hp, h16⟩, fun _ => ?_, by simp [Opened.show', r0], ?_, nofun⟩
    · simp [Opened.show', elsK, lp, Bounded, m0]
    · simp [Opened.show', sheaves_eq, h0, List.range_succ, countsOf, OverP, elsK, l2]

theorem keys_spec (W : Words64) {h : Holder} (hh : FitHolder h) (l : list.List) (out : alloc.vec.Vec U8)
    (hS : Signing h.share.group.profile h.keys.me.val l.story.signers.val) (hp : l.points.val.length = 2 + 3 * h.share.group.profile.t.val)
    (hc : l.story.shown.val.length = 64) (ho : out.val.length < 2 ^ 50) (he : ∀ x ∈ (raw l).sent[1]?, x.k = []) (hr : Reduced l) :
    list.List.keys l h out ⦃ l' r => ∃ v : List K, v.length = h.share.group.profile.t.val ∧ (raw l).coinKeys h = some (.ok ((raw l).show' 1 ⟨v, []⟩)) ∧
      l' = { l with sent := l'.sent } ∧ Reduced l' ∧ raw l' = ((raw l).show' 1 ⟨v, []⟩).1 ∧ bytes r.val = bytes out.val ++ v.flatMap kBytes ⦄ := by
  have := umax W
  have z := hh.sizes
  have zt := z.t; have zf := z.f; have zs := z.slots
  unfold list.List.keys
  refine spec_bind (weight_spec h hh l 0#usize hS.2.1 (by simp; omega)) fun w hw => ?_
  have get (i : ℕ) (h : i < l.points.val.length) : elK l.points.val[i] = (raw l).points.getD i 0 := by simp [raw, elsK, h]
  step as ⟨x0, e0⟩
  step as ⟨s0, f0, _⟩
  step with SeedEngine.Proof.decodeK_spec as ⟨y0, g0⟩
  step with SeedEngine.Proof.plusK_spec as ⟨z0, h0⟩
  step as ⟨x1, e1⟩
  step as ⟨s1, f1, _⟩
  step with SeedEngine.Proof.decodeK_spec as ⟨y1, g1⟩
  step with SeedEngine.Proof.plusK_spec as ⟨z1, h1⟩
  have gap0 : elK z0 = (raw l).points.getD 0 0 + kOf (((raw l).tale.shown.drop (32 * 0)).take 32) := by
    rw [h0, e0, get, g0, f0]; simp [raw, tale, List.slice, bytes_take, List.take_take]
  have gap1 : elK z1 = (raw l).points.getD 1 0 + kOf (((raw l).tale.shown.drop (32 * 1)).take 32) := by
    rw [h1, e1, get, g1, f1]; simp [raw, tale, bytes_drop]
  simp only [zeroize.Zeroizing.new, bind_tc_ok, group_eq]
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO h.share.group.profile.t rfl as ⟨t0, _, lt⟩
  have lt : t0.val.length = h.share.group.profile.t.val := lt
  refine spec_bind (Frazil.Proof.Lists.gates_spec W l.points w z0 z1 t0 (by omega) (by omega)) fun terms ⟨l1, ht⟩ => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (pad_spec W hh l hS story.KEYS 0#usize _ (by simp [story.KEYS, OverP])) fun t ⟨l2, pad⟩ => ?_
  have l3 : t.val.length = h.share.group.profile.t.val := l2.trans (l1.trans lt)
  refine spec_mono (show_spec W l story.KEYS ⟨t⟩ out (by simp [story.KEYS]) (by simp; omega) ho (by simpa [story.KEYS] using he) hr)
    fun ⟨l', r⟩ ⟨a1, a2, a3, a4⟩ => ⟨elsK t.val, by simpa [elsK] using l3, ?_, a1, a2, by simpa [story.KEYS] using a3, a4⟩
  simp only [story.KEYS, UScalar.ofNatCore_val_eq] at pad
  have : elsK terms.val = (List.range h.share.group.profile.t.val).map fun n => ((raw l).points.getD (2 + 3 * n) 0 +
      ((raw l).points.getD (3 + 3 * n) 0 * elK z0 + (raw l).points.getD (4 + 3 * n) 0 * elK z1)) * (raw l).weightK h 0 := by
    refine List.ext_getElem (by simp [elsK]; omega) fun n a _ => ?_
    have a : n < terms.val.length := by simpa [elsK] using a
    have := ht n (by omega)
    rw [getElem!_pos terms.val n a, getElem!_pos l.points.val _ (by omega), getElem!_pos l.points.val _ (by omega),
      getElem!_pos l.points.val _ (by omega), get, get, get, hw] at this
    simpa [elsK] using this
  erw [this, gap0, gap1] at pad
  unfold Opened.coinKeys
  dsimp only
  rw [pad]; rfl

end Refine.FrazilRobust.Proof.Lists
