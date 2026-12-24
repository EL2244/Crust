import Refine.MoulinBlock.Proof.Task
import Refine.MoulinBlock.Proof.Online
/-! # src/block.rs: the loading and the loaded key -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_mpc moulin_block Classical
open Refine.MoulinUnaided hiding check_eq lifting settingOf ParamsAre LoadedIs
open Refine.MoulinUnaided.Wire
open _root_.Block (Fetched BatchShare packed)
open MoulinTracked.Signer (Slot)
variable [X : moulin_unaided.Ext] [set : Grade] {E ε ω : Type} {J : engine.long.Serves E} {En : Engine ε ω} {σ : Seat} {t₀ : Tables}
  {B : Box J.EngineInst t₀.placement.layout En σ} {run : BlockRun ω} {s : block.Block E suite.Eighteen} {ch : Chan} {st : Blocking ε ω}
  {L : channel.Landed} {l : Landed} {fs : List Wire.Field} {r : crs.Crs}

/-- What holds in each phase. -/
structure At (σ : Seat) (t₀ : Tables) (s : block.Block E suite.Eighteen) (ch : Chan) (st : Blocking ε ω) : Prop where
  (seated : Seated ch σ) (alone : ¬ ch.parties.reshare) (layout : s.prep.layout = t₀.placement.layout)
  (params : ParamsAre s.params set.size) (key : KeyIs s.public.key st.pk)
  (file : FileIs s.key_file st.keyFile) (coins : CoinsIs s.coins st.coins) (chan : ChannelIs s.channel ch) (task : ch.task = none)
theorem At.len (a : At σ t₀ s ch st) : (alloc.vec.Vec.len s.channel.parties.signers).val = σ.signers.length ∧
    ch.parties.signers.length = (alloc.vec.Vec.len s.channel.parties.signers).val := by
  have := (PartiesAre.mk a.chan.parties a.chan.fine).signers
  rw [← a.seated.old.2.2.1]; simp [this]
abbrev Gone (B : Box J.EngineInst t₀.placement.layout En σ) (s : block.Block E suite.Eighteen) (ch : Chan) :=
  Went (·.channel) (BlockIs B) ch s.channel
omit set in
theorem dither_wide {c C} (h : CoinsIs c C) {d : U16} (hd : d.val < 512) (dg : Array U8 64#usize) : coins.Coins.impl.dither c d dg ⦃ r =>
    Ends (fun x k => x.val = (List.range 4).map fun j => moulin_core.hash.opened 136#usize
      (calls.prf k (purpose "draw") [ascii "dither", Wire.le 2 (4 * d.val + j), bytes dg.val])) r (due (C.key .dither)) ⦄ := by
  have one (i : U16) : coins.Coins.dither_stream c i dg = ok (moulin_core.hash.opened 136#usize
      (calls.prf (bytes c.dither.val) (purpose "draw") [ascii "dither", Wire.le 2 i.val, bytes dg.val])) := by
    simp only [coins.Coins.dither_stream, plumb, answers.prf_eq]
    simp only [Rust.parts, draw_label, u16_le, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil, vec_deref]
    rfl
  simp only [coins.Coins.impl.dither, one, plumb]
  rw [← bind_pure (due (C.key .dither))]
  refine h.guard h.2.2.1 (fun y e => ?_) (residual_err _)
  step*
  simp_all [Ends, List.range_succ, pure, Except.pure]
variable (w : Wide) (a : At σ t₀ s ch st)
  (early : ch.party → Below P s.mod_p.val (authValues st.sh) ∧ Below q s.mod_q.val st.sq) (none' : s.lifted.val = [])
include w a early none'
omit w a early none' X in
theorem rows_moved {me : Fetched} {p first pk d dw a x} (h : RowsAre (settingOf me p first pk d dw a) (me.pub a) x) (pads dithers)
    (p' pk' d' dw') : RowsAre (settingOf { me with pads := pads, dithers := dithers } p' first pk' d' dw' a) (me.pub a) x :=
  ⟨h.1, h.2, h.3, h.4, h.5⟩
omit w a early none' X in
theorem slot_lt (a : Slot) : a.val < 238 := a.isLt
omit w a early none' set in
theorem attempts_val : suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE.attempts.val = 238 := by
  unfold suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE moulin_lines.profile.D18; rfl
omit w a early none' set in
theorem nonce_val : moulin_core.dist.COORDINATES = 2816#usize := by unfold moulin_core.dist.COORDINATES; rfl
omit w early none' in
theorem lift_spec {me : Fetched} {first a' dk} {i : Usize} (hi : i.val = a'.val) {rows} {s' : block.Block E suite.Eighteen}
    (hs : s'.coins = s.coins ∧ s'.channel = s.channel ∧ s'.params = s.params ∧ s'.public = s.public) (hk : st.coins.key .dither = some dk)
    (hr : RowsAre (settingOf me true first st.pk 0 0 a') (me.pub a') rows) {z : Slice U64}
    (hz : Below P z.val (Fin.append (me.pads.1 a').1 (me.pads.1 a').2))
    (hd : me.dithers a' = (fun i : Fin _ => wideDraw set.size.row.d₁ (fun j => calls.prf dk (purpose "draw")
      [ascii "dither", Wire.le 2 (4 * (2 * a'.val) + j), ch.dg]) i, fun i : Fin _ => wideDraw set.size.row.d₂ (fun j => calls.prf dk (purpose "draw")
      [ascii "dither", Wire.le 2 (4 * (2 * a'.val + 1) + j), ch.dg]) i)) {v : alloc.vec.Vec U64} (hv : v.val.length ≤ 2 ^ 20)
    (hl : s'.lifted.val.length ≤ 238) : block.Block.lift_attempt J eighteen s' i rows z v ⦃ x => x.1 = .Ok () ∧ ∃ y u : alloc.vec.Vec _,
      x.2.1 = { s' with lifted := u } ∧ u.val = s'.lifted.val ++ [y] ∧ Below q y.val (me.lifted first a').1 ∧ ∃ t : List U64,
        x.2.2.val = v.val ++ t ∧ Below P t (packed st.pk.A (me.lifted first a') - (me.batch.2.2 a').2.2) ⦄ := by
  have := slot_lt a'; have := usize_big
  unfold block.Block.lift_attempt
  simp only [Std.lift, bind_tc_ok, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, len_1280, len_1536]
  refine spec_bind (U16.mul_spec (by scalar_tac)) fun m hm => ?_
  have hm : m.val = 2 * a'.val := by scalar_tac
  refine spec_bind (dither_wide a.coins (by omega) _) fun x hx => ?_
  rw [hk] at hx
  rcases x with x | x <;> simp only [Ends, due] at hx
  obtain ⟨⟨g, e, h1⟩, -⟩ := dither_sample a.params hx
  simp only [asks, bind_tc_ok, e]
  refine spec_bind h1 fun d₁ k1 => spec_bind (U16.add_spec (by scalar_tac)) fun m' hm' => ?_
  have hm' : m'.val = 2 * a'.val + 1 := by scalar_tac
  refine spec_bind (dither_wide a.coins (by omega) _) fun x' hx' => ?_
  rw [hk] at hx'
  rcases x' with x' | x' <;> simp only [Ends, due] at hx'
  obtain ⟨-, g', e', h2⟩ := dither_sample a.params hx'
  simp only [asks, bind_tc_ok, e']
  refine spec_bind h2 fun d₂ k2 => ?_
  simp only [hm, hm', a.chan.dg] at k1 k2
  simp only [moulin_core.fips.PublicKey.impl.matrix, secret_deref, bind_tc_ok]
  refine spec_bind ((lifting me true first st.pk 0 0 a' _ a.params).1 _ rows z _ _ a.key.1 hr hz (by rw [hd]; simpa using k1.1)
    (by rw [hd]; simpa using k2.1) (by rw [hd]; exact k1.2) (by rw [hd]; exact k2.2)) fun ⟨y, t⟩ ⟨k3, k4⟩ => ?_
  have := k4.length
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  exact spec_bind (extend_spec' _ (fun _ => rfl) v _ (by simp at this ⊢; omega)) fun v' k5 =>
    spec_bind (alloc.vec.Vec.push_spec _ y (by omega)) fun u k6 => (spec_ok _).2 ⟨rfl, y, u, rfl, k6, k3, _, by simpa using k5, k4⟩
omit w a early none' in
theorem slice_turn {z : alloc.vec.Vec U64} {v : alloc.vec.Vec (Usize × moulin_unaided.online.AttemptRows)} {i : Usize} (hi : i.val < v.val.length)
    (few : v.val.length ≤ 238) (hz : z.val.length = 2816 * v.val.length) {β} {f : Slice U64 → Usize → moulin_unaided.online.AttemptRows → Result β} {Q}
    (h : ∀ y : Slice U64, y.val = z.val.slice (2816 * i.val) (2816 * i.val + 2816) → f y v.val[i.val].1 v.val[i.val].2 ⦃ Q ⦄) :
    (do let a ← 2816#usize * i; let b ← i + 1#usize; let c ← 2816#usize * b
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) z ⟨a, c⟩
        let (j, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × moulin_unaided.online.AttemptRows)) v i
        let (_, r) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × moulin_unaided.online.AttemptRows)) v i
        f y j r) ⦃ Q ⦄ := by
  have := usize_big
  simp only [alloc.vec.Vec.index_slice_index]
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨y, hy⟩
  refine spec_bind (alloc.vec.Vec.index_usize_spec v i hi) fun ⟨j, _⟩ e => spec_bind (alloc.vec.Vec.index_usize_spec v i hi) fun ⟨_, r⟩ e' => ?_
  have := h y (by rw [hy, ha, hc, hb]; rfl)
  rwa [show v.val[i.val].1 = j by rw [← e], show v.val[i.val].2 = r by rw [← e']] at this
omit w early none' in
theorem loop_gone (hk : st.coins.key .dither = none) {v : alloc.vec.Vec (Usize × moulin_unaided.online.AttemptRows)} (few : v.val.length ≤ 238)
    (pos : 0 < v.val.length) (small : ∀ x ∈ v.val, x.1.val < 238) {z : alloc.vec.Vec U64} (hz : z.val.length = 2816 * v.val.length)
    {s' : block.Block E suite.Eighteen} (hs : s'.coins = s.coins) (u) : block.Block.loading_loop J eighteen ⟨0#usize, alloc.vec.Vec.len v⟩ s' v u z true ⦃ t =>
      t.1.coins = s.coins ∧ t.2.2 = false ⦄ := by
  unfold block.Block.loading_loop
  refine index_loop _ (fun i (t : block.Block E suite.Eighteen × alloc.vec.Vec U64 × Bool) => t.1.coins = s.coins ∧ t.2.2 = decide (i = 0))
    _ _ _ _ (by simp) ⟨hs, rfl⟩ ?_ ?_
  · rintro i it it' ⟨s', v', d⟩ hi e ⟨h1, -⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [block.Block.loading_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, nonce_val,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine slice_turn hi few hz fun zz _ => ?_
    have := small _ (List.getElem_mem hi)
    unfold block.Block.lift_attempt
    simp only [Std.lift, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (U16.mul_spec (by scalar_tac)) fun m hm => spec_bind (dither_wide (h1 ▸ a.coins) (by scalar_tac) _) fun o ho => ?_
    rw [hk] at ho
    rcases o with o | o <;> simp only [Ends, due] at ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.is_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by simp⟩
  · rintro it it' ⟨s', v', d⟩ e ⟨h1, h2⟩
    simp only [block.Block.loading_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans (decide_eq_false (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega))⟩
/-- The masked commitment of an attempt. -/
def ahead (me : Fetched) (first : Bool) (A : Mat) (a : Slot) : List Fp :=
  List.ofFn (packed A (me.lifted first a) - (me.batch.2.2 a).2.2)
omit w early none' in
theorem loop_live {me : Fetched} {first dk} {live : List Slot} (hk : live ≠ [] → st.coins.key .dither = some dk)
    {v : alloc.vec.Vec (Usize × moulin_unaided.online.AttemptRows)} (few : live.length ≤ 238) (hv : List.Forall₂ (fun z a => z.1.val = a.val ∧
      RowsAre (settingOf me true first st.pk 0 0 a) (me.pub a) z.2) v.val live) {z : alloc.vec.Vec U64} {zs}
    (hz : Holding z.val zs) (lz : zs.length = 2816 * live.length)
    (pads : ∀ i (h : i < live.length), Fin.append (me.pads.1 live[i]).1 (me.pads.1 live[i]).2 = chunk 2816 zs i)
    (hd : ∀ a', me.dithers a' = (fun i : Fin _ => wideDraw set.size.row.d₁ (fun j => calls.prf dk (purpose "draw")
      [ascii "dither", Wire.le 2 (4 * (2 * a'.val) + j), ch.dg]) i, fun i : Fin _ => wideDraw set.size.row.d₂ (fun j => calls.prf dk (purpose "draw")
      [ascii "dither", Wire.le 2 (4 * (2 * a'.val + 1) + j), ch.dg]) i)) {s' : block.Block E suite.Eighteen}
    (hs : s'.coins = s.coins ∧ s'.channel = s.channel ∧ s'.params = s.params ∧ s'.public = s.public) (new : s'.lifted.val = [])
    {u : alloc.vec.Vec U64} {x} (hu : Holding u.val x) (lx : x.length ≤ 5895) :
    block.Block.loading_loop J eighteen ⟨0#usize, alloc.vec.Vec.len v⟩ s' v u z true ⦃ t => t.2.2 = true ∧
      Holding t.2.1.val (x ++ live.flatMap (ahead me first st.pk.A)) ∧ ∃ u, t.1 = { s' with lifted := u } ∧
        List.Forall₂ (fun (y : alloc.vec.Vec U32) a => Below q y.val (me.lifted first a).1) u.val live ⦄ := by
  have len := hv.length_eq; have lz' := hz.length
  unfold block.Block.loading_loop
  refine index_loop _ (fun i (t : block.Block E suite.Eighteen × alloc.vec.Vec U64 × Bool) => t.2.2 = true ∧
      Holding t.2.1.val (x ++ (live.take i).flatMap (ahead me first st.pk.A)) ∧ ∃ u, t.1 = { s' with lifted := u } ∧
        List.Forall₂ (fun (y : alloc.vec.Vec U32) a => Below q y.val (me.lifted first a).1) u.val (live.take i))
      _ _ _ _ (by simp) ⟨rfl, by simpa using hu, s'.lifted, rfl, new ▸ .nil⟩ ?_ ?_
  · rintro i it it' ⟨s'', v', d⟩ hi e ⟨h1, h2, u, h3, h4⟩
    have hi : i.val < v.val.length := by simpa using hi
    have hi' : i.val < live.length := by omega
    dsimp only at h1 h2 h3; subst h1 h3
    simp only [block.Block.loading_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, nonce_val,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine slice_turn hi (by omega) (by omega) fun zz hzz => ?_
    have at' := hv.get hi hi'
    simp only [List.get_eq_getElem] at at'
    have lv := h2.length; have lu := h4.length_eq
    have := length_flatMap_le (l := live.take i) (g := ahead me first st.pk.A) (c := 768) fun _ _ => List.length_ofFn.le
    rw [List.length_append] at lv; rw [List.length_take] at this lu
    refine spec_bind (lift_spec a (s' := { s' with lifted := u }) at'.1 hs (hk (List.ne_nil_of_length_pos (by omega))) at'.2
      (by rw [pads _ hi', hzz]; exact hz.chunk (by omega)) (hd _) (by omega) (by dsimp only; omega))
      fun ⟨o, s'', v''⟩ ⟨m1, yy, u', m2, m3, m4, t, m5, m6⟩ => ?_
    obtain rfl : o = _ := m1
    simp only [Std.uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, u', m2, ?_⟩ <;> rw [List.take_succ_eq_append_getElem hi']
    · rw [List.flatMap_append, ← List.append_assoc, show v''.val = _ from m5]
      exact h2.append (by rw [List.flatMap_singleton]; exact Holding.of m6)
    · rw [m3]; exact List.rel_append h4 (.cons m4 .nil)
  · rintro it it' ⟨s'', v', d⟩ e h
    simp only [block.Block.loading_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [len])] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit w a early none' in
theorem BlockKeeps.few {r y x} (h : BlockKeeps r y x) : x.2.Nodup ∧ x.2.length ≤ 238 ∧ y.attempts.val.length = x.2.length :=
  have nd : x.2.Nodup := (List.isChain_iff_pairwise.1 h.2.1).imp ne_of_lt
  ⟨nd, nd.length_le_card.trans_eq (Fintype.card_fin 238), (h.2.2 ⟨0, 0, 0⟩).length_eq⟩
theorem loading_spec (p : ch.party) {y x} (hy : BlockKeeps (roleOf ch) y x) : block.Block.loading J eighteen s y ⦃ r =>
    Ends (fun v me => ∃ c a b u, r.2 = { s with coins := c, mod_p := a, mod_q := b, lifted := u } ∧ CoinsIs c (st.coins.erase .dither) ∧
      Below q b.val (ch.parties.weight Fq ch.place • st.sq + me.pads.2) ∧
      List.Forall₂ (fun (y : alloc.vec.Vec U32) a => Below q y.val (me.lifted (roleOf ch).2 a).1) u.val x.2 ∧
      (∃ pads dithers, me = { x.1 with pads := pads, dithers := dithers }) ∧
      bytes v.val = packMod (ch.pad calls "load" [ch.dg, ch.parties.lw calls] (List.ofFn (authValues
        (ch.parties.weight Fp ch.place • st.sh - me.batch.1)) ++ x.2.flatMap (ahead me (roleOf ch).2 st.pk.A)))) r.1
      (st.loadedShares calls ch x) ⦄ := by
  have big := usize_big; have old := a.seated.old
  obtain ⟨nd, cnt, len⟩ := hy.few
  obtain ⟨k1, k2, k4⟩ := hy
  replace k4 := k4 st.pk
  have hj : s.channel.place.val < ch.parties.signers.length := a.chan.place ▸ old.2.1
  unfold block.Block.loading
  simp only [packed_val, with_macs, secret_new, secret_deref, bind_tc_ok, nonce_val]
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i1 e1 => spec_bind (Usize.add_spec (by scalar_tac)) fun _ _ => ?_
  refine spec_bind (lagrange_p w a.chan old.2.2.2 hj) fun f hf => ?_
  refine spec_bind (loads.1 _ _ _ _ _ _ _ _ hf (by simpa using (early p).1) k1) fun v hv => ?_
  refine spec_bind (secret_extend _ fclone _ _ (by simp)) fun v1 hv1 => ?_
  refine spec_bind (lagrange_q w a.chan old.2.2.2 hj) fun g hg => spec_bind (loads.2.1 _ _ _ _ hg (by simpa using (early p).2)) fun ks hks => ?_
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
    Std.uncurry_apply_pair]
  refine spec_bind (pad_key_share_spec w a.chan old.2.2.2 (Holding.of hks) (List.length_ofFn.le.trans (by norm_num))) fun ks' hks' => ?_
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i5 e5 => ?_
  have e5 : i5.val = 2816 * x.2.length := by scalar_tac
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_
  have hz0 : Holding z.val (List.ofFn (0 : Fin (2816 * x.2.length) → Fp)) := by
    simp [Holding, nats, hz.1, e5, moulin_core.field.Fp.ZERO, Pi.zero_def]
  refine spec_bind (pad_nonces_spec w a.chan hz0 (List.length_ofFn.le.trans (by omega)) old.2.2.2) fun z' hz' => ?_
  rw [pad_ofFn, a.chan.place] at hks'; rw [pad_ofFn, zero_add] at hz'; rw [a.chan.place] at hv
  have lz : z'.val.length = 2816 * x.2.length := hz'.length.trans List.length_ofFn
  unfold Blocking.loadedShares
  by_cases gone : x.2 ≠ [] ∧ st.coins.key .dither = none
  · refine spec_bind (loop_gone a gone.2 (by omega) (len ▸ List.length_pos_iff.2 gone.1) (fun t ht => ?_) (len ▸ lz) (by rfl) _)
      fun ⟨s', v', d⟩ ⟨h1, h2⟩ => ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact (k4.get hi (by omega)).1.trans_lt (slot_lt _)
    dsimp only at h1 h2; subst h2
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (erase_spec (h1 ▸ a.coins) _) fun c _ => ?_
    simp only [check_eq, asks, bind_tc_ok, if_false, if_neg gone.1, gone.2]
    exact (spec_ok _).2 rfl
  obtain ⟨dk, hdk, hk⟩ : ∃ dk, (if x.2 = [] then pure [] else due (st.coins.key .dither) : Except Abort Bytes) = .ok dk ∧
      (x.2 ≠ [] → st.coins.key .dither = some dk) := by
    by_cases e : x.2 = []
    · exact ⟨[], if_pos e, fun h => absurd e h⟩
    · obtain ⟨dk, h⟩ := Option.ne_none_iff_exists'.1 fun h => gone ⟨e, h⟩
      exact ⟨dk, by rw [if_neg e, h]; rfl, fun _ => h⟩
  simp only [hdk, ok_bind]
  generalize hme : ({ x.1 with pads := _, dithers := _ } : Fetched) = me
  have h1 : Holding v1.val (List.ofFn (authValues (ch.parties.weight Fp ch.place • st.sh - me.batch.1))) := by
    rw [hv1, ← hme, with_capacity_val, List.nil_append, show (alloc.vec.Vec.deref v).val = v.val by simp]; exact Holding.of hv
  refine spec_bind (loop_live a (me := me) (first := (roleOf ch).2) hk cnt (k4.imp fun _ _ h => ⟨h.1, hme ▸ rows_moved h.2 _ _ _ _ _ _⟩) hz'
    List.length_ofFn (fun i h => by rw [← hme, chunk_split]; simp only [nd.idxOf_getElem]) (fun _ => by rw [← hme]; rfl)
    (s' := { s with mod_p := alloc.vec.Vec.new _, mod_q := ⟨ks'⟩ }) ⟨rfl, rfl, rfl, rfl⟩ none' h1 List.length_ofFn.le)
    fun ⟨s', v', d⟩ ⟨h1, h2, u, h3, h4⟩ => ?_
  dsimp only at h1 h2 h3; subst h1 h3
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (erase_spec a.coins _) fun c hc => ?_
  simp only [check_eq, asks, bind_tc_ok, if_true]
  have := length_flatMap_le (l := x.2) (g := ahead me (roleOf ch).2 st.pk.A) (c := 768) fun _ _ => List.length_ofFn.le
  refine spec_bind (pad_loading_spec w a.chan h2 (by rw [List.length_append, List.length_ofFn]; omega) old.2.2.2) fun v3 h3 => ?_
  unfold Wide at w
  refine spec_bind (write_values_p (by rw [show (alloc.vec.Vec.deref ⟨v3⟩).val = v3.val by simp]; exact h3) (by rw [Chan.pad, List.length_ofFn, List.length_append, List.length_ofFn]; omega))
    fun v4 h5 => (spec_ok _).2 ⟨c, _, _, u, rfl, hc, ?_, h4, ⟨_, _, hme.symm⟩, h5⟩
  rw [← hme]; exact below_of hks'
omit w a early none' X in
theorem first_load (x : BatchShare) (h v) : x.first h v .load = h - x.1 := by simp [BatchShare.first, Block.Field.of]
omit w a early none' X in
theorem first_dw (x : BatchShare) (h v a) : x.first h v .dw a = v a - (x.2.2 a).2.2 := by simp [BatchShare.first, Block.Field.of]
theorem load_went {x} (hy : ∃ y ∈ s.kept, BlockKeeps (roleOf ch) y x) :
    block.Block.load J eighteen s ⦃ r => Gone B s ch r (st.load calls ch x) ⦄ := by
  obtain ⟨y, e, hy⟩ := hy
  obtain ⟨-, cnt, len⟩ := hy.few
  have big := usize_big
  have field {β} {f : wire.Field → Result β} {Q} (h : ∀ g, FieldsAre [g] ch.parties [.values (5895 + 768 * x.2.length)] → f g ⦃ Q ⦄) :
      (do let a ← 768#usize * alloc.vec.Vec.len y.attempts; let b ← 5895#usize + a; let g ← wire.Field.values b; f g) ⦃ Q ⦄ :=
    spec_bind (Usize.mul_spec (by simp; omega)) fun a ha => spec_bind (Usize.add_spec (by scalar_tac)) fun b hb =>
      spec_bind (values_spec b) fun g hg => h g (one_field (by rwa [show b.val = 5895 + 768 * x.2.length by scalar_tac] at hg) (by omega))
  unfold block.Block.load Blocking.load
  simp only [show s.kept = some y from e, asks, bind_tc_ok, Std.uncurry_apply_pair, a.chan.party, packed_val, with_macs, Std.lift]
  split
  · rename_i p
    refine spec_bind (loading_spec w (s := { s with kept := none }) { a with } early none' p hy) fun ⟨o, s'⟩ ho => ?_
    rcases o with v | v <;> rcases e' : st.loadedShares calls ch x with z | me <;> simp only [e', Ends] at ho <;>
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    swap
    · exact (spec_ok _).2 ho
    obtain ⟨c, m1, m2, u, rfl, h1, h2, h3, ⟨pads, ds, rfl⟩, h4⟩ := ho
    have ef : (roleOf ch).2 = decide (ch.place = 0) := by simp [roleOf, p]
    refine spec_bind (alloc.vec.Vec.push_spec _ v (by simp; omega)) fun d hd => field fun g hg => ?_
    refine spec_bind (first_round w (x := [bytes v.val]) (by simpa [alloc.slice.Slice.into_vec] using hg) (by simp [hd, owned]) (by simp)
      fun _ => sized_of a.seated.old.1 ?_ (by simp [Field.values])) fun R hR => (spec_ok _).2 ⟨?_, ⟨a.seated, a.alone, a.layout, a.params, a.key, a.file, h1, a.task, rfl, ⟨y, rfl, hy.1, hy.2.1, fun pk =>
          (hy.2.2 pk).imp fun _ _ h => ⟨h.1, rows_moved h.2 _ _ _ _ _ _⟩⟩, rfl, by rw [if_pos p]; exact ⟨h2, h3⟩⟩, rfl⟩
    · have : ∀ l : List Slot, (l.flatMap (ahead { x.1 with pads := pads, dithers := ds } (roleOf ch).2 st.pk.A)).length = 768 * l.length :=
        fun l => by induction l with
          | nil => rfl
          | cons b l ih => rw [List.flatMap_cons, List.length_append, ih, ahead, List.length_ofFn, List.length_cons]; ring
      simp only [Lengths, List.map_cons, List.map_nil, h4, packMod_length, Chan.pad, List.length_ofFn, List.length_append, this, Field.values]
    · rw [h4, ef] at hR
      simp only [first_load, first_dw]
      exact hR
  · rename_i p
    refine field fun g hg => spec_bind (first_round w (x := []) (by simpa [alloc.slice.Slice.into_vec] using hg) rfl (by simp)
      fun h => absurd h p) fun R hR => (spec_ok _).2 ⟨hR, ⟨a.seated, a.alone, a.layout, a.params,
        a.key, a.file, a.coins, a.task, rfl, ⟨y, rfl, hy⟩, rfl, by rw [if_neg p]; exact none'⟩, rfl⟩
omit early none'
/-- The attempt with the returned sums at its place among those that are not void. -/
def itemOf (me : Fetched) (first : Bool) (A : Mat) (v : List Fp) (live : List Slot) (a : Slot) : Item :=
  ⟨chunk 768 (v.drop 5895) (live.idxOf a), liftVec set.size.lift₁ (me.pub a).1 0, me.attempt first A a⟩
omit w in
theorem attempts_spec {y x} (hy : BlockKeeps (roleOf ch) y x) {u : Slice U64} {v} (hu : Holding u.val v)
    (hv : v.length = 5895 + 768 * x.2.length) (lifted : if ch.party then List.Forall₂ (fun (y : alloc.vec.Vec U32) a =>
      Below q y.val (x.1.lifted (roleOf ch).2 a).1) s.lifted.val x.2 else s.lifted.val = []) (d ks) :
    block.Block.attempts J eighteen s y.attempts u ⦃ r => (∃ z, r.2 = { s with lifted := z }) ∧ List.Forall₂ (Option.Rel fun b t =>
      AttemptIs (Fixed.setting ⟨ch.party, (roleOf ch).2, set.size, st.pk, d, ks⟩ t) b) r.1.val
      ((List.range 238).map fun i => (x.2.find? (·.val = i)).map (itemOf x.1 (roleOf ch).2 st.pk.A v x.2)) ⦄ := by
  obtain ⟨nd, cnt, len⟩ := hy.few
  obtain ⟨-, k2, k4⟩ := hy
  replace k4 := k4 st.pk
  have big := usize_big; have lu := hu.length
  let R (b : moulin_unaided.online.Attempt) (t : Item) := AttemptIs (Fixed.setting ⟨ch.party, (roleOf ch).2, set.size, st.pk, d, ks⟩ t) b
  let g (j i : ℕ) := ((x.2.drop j).find? (·.val = i)).map (itemOf x.1 (roleOf ch).2 st.pk.A v x.2)
  unfold block.Block.attempts block.Block.attempts_loop0 block.Block.attempts_loop1
  simp only [eighteen, suite.Eighteen.Insts.Moulin_blockSuiteSuite, bind_tc_ok]
  generalize hm : suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE.attempts = m
  replace hm : m.val = 238 := hm ▸ attempts_val
  refine spec_bind (index_loop _ (fun i (t : alloc.vec.Vec (Option moulin_unaided.online.Attempt)) => t.val = List.replicate i none)
    (fun t => t.val = List.replicate 238 none) _ _ _ (by simp) rfl (fun i it it' t hi e h => ?_) fun it it' t e h => ?_) fun t ht => ?_
  · simp only [block.Block.attempts_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (alloc.vec.Vec.push_spec t none (by simp [h]; omega)) fun t' h' =>
      (spec_ok _).2 ⟨_, rfl, by rw [h', h, List.replicate_succ']⟩
  · simp only [block.Block.attempts_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, hm ▸ h⟩
  refine loop.spec_decr_nat (fun z : alloc.vec.Vec _ × block.Block E suite.Eighteen × alloc.vec.Vec _ => z.1.val.length)
    (fun z => ∃ j ≤ x.2.length, z.1.val = y.attempts.val.take j ∧ (∃ u, z.2.1 = { s with lifted := u } ∧
      u.val = s.lifted.val.take j) ∧ List.Forall₂ (Option.Rel R) z.2.2.val ((List.range 238).map (g j)))
    _ _ _ ?_ ⟨_, le_rfl, by simp [len], ⟨s.lifted, rfl, ?_⟩, ?_⟩
  · rintro ⟨rows, _, t⟩ ⟨j, hj, h1, ⟨z, rfl, h2⟩, h3⟩
    dsimp only at h1 h2 h3
    simp only [block.Block.attempts_loop1.body, packed_val, with_macs, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.pop_spec Global rows) fun ⟨o, rows'⟩ ⟨e1, e2⟩ => ?_
    dsimp only at e1 e2
    rcases j with _ | j
    · rw [h1] at e1; subst e1; exact (spec_ok _).2 ⟨⟨z, rfl⟩, h3⟩
    have hj' : j < y.attempts.val.length := by omega
    rw [h1, List.take_succ_eq_append_getElem hj'] at e1 e2
    rw [List.getLast?_concat] at e1; rw [List.dropLast_concat] at e2; subst e1
    have at' := k4.get hj' hj
    simp only [List.get_eq_getElem] at at'
    rcases ey : y.attempts.val[j] with ⟨number, own⟩
    rw [ey] at at'
    have lr : rows'.val.length = j := by rw [e2, List.length_take]; omega
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun i2 c2 => spec_bind (Usize.add_spec (by scalar_tac)) fun i3 c3 => ?_
    have c3 : i3.val = 5895 + 768 * j := by scalar_tac
    refine spec_bind (alloc.vec.Vec.pop_spec Global z) fun ⟨o', z'⟩ ⟨e3, e4⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun yy : alloc.vec.Vec U32 => ch.party → Below q yy.val (x.1.lifted (roleOf ch).2 x.2[j]).1) ?_ fun yy hyy => ?_
    · dsimp only at e3
      split_ifs at lifted with p
      · have l := lifted.length_eq
        rw [h2, List.take_succ_eq_append_getElem (by omega), List.getLast?_concat] at e3; subst e3
        exact (spec_ok _).2 fun _ => lifted.get (by omega) hj
      · cases o' <;> exact (spec_ok _).2 fun h => absurd h p
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun i5 c5 => ?_
    have c5 : i5.val = 5895 + 768 * j + 768 := by scalar_tac
    clear k2 k4
    have lt := slot_lt x.2[j]
    step as ⟨sl, hsl⟩
    have hsl : Below P sl.val (chunk 768 (v.drop 5895) j) := by
      have : Holding (u.val.drop 5895) (v.drop 5895) := by simpa [Holding, nats, List.map_drop] using congrArg (List.drop 5895) hu
      have := this.chunk (n := 768) (k := j) (by simp; omega)
      rwa [hsl, c3, c5, List.slice, show 5895 + 768 * j + 768 - (5895 + 768 * j) = 768 * j + 768 - 768 * j by omega, ← List.drop_drop]
    refine spec_bind ((lifting x.1 ch.party (roleOf ch).2 st.pk d _ x.2[j] _ a.params).2.1 own yy sl
      ⟨at'.2.1, at'.2.2, at'.2.3, at'.2.4, at'.2.5⟩ hyy hsl) fun b hb => ?_
    have lt' : number.val < t.val.length := by have := at'.1; rw [h3.length_eq]; simp at this ⊢; omega
    step as ⟨_, back, _, hback⟩
    refine ⟨⟨j, by omega, e2, ⟨z', rfl, ?_⟩, ?_⟩, by rw [lr, h1, List.length_take]; omega⟩
    · rw [show z'.val = _ from e4, h2]
      rcases lt_or_ge j s.lifted.val.length with c | c
      · rw [List.take_succ_eq_append_getElem c, List.dropLast_concat]
      · split_ifs at lifted
        · have := lifted.length_eq; omega
        · simp [lifted]
    · rw [hback]
      refine List.forall₂_of_length_eq_of_get (by simpa using h3.length_eq) fun i c1 c2 => ?_
      have c3 : i < 238 := by simpa using c2
      have old := h3.get (i := i) (by simpa using c1) (by simpa using c3)
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, g, alloc.vec.Vec.set_val_eq, List.getElem_set] at old ⊢
      rw [List.drop_eq_getElem_cons hj, List.find?_cons]
      by_cases c : number.val = i
      · simp only [c, if_true, ← at'.1, decide_true, Option.map_some]
        exact .some (by simp only [R, itemOf, nd.idxOf_getElem]; exact hb)
      · simpa only [c, if_false, ← at'.1, decide_false] using old
  · split_ifs at lifted
    · exact (List.take_of_length_le lifted.length_eq.le).symm
    · simp [lifted]
  · rw [ht]; exact List.forall₂_of_length_eq_of_get (by rw [List.length_replicate, List.length_map, List.length_range]) fun i _ _ => by
      simp only [g, List.get_eq_getElem, List.getElem_replicate, List.getElem_map, List.drop_length, List.find?_nil, Option.map_none]
      exact .none
theorem check_went {x} (hy : ∃ y ∈ s.kept, BlockKeeps (roleOf ch) y x)
    (hl : Heard ch [.values (5895 + 768 * x.2.length)] L l) (own : if ch.party then
      Below q s.mod_q.val (ch.parties.weight Fq ch.place • st.sq + x.1.pads.2) ∧ List.Forall₂
        (fun (y : alloc.vec.Vec U32) a => Below q y.val (x.1.lifted (roleOf ch).2 a).1) s.lifted.val x.2 else s.lifted.val = []) :
    block.Block.check_key J eighteen s L ⦃ r => Gone B s ch r (st.checkKey calls ch l x) ⦄ := by
  obtain ⟨y, e, hy⟩ := hy
  obtain ⟨-, cnt, -⟩ := hy.few
  unfold block.Block.check_key Blocking.checkKey
  refine spec_bind (values_of w hl (i := 0#usize) rfl (fun _ => .inl a.seated.old.1) (by omega)) fun u ⟨hu, hv⟩ => ?_
  rw [show (0#usize).val = 0 from rfl] at hu hv
  have lu := hu.length
  have hu' : Holding (alloc.vec.Vec.deref u).val (l.values P 0) := by simpa using hu
  simp only [show s.kept = some y from e, asks, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine spec_bind (loads.2.2 _ _ _ _ _ (authOf (l.values P 0)) hy.1 (auth_of _ ▸ first_of hu' (by simp; omega))) fun o ho => ?_
  refine spec_bind (attempts_spec (s := { s with kept := none }) { a with } hy hu' hv (by split_ifs at own ⊢; exacts [own.2, own])
    (authOf (l.values P 0)).1 (ch.parties.weight Fq ch.place • st.sq + x.1.pads.2)) fun ⟨t, s'⟩ ⟨⟨z, e'⟩, ht⟩ => ?_
  obtain rfl : s' = _ := e'
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (check_commit w (a := "load-commit") (b := "load-open") (x := .LoadCommit) (y := .LoadOpen) (by rfl) rfl rfl (fun _ => ⟨nofun, nofun⟩) a.chan a.coins
    (first := (roleOf ch).2) (δ := [x.1.batch.check (authOf (l.values P 0))]) fun _ => ?_) fun r hr => ?_
  · simpa [alloc.slice.Slice.into_vec, BatchShare.check, Block.checks, MoulinUnaided.checks] using
      (shown _ _ _ o _ _ _ _ _ ho (by have := usize_big; omega)).2.2
  simp only [List.sum_singleton] at hr
  rcases r with ⟨m, R⟩ | r <;> rcases e' : Checking.start calls ch "load-commit" "load-open" (if ch.party then
    some (st.coins, x.1.batch.check (authOf (l.values P 0))) else none) with b | ⟨c, R'⟩ <;> simp only [e', Ends] at hr <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  swap
  · exact (spec_ok _).2 hr
  refine spec_bind (erase_spec a.coins _) fun c' hc => spec_bind ((lifting x.1 ch.party (roleOf ch).2 st.pk (authOf (l.values P 0)).1 0 ⟨0, (by decide : 0 < 238)⟩
    _ a.params).2.2 _ _ a.key ?_) fun ld hld => ?_
  · have := first_of hu' (n := 2944) (by simp; omega)
    convert this using 1
    funext i
    have h := congrFun (auth_of (l.values P 0)) ⟨i, by omega⟩
    rw [authValues, append_low _ _ (by omega), append_low _ _ (by omega)] at h
    exact h
  simp only [secret_deref, secret_new, bind_tc_ok, moulin_unaided.sign.Prepared.from_parts]
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun ks hks => spec_bind (kept_spec a.chan) fun c'' hc'' =>
    spec_bind (to_vec_spec _) fun kf hkf => (spec_ok _).2 ⟨hr.2.1, ⟨a.seated, a.alone, a.layout, a.params, a.key, a.file, hc, a.task, rfl, hr.1, ⟨_, rfl, hc'', a.chan.fine.2.2 a.alone, rfl, fun _ => ?_, fun p => ?_, ?_, ?_, ?_⟩,
      rfl, hr.2.2.2⟩, rfl⟩
  · exact { hld with }
  · rw [if_pos p] at own; simpa [hks] using own.1
  · exact ht
  · simp
  · exact ⟨by simpa [hkf] using a.file.1, a.file.2⟩
end Refine.MoulinBlock
