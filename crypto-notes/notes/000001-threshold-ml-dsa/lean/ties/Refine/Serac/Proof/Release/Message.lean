import Refine.Serac.Proof.Release.Terms
import Refine.Serac.Proof.Release.Wires
/-! # The message of a signer -/
noncomputable section
namespace Refine.Serac.Proof.Release
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE inSlot bar keyBytes Cores)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]
open NunatakCores.Proof.Sign (wipe_vec shl_rule hold_length hold_red shifted_length)
open Sign (pads Ready)

theorem mapM_length {α β : Type} {g : α → Draws β} : ∀ {l : List α} {i y j}, l.mapM g i = some (y, j) → y.length = l.length
  | [], _, _, _, e => by cases e; rfl
  | _ :: _, _, _, _, e => by
    obtain ⟨_, _, _, -, e2, rfl⟩ := mapM_cons e
    simp [mapM_length e2]
theorem run_some {α : Type} {x : Draws α} {y} (e : x.run' 0 = some y) : ∃ j, x 0 = some (y, j) := by
  obtain ⟨⟨y', j⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨j, e'⟩

theorem terms_loop (W : Words64) (L : view.Limits) {w d κ mine σ} (n : Usize) (h : Drawn w d n.val κ mine σ) (x : release.Wires)
    (a : seed_engine.k.K) (b : U32) (c : U64) (all : alloc.vec.Vec Words) {g : ℕ → K} {low gap test lq lp} (hn : n.val ≤ 32) (h0 : all.val = [])
    (h1 : elsK x.top.val = (List.range κ).map g) (h2 : IsF x.low low) (h3 : IsP x.gap gap) (h4 : elK x.test = test) (hb : IsQ b lq) (hc : IsP c lp) :
    release.message_loop0 ⟨0#usize, n⟩ L w d x a b c all ⦃ r => List.Forall₂ IsFour r.val ((List.range n.val).map fun i =>
      (∑ s ∈ Finset.range κ, σ.top s i * g s + (σ.keys i).1 * elK a, ((σ.blinds i).1 * low + (σ.keys i).2.1) * inF lq,
        ((σ.blinds i).2.1 * inSix gap + (σ.keys i).2.2.1) * inSix lp, (σ.blinds i).2.2 * test + (σ.keys i).2.2.2 * elK a)) ⦄ := by
  have M := Copy.usize_max W
  unfold release.message_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Words) => List.Forall₂ IsFour r.val ((List.range k).map fun i =>
      (∑ s ∈ Finset.range κ, σ.top s i * g s + (σ.keys i).1 * elK a, ((σ.blinds i).1 * low + (σ.keys i).2.1) * inF lq,
        ((σ.blinds i).2.1 * inSix gap + (σ.keys i).2.2.1) * inSix lp, (σ.blinds i).2.2 * test + (σ.keys i).2.2.2 * elK a)))
    _ _ _ _ (by simp) (by rw [h0]; exact .nil) ?_ ?_
  · intro i it it' v hi e hv
    have lv : v.val.length = i.val := by simpa using hv.length_eq
    simp only [release.message_loop0.body, e, bind_tc_ok, rule.BLINDS]
    refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
    simp only [Sign.holds_eq, bind_tc_ok, if_true]
    refine spec_bind (terms_spec W h x i a b c hn hi h1 h2 h3 h4 hb hc) fun t ht => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v t (by omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ev, List.range_succ, List.map_append]
    exact List.rel_append hv (.cons ht .nil)
  · intro it it' v e hv
    simp only [release.message_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

theorem pads_loop {st : sign.Step} {sh : key.Share} {layer n} (h : Ready st sh layer n) (o : alloc.vec.Vec Usize) (all : alloc.vec.Vec Words)
    (z : alloc.vec.Vec U32) {x x' y y'} (ho : nats o.val = (pads st sh layer).others) (ha : List.Forall₂ IsFour all.val x) (hz : HoldQ z.val y)
    (ex : (pads st sh layer).others.foldlM (fun x l => (x.mapM (padFour ((pads st sh layer).tape "serac/release-pad" 0 l)
      ((pads st sh layer).sign l))).run' 0) x = some x')
    (ey : (pads st sh layer).others.foldlM (fun z l => (padQ ((pads st sh layer).tape "serac/response" 0 l) ((pads st sh layer).sign l) z).run' 0)
      y = some y') :
    release.message_loop1 sh ⟨0#usize, o.len⟩ st.signers st.d sh.group.profile.kind sh.group.profile.t sh.group.profile.scale
      sh.group.profile.cores.form sh.group.profile.cores.n sh.group.profile.cores.f sh.group.profile.cores.stages
      sh.group.profile.cores.nonce_digits sh.group.profile.cores.block_digits sh.group.profile.cores.middle sh.group.profile.cores.cell_bits
      sh.group.profile.cores.masks sh.group.profile.cores.slots sh.group.profile.cores.approvers sh.group.profile.cores.sealed sh.group.profile.sealed sh.group.holders sh.group.setup sh.group.kid
      sh.group.pk sh.group.t sh.group.a sh.group.tr sh.me sh.own sh.s1 sh.s2 sh.ring sh.gamma sh.tag sh.tags sh.sigmas sh.origin sh.keys layer all o z
      ⦃ a r => List.Forall₂ IsFour a.val x' ∧ x'.length = x.length ∧ HoldQ r.val y' ∧ y'.length = y.length ⦄ := by
  have lo : o.val.length = (pads st sh layer).others.length := by rw [← ho, nats_length]
  unfold release.message_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec Words × alloc.vec.Vec U32) => ∃ u v, List.Forall₂ IsFour s.1.val u ∧ u.length = x.length ∧
    HoldQ s.2.val v ∧ v.length = y.length ∧
    ((pads st sh layer).others.drop k).foldlM (fun x l => (x.mapM (padFour ((pads st sh layer).tape "serac/release-pad" 0 l)
      ((pads st sh layer).sign l))).run' 0) u = some x' ∧
    ((pads st sh layer).others.drop k).foldlM (fun z l => (padQ ((pads st sh layer).tape "serac/response" 0 l)
      ((pads st sh layer).sign l) z).run' 0) v = some y') _ _ _ _ (by simp) ⟨x, y, ha, rfl, hz, rfl, ex, ey⟩ ?_ ?_
  · rintro i it it' ⟨a, r⟩ hi e ⟨u, v, h1, h2, h3, h4, e1, e2⟩
    have hi : i.val < (pads st sh layer).others.length := by simpa [lo] using hi
    rw [List.drop_eq_getElem_cons hi, List.foldlM_cons] at e1 e2
    obtain ⟨u', f1, e1⟩ := Option.bind_eq_some_iff.1 e1
    obtain ⟨v', f2, e2⟩ := Option.bind_eq_some_iff.1 e2
    obtain ⟨j1, f1⟩ := run_some f1
    obtain ⟨j2, f2⟩ := run_some f2
    obtain ⟨l, el, hl⟩ := spec_imp_exists (Sign.at_list ho i hi)
    have ll := hl ▸ Sign.others_lt h _ (List.getElem_mem hi)
    rw [← hl, ← Sign.sign_eq] at f1 f2
    simp only [release.message_loop1.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, el]
    refine spec_bind (Sign.pads_spec h l 0#usize _ (by constructor <;> decide +kernel) ll (by simp)) fun s hs => ?_
    refine spec_bind (pad_spec _ s _ hs h1 f1) fun ⟨a', _⟩ ha' => ?_
    refine spec_bind (Sign.pads_spec h l 0#usize _ (by constructor <;> decide +kernel) ll (by simp)) fun s hs => ?_
    refine spec_bind (Sign.pad_spec _ s _ hs h3 f2) fun ⟨r', _⟩ ⟨hr', _⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, u', v', ha', (mapM_length f1).trans h2, hr', (Sign.padQ_length f2).trans h4, e1, e2⟩
  · rintro it it' ⟨a, r⟩ e ⟨u, v, h1, h2, h3, h4, e1, e2⟩
    rw [List.drop_eq_nil_of_le (by simp [lo])] at e1 e2
    cases e1; cases e2
    simp only [release.message_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4⟩

theorem covers_loop (W : Words64) (sh : key.Share) (L : view.Limits) (vw : Array U8 64#usize) {w d κ σ} (n : Usize) (all : alloc.vec.Vec Usize)
    (z : alloc.vec.Vec U32) (last : alloc.vec.Vec U8) {S : ℕ} {y b' y'} (hj : sh.me.val < 256) (ha : nats all.val = listed S)
    (hn : n.val ≤ (listed S).length) (h : Drawn w d n.val κ (((listed S).take n.val).idxOf? sh.me.val) σ) (hz : HoldQ z.val y)
    (e : (if sh.me.val ∈ (listed S).take n.val then (underWrap (bytes vw.val) sh.me.val (three (front σ.own)) (bytes last.val), ·) <$>
      underLock (bytes vw.val) sh.me.val (three (front σ.own) ++ kBytes σ.own.2.2.2) 1 y else pure (bytes last.val, y)) = some (b', y')) :
    release.message_loop2 sh ⟨0#usize, n⟩ vw L w d all z last ⦃ r l => HoldQ r.val y' ∧ bytes l.val = b' ⦄ := by
  unfold release.message_loop2
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec U8) =>
    if sh.me.val ∈ (listed S).take k then HoldQ s.1.val y' ∧ bytes s.2.val = b' else s = (z, last)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨r, l⟩ hi e' hs
    have hi' : i.val < (listed S).length := by omega
    simp only [release.message_loop2.body, e', bind_tc_ok]
    refine spec_bind (Sign.at_list ha i hi') fun j ej => ?_
    rw [List.take_succ_eq_append_getElem hi', ← ej]
    split
    · rename_i c
      subst c
      have fresh : sh.me.val ∉ (listed S).take i.val := fun m => by
        obtain ⟨k, hk, ek⟩ := List.getElem_of_mem m
        rw [List.getElem_take, ej, (listed_nodup S).getElem_inj_iff] at ek
        simp at hk; omega
      have mem : sh.me.val ∈ (listed S).take n.val := ej ▸ List.mem_take_iff_getElem.2 ⟨i.val, by omega, rfl⟩
      rw [if_neg fresh] at hs
      cases hs
      rw [if_pos mem] at e
      obtain ⟨y'', e, c⟩ := Option.map_eq_some_iff.1 e
      cases c
      have own := h.own i.val (by
        rw [Option.mem_def, List.idxOf?_eq_some_iff]
        refine ⟨by simp; omega, by rw [List.getElem_take, ej], fun k hk c => fresh ?_⟩
        rw [List.getElem_take] at c
        exact c ▸ List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩)
      refine spec_bind (vec_at w.keys i (h.keys.1 ▸ hi)) fun ks eq => ?_
      rw [getElem!_pos w.keys.val _ (h.keys.1 ▸ hi), ← eq] at own
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine spec_bind (cover_spec W L vw sh.me ks d _ _ hj own hz e) fun ⟨l', r'⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_pos (by simp)]
      exact ⟨h2, h1⟩
    · rename_i c
      have : sh.me.val ≠ j.val := fun x => c (UScalar.eq_of_val_eq x.symm)
      exact (spec_ok _).2 ⟨_, rfl, by simpa [this] using hs⟩
  · rintro it it' ⟨r, l⟩ e' hs
    simp only [release.message_loop2.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    split at hs
    · exact hs
    · rename_i c
      rw [if_neg c] at e
      cases e; cases hs
      exact ⟨hz, rfl⟩

theorem wipe_four (x : Words) : ∃ y, (TupleABCD.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
    (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes)
    (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)).zeroize x = ok y := by
  have zeroK (a) : ∃ y, (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes).zeroize a = ok y :=
    (spec_imp_exists defaultK_spec).imp fun _ h => h.1
  obtain ⟨a, ea⟩ : ∃ y, (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes).zeroize x.1 = ok y := zeroK _
  obtain ⟨b, eb⟩ : ∃ y, (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes).zeroize x.2.1 = ok y := by
    show ∃ y, seed_engine.fq.F.Insts.CoreDefaultDefault.default = ok y
    simp [seed_engine.fq.F.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
  obtain ⟨c, ec⟩ : ∃ y, (zeroize.Zeroize.Blanket seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes).zeroize x.2.2.1 = ok y := ⟨_, defaultSix_eq⟩
  obtain ⟨d, ed⟩ : ∃ y, (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes).zeroize x.2.2.2 = ok y := zeroK _
  exact ⟨(a, b, c, d), by
    unfold TupleABCD.Insts.ZeroizeZeroize
    simp only [TupleABCD.Insts.ZeroizeZeroize.zeroize] at ea eb ec ed ⊢
    simp only [ea, eb, ec, ed, bind_tc_ok]⟩

theorem message_spec (W : Words64) (st : sign.Step) (sh : key.Share) (layer : Slice (Array U8 32#usize)) (L : view.Limits) (w d) (v : view.View)
    (a : attempts.Attempt) (rest : Slice U32) (point : U64) (κ : items.Kit) (out : alloc.vec.Vec U8) {σ b}
    (h : Signer sh layer L st.signers.val) (hv : FitView sh.group.profile st.signers.val v) (ha : FitAttempt sh.group.profile a)
    (hr : rest.val.length = 1536) (hr' : Red rest.val) (hp : point.val < wideP) (hκ : FitKit sh.group.profile κ) (ho : out.val.length < 2 ^ 58)
    (hd : Drawn w d (f sh.group.profile + 1) (slots sh.group.profile) ((keepers sh st.signers.val).idxOf? sh.me.val) σ)
    (e : releaseMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) (shown v) a (resQ rest.val) (resP point) κ σ = some b) :
    release.message st sh layer L (w, d) v a (rest, point, κ) out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  have M := Copy.usize_max W
  have row := h.share.group.row
  have z := row.fields
  have me : sh.me.val < sh.group.profile.cores.n.val := h.share.me
  have len : (listed st.signers.val).length = sh.group.profile.t.val := h.signs.1.length
  replace e := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨top, low⟩, e1, e⟩ := e
  replace e := Option.bind_eq_some_iff.1 e
  obtain ⟨x, e2, e⟩ := e
  replace e := Option.bind_eq_some_iff.1 e
  obtain ⟨y, e3, e⟩ := e
  replace e : ∃ u : Bytes × List Fq, (if sh.me.val ∈ keepers sh st.signers.val then
      (underWrap (bytes st.d.val) sh.me.val (three (front σ.own)) (x.flatMap fun y => kBytes y.2.2.2), ·) <$>
        underLock (bytes st.d.val) sh.me.val (three (front σ.own) ++ kBytes σ.own.2.2.2) 1 y
      else pure (x.flatMap fun y => kBytes y.2.2.2, y)) = some u ∧ b = x.flatMap (fun y => three (front y)) ++ u.1 ++ qBytes u.2 := by
    dsimp only at e
    split at e
    · obtain ⟨u, e4, e⟩ := Option.bind_eq_some_iff.1 e
      exact ⟨u, by rwa [if_pos ‹_›], (Option.some.inj e).symm⟩
    · exact ⟨_, if_neg ‹_›, (Option.some.inj e).symm⟩
  obtain ⟨⟨b', y'⟩, e4, rfl⟩ := e
  unfold release.message
  refine spec_bind (Batch.Proof.members_spec _) fun all hall => spec_bind (weights_spec W sh st.signers row h.signs) fun ws hws => ?_
  refine spec_bind (wires_spec W sh st.d v a rest point κ _ (w := atSlot sh st.signers.val) row h.limits hv ha hr hr' hp hκ
    (by rw [deref_val]; exact hws) e1) fun x0 ⟨x1, x2, x3, x4⟩ => ?_
  have lw : ws.val.length = sh.group.profile.cores.slots.val := by simpa [elsK] using congrArg List.length hws
  refine spec_bind (vec_at ws 0#usize (by simp; omega)) fun k0 ek => ?_
  have ek : elK k0 = atSlot sh st.signers.val 0 := by rw [ek, els_at hws]; exact range_at _ z.2.2.2.2.2.2.2.1
  refine spec_bind (lagrangeQ_spec _ _ (by omega)) fun lq hq => spec_bind (lagrangeP_spec _ _ (by omega)) fun lp hlp => ?_
  step as ⟨n0, _⟩
  step as ⟨n, en⟩
  have hd' : Drawn w d n.val (slots sh.group.profile) (((listed st.signers.val).take n.val).idxOf? sh.me.val) σ := en ▸ hd
  refine spec_bind (terms_loop W L n hd' x0 k0 lq lp _ (by omega) rfl x1 x2 x3 x4 hq hlp) fun all1 h1 => ?_
  refine spec_bind (Sign.others_spec h.ready L) fun o ho' => ?_
  refine spec_bind (Sign.response_spec st v a (by omega) h.share.s1 hv.c.1 ha.y) fun z0 hz0 => ?_
  rw [ek, en] at h1
  refine spec_bind (pads_loop h.ready o all1 z0 ho' h1 hz0 e2 e3) fun ⟨all2, z1⟩ ⟨p1, p2, p3, p4⟩ => ?_
  have p2 : x.length = sh.group.profile.cores.f.val + 1 := by simpa using p2
  have p4 : y.length = 1280 := by rw [p4, response, shifted_length, ha.y.1]
  have : sh.group.profile.cores.stages.val ≤ 3 := row.stages.2
  step as ⟨s1, _⟩
  refine spec_bind (sent_bytes_spec W _ s1 sh.me row h.limits (by rw [deref_val]; exact hv.parts) (S := st.signers.val) (by omega)) fun m em => ?_
  have := sentBytes_le (S := st.signers.val) row s1.val sh.me.val
  step as ⟨m', em'⟩
  step as ⟨out1, eo⟩
  refine spec_bind (put_spec W _ out1 (x := x) (by rw [deref_val]; exact p1) (by omega) (by rw [eo]; omega)) fun ⟨last, out2⟩ ⟨q1, q2⟩ => ?_
  step as ⟨n', en'⟩
  obtain rfl : n' = n := UScalar.eq_of_val_eq (by omega)
  refine spec_bind (covers_loop W sh L st.d n' all z1 last (b' := b') (y' := y') (by omega) hall (by omega) hd' p3
    (by rw [q1, en]; exact e4)) fun ⟨z2, last1⟩ ⟨r1, r2⟩ => ?_
  have three' : (x.flatMap fun y => three (front y)).length = 101 * x.length := by simp [List.length_flatMap, three_length, mul_comm]
  have lb : b'.length = 32 * x.length ∧ y'.length = 1280 := by
    have four : (x.flatMap fun y => kBytes y.2.2.2).length = 32 * x.length := by simp [List.length_flatMap, kBytes_length, mul_comm]
    split at e4
    · obtain ⟨u, e4, c⟩ := Option.map_eq_some_iff.1 e4
      cases c
      exact ⟨by rw [underWrap_length, four], (underLock_length e4).trans p4⟩
    · cases e4; exact ⟨four, p4⟩
  have l2 : out2.val.length = out.val.length + 101 * x.length := by rw [← three', ← bytes_length, q2, eo]; simp
  have l3 : last1.val.length = 32 * x.length := by rw [← lb.1, ← r2, bytes_length]
  have l4 := (hold_length r1).trans lb.2
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => spec_bind (extend_spec out2 _ (by rw [deref_val]; omega)) fun out3 e5 => ?_
  refine spec_bind (put_values_spec W out3 z2.deref 23#usize (by simp [e5]; omega) (by simp; omega) (by simp)
    fun u hu => (hold_red r1 u (by simpa using hu)).trans (by decide)) fun out4 e6 => ?_
  have e6 : bytes out4.val = bytes out.val ++ (x.flatMap (fun y => three (front y)) ++ b' ++ qBytes y') := by
    rw [e6, e5, deref_val, deref_val, r1, bytes_append, q2, r2, eo, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
  have l5 : out.val.length ≤ out4.val.length := by simpa using (congrArg List.length e6).ge.trans' (by simp)
  step as ⟨s6, _⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => spec_bind (wipe_vec _ wipe_four _) fun _ _ => spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => ?_
  exact (spec_ok _).2 e6

theorem send_spec : Releases := by
  intro W sh k layer L st v a rest point κ σ out b p keys hk hv ha hr hr' hp hκ ho hd e
  have M := Copy.usize_max W
  have z := keys.share.group.row.fields
  have len : (listed st.signers.val).length = sh.group.profile.t.val := keys.signs.1.length
  unfold release.send
  refine spec_bind (Batch.Proof.members_spec _) fun all hall => ?_
  have la : all.val.length = sh.group.profile.t.val := by rw [← len, ← hall, nats_length]
  step as ⟨n, en⟩
  step as ⟨s, es, _⟩
  obtain ⟨id, eid, hid⟩ := spec_imp_exists (digest_spec "serac/release" (Array.make 2#usize [sh.group.kid.to_slice, st.d.to_slice]).to_slice
    (by constructor <;> decide +kernel))
  obtain ⟨w, d, e1, e2, hd⟩ := hd s id (by rw [es, keepers, ← hall, nats, nats, ← List.map_take, ← en]; simp [List.slice]) (by simpa [joined, Rust.parts] using hid)
  simp only [e1, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, lift, eid, e2]
  exact spec_bind (message_spec W st sh layer L w d v a rest point κ out keys hv ha hr hr' hp hκ ho hd e) fun r hr => (spec_ok _).2 ⟨rfl, hr⟩

end Refine.Serac.Proof.Release
