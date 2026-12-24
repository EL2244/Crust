import Refine.FrazilRobust.Proof.Rows.Base
import Refine.FrazilRobust.Proof.Batch
/-! # The cases on an audit -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Shadow
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.firm.account.sheet (Sheet)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Parts
open Refine.SeedEngine.Batch.Proof (toVec_spec)
open Refine.SeedEngine.Proof.Gr (aget)

theorem less_spec {x sent : audit.Sums} {a b} (hx : IsTotals x a) (hs : IsTotals sent b) (l1 : b.first.length = a.first.length)
    (l2 : b.second.length = a.second.length) :
    case.less x sent ⦃ r => IsTotals r ⟨lessWide a.first b.first, lessWide a.second b.second, -b.mu, b.keys⟩ ⦄ := by
  obtain ⟨rfl, -⟩ := hx
  obtain ⟨rfl, red⟩ := hs
  obtain ⟨u, v, e⟩ := List.length_eq_two.1 (show x.x.val.length = 2 from x.x.property)
  simp only [totalsIn, nats_length] at l1 l2
  unfold case.less
  step as ⟨c, back, hc, hb⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, aget sent.x 0#usize (by simp), aget sent.x 1#usize (by simp)]
  refine spec_bind (subtract_spec _ _ (show _ = c.val.length by simpa [hc, e] using l1)) fun s (hs : _ = lessWide (nats c.val) _) => ?_
  step as ⟨d, back', hd, hb'⟩
  refine spec_bind (subtract_spec _ _ (show _ = d.val.length by simpa [hd, hb, e] using l2)) fun s' (hs' : _ = lessWide (nats d.val) _) => ?_
  refine spec_bind (SeedEngine.Proof.minusF_spec _ _ SeedEngine.Proof.isF_zero.1 red) fun f hf => (spec_ok _).2 ⟨?_, hf.1⟩
  simp [totalsIn, hb', hb, e, hs, hs', hc, hd, hf.2, SeedEngine.Proof.isF_zero.2]
theorem zeros_sized (n : Usize) : Sized n.val q (Array.repeat n 0#u32).to_slice.val :=
  ⟨by simp, fun x hx => by rw [show x = 0#u32 from List.eq_of_mem_replicate (n := n.val) (by simpa using hx)]; decide⟩

variable [X : Ext]
theorem shadow_rows_took (W : Words64) {g : Group} (hp : Robust g.profile) {s} (hs : IsSource g s) (sheet : Sheet) (m : Usize) (hm : Degree m.val) (last : Digest)
    (v : Slice U8) (y : Usize) (hy : y.val < 128) (t : Slice U8) (ht : t.val.length = 30752) (sent : audit.Sums) {z w} (hz : IsTotals sent z) (fz : z.Fits m.val)
    (e : blend g.profile (bytes last.val) y.val (bytes v.val) = some w) : let x := w.sums m.val (nonceTold m.val (bytes t.val)) [] []
    Tracks (case.shadow_rows sheet (g.profile, m, s) (last, v) (y, t) sent) Took
      ((auditRows (lessWide x.first z.first) (lessWide x.second z.second) (-z.mu) z.keys).foldlM Entry.on sheet) := by
  obtain ⟨_, e1, h1⟩ := spec_imp_exists (nonce_told_spec W nonces_holds m hm t)
  rw [if_pos ht] at h1
  obtain ⟨u, rfl, hu⟩ := h1
  have lu : u.val.val.length = m.val * 2816 := by simpa [nonceTold, nonceFrom, Batch.planes_length] using congrArg List.length hu
  obtain ⟨a1, a2⟩ := (sites_holds W g hp).1 s y hs hy
  simp only [case.shadow_rows, e1, bind_tc_ok, branch_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
  refine .step a1 fun a ha => .step ((sites_holds W g hp).2 a (ha ▸ a2)).1 fun k hk => .step (zeros_spec _ _ rfl _) fun o ho =>
    .step ((blends_holds W _ hp).1 last y v w e) fun b hb => .step (((blends_holds W _ hp).2 b w hb _ ?_).2 _ _ m.val ?_ (by simpa using lu) (zeros_sized _)) fun x ⟨hx, fx⟩ =>
    .step (less_spec hx hz (fz.1.1.trans fx.1.1.symm) (fz.2.1.trans fx.2.1.symm)) fun r hr => ?_
  · rw [hb.2.2.2.2.2, ← keys_length a2 hp, ← ha, ← hk]; simp [ho]
  · rcases hm with e | e | e <;> omega
  · rw [deref_val, hu] at hr
    simpa only [Blend.sums] using audit_rows_took sheet r hr
theorem sums_spec (W : Words64) {g : Group} (hp : Robust g.profile) {t : Terms} (ht : Valid t) (hv : Serves t g.profile) (j : Usize) {s} (hs : IsSource g s)
    (last : Digest) (texts : Slice U8) (K : Slice Usize) (lK : K.val.length ≤ 8) (hK : ∀ y ∈ K.val, y.val < s.order.attempts.val) (v : Slice U8)
    (sent : Slice audit.Sums) (z) (hz : List.Forall₂ IsTotals sent.val z) (fz : ∀ x ∈ z, x.Fits (deg g.profile)) :
    Runs IsCase (case.sums (g, t, j) (s, last, v) (K, texts) sent) (sumsShadow g t j.val s (bytes last.val) (bytes v.val) (nats K.val) (bytes texts.val) z) := by
  have := huge W
  have z0 := source_sizes hp hs
  have lz := hz.length_eq
  obtain ⟨sheet, e⟩ := new_returns t j none
  simp only [runs_iff, case.sums, sumsShadow, uncurry_apply_pair, e, bind_tc_ok, sheetOn_eq e, foldlM_flat]
  refine .step (SeedEngine.Proof.small_spec _ ht) fun E ⟨hm, he, _⟩ => ?_
  rw [← deg_eq hv, ← he] at fz
  rw [← he] at hm ⊢
  obtain ⟨c, ec, hc⟩ := spec_imp_exists described_spec
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Usize.mul_spec (x := c) (y := K.len) (by scalar_tac))
  simp only [ec, en, bind_tc_ok, nats_length, bytes_length]
  refine .test (fun ⟨c1, c2, c3⟩ => ?_) fun c => by split_ifs <;> first | simp | exact absurd ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩ c
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  refine rich_each _ fun rows hr => ?_
  have lr : rows.length = K.val.length := by simpa [c1] using hr.length_eq.symm
  unfold case.sums_loop
  refine .both (guarded _ rows _ (·.2) id (fun _ (y : Sheet × Res Unit) x => y.1 = x) _ _ _ (by simp [lr]) ⟨rfl, rfl⟩ ?_ ?_ ?_) ?_ ?_
  · rintro i it it' ⟨x, r⟩ _ hi en rfl rfl
    have hi' : i.val < K.val.length := lr ▸ hi
    obtain ⟨w, ew, er⟩ := (List.forall₂_iff_get.1 hr).2 i.val (by simp; omega) hi
    simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_zip, zero_add, show (nats K.val)[i.val]'(by simpa) = K.val[i.val].val by simp [nats]] at ew er
    simp only [case.sums_loop.body, en, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, sat K i hi', er]
    refine fun r h => text_spec W texts i (by omega) fun u hu lu => ?_
    rw [sat sent i (by omega), bind_tc_ok]
    rw [← hu] at h
    exact spec_bind (shadow_rows_took W hp hs x E.m hm last v _ (by have := hK _ (List.getElem_mem hi'); omega) u lu _
      ((List.forall₂_iff_get.1 hz).2 i.val (by omega) (by omega)) (fz _ (List.getElem_mem _)) ew r h) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro i it it' ⟨x, r⟩ y en rfl
    simp [case.sums_loop.body, en, core.result.Result.is_ok]
  · rintro it it' ⟨x, r⟩ en
    simp [case.sums_loop.body, en]
  · rintro _ a ⟨⟨x, r⟩, rfl, h⟩
    obtain ⟨_, rfl, rfl⟩ := matches_ok' h
    simp only [id, uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
    refine .pure (spec_bind (head_spec W _ s (body_length hs)) fun c1 ⟨h1, l1⟩ => spec_bind (extend_spec _ _ (by simp; omega)) fun c2 h2 =>
      spec_bind (extend_spec _ _ (by simp [h2]; omega)) fun c3 h3 => spec_bind (beside_spec _) fun b hb => spec_bind (extend_spec _ _ (by simp [h3, h2]; omega)) fun c4 h4 =>
      spec_bind (Values.put_set_spec _ K hK) fun u hu => spec_bind (extend_spec _ _ ?_) fun c5 h5 => (spec_ok _).2 ⟨?_, rfl⟩)
    · have := congrArg List.length hu
      simp [setBytes, h4, h3, h2] at this ⊢; omega
    · simp [h5, h4, h3, h2, h1, hb, hu, case.AUDIT]
  · rintro _ a ⟨⟨x, r⟩, rfl, h⟩
    obtain rfl := matches_err' h
    simp
omit X in
theorem keys_spec (W : Words64) {g : Group} (hp : Robust g.profile) (t : Terms) (j : Usize) {s} (hs : IsSource g s) (K : Slice Usize) (lK : K.val.length ≤ 8)
    (hK : ∀ y ∈ K.val, y.val < s.order.attempts.val) (sent : Slice seed_engine.k.K) :
    Runs IsCase (case.keys (g, t, j) s K sent) (keysShadow g t j.val s (nats K.val) (elsK sent.val)) := by
  have := huge W
  have z0 := source_sizes hp hs
  obtain ⟨sheet, e⟩ := new_returns t j none
  simp only [runs_iff, case.keys, keysShadow, uncurry_apply_pair, e, bind_tc_ok, sheetOn_eq e, List.foldlM_cons, List.foldlM_nil, bind_pure, Entry.on]
  refine .step (keys_of_spec W hp hs K (by omega) fun y hy => by have := hK y hy; omega) fun v ⟨hv, _⟩ => ?_
  simp only [← hv, elsK, List.length_map]
  refine .test (fun c => ?_) fun c => by rw [if_pos (by scalar_tac)]; simp
  rw [if_neg (by scalar_tac), ← elsK, ← word_of (x := sent.len) (by simp)]
  refine .step (toVec_spec _ (fun _ => rfl) _) fun u hu => ?_
  rw [dataK_of (v := u) (by rw [hu])]
  refine on_sheet (took _) fun x => .pure (spec_bind (head_spec W _ s (body_length hs)) fun c1 ⟨h1, l1⟩ =>
    spec_bind (Values.put_set_spec _ K hK) fun u hu => spec_bind (extend_spec _ _ ?_) fun c5 h5 => (spec_ok _).2 ⟨?_, rfl⟩)
  · have := congrArg List.length hu
    simp [setBytes] at this ⊢; omega
  · simp [h5, h1, hu, case.KEYS]

end Refine.FrazilRobust.Proof.Shadow
