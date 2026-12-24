import Refine.MoulinBlock.Proof.BlockMeets
import Refine.MoulinBlock.Proof.Sets
/-! # src/block.rs: the two starts -/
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
omit X in
theorem task_clone (t : task.Task) : task.Task.Insts.CoreCloneClone.clone t = ok t := by
  obtain ⟨a, k, i, c, v, o, o'⟩ := t
  have arr {N} (x : Array U8 N) : core.array.CloneArray.clone core.clone.CloneU8 x = ok x := array_clone x
  have two (x : Array (Array U8 64#usize) 2#usize) : core.array.CloneArray.clone (core.clone.CloneArray 64#usize core.clone.CloneU8) x = ok x := by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) x fun y _ => arr y)
    exact e
  cases o <;> cases o' <;> simp [task.Task.Insts.CoreCloneClone.clone, task.Kind.Insts.CoreCloneClone.clone, arr, two, Rust.vec_clone, Std.lift,
    core.option.Option.Insts.CoreCloneClone.clone]
omit X in
theorem zeroized {α} {f : Result α} {Q} (h : f ⦃ Q ⦄) (a : Array U8 64#usize) : (do
    let x ← f
    let _ ← Array.Insts.ZeroizeZeroize.zeroize (moulin_block.zeroize.Zeroize.Blanket moulin_block.U8.Insts.ZeroizeDefaultIsZeroes) a
    ok x) ⦃ Q ⦄ := by
  have zero (x) : zeroize.Zeroize.Blanket.zeroize moulin_block.U8.Insts.ZeroizeDefaultIsZeroes x = ok 0#u8 := rfl
  have each : ∀ l : List U8, ∃ m, zeroize.each (zeroize.Zeroize.Blanket.zeroize moulin_block.U8.Insts.ZeroizeDefaultIsZeroes) l = ok m := fun l => by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons x l ih => obtain ⟨m, e⟩ := ih; exact ⟨⟨0#u8 :: m.val, by simp [m.property]⟩, by
        simp only [zeroize.each, e, zero, bind_tc_ok]⟩
  obtain ⟨m, e⟩ := each a.val
  exact spec_bind h fun _ hx => by simpa only [Array.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok, spec_ok] using hx
variable (w : Wide)
include w
omit set in
theorem serving_spec {c C g G} (hc : ComIs c C) (hg : GroupIs g G) (S : Slice U8) :
    suite.serving c g S ⦃ r => Ends (fun p _ => ParamsAre p (sizeOf C)) r (check .Task (Serving calls C G (nats S.val))) ⦄ := by
  have arr {N} (a b : Array U8 N) : a = b ↔ bytes a.val = bytes b.val := ⟨fun h => h ▸ rfl, fun h => (Array.eq_iff _ _).2 (bytes_inj.1 h)⟩
  unfold suite.serving
  refine spec_bind (com_numbers w hc).2.2.2.2.1 fun d hd => ?_
  simp only [array_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ G.committee = C.hash calls ∧ C.Quorum (nats S.val)) ?_ fun b hb => ?_
  · rw [← hg.1, ← hd, ← arr]
    split
    · exact spec_mono (com_quorum w hc S) fun b h => by rw [h, and_iff_right (of_decide_eq_true ‹_›)]
    · exact (spec_ok _).2 ⟨nofun, fun h => absurd (decide_eq_true h.1) ‹_›⟩
  simp only [check_eq, check, bind_tc_ok, hb]
  by_cases one : G.committee = C.hash calls ∧ C.Quorum (nats S.val)
  swap
  · rw [if_neg one, if_neg fun h : Serving calls C G _ => one ⟨h.1, h.2.1⟩]; simp only [asks, bind_tc_ok]; exact (spec_ok _).2 rfl
  rw [if_pos one]
  simp only [asks, bind_tc_ok]
  refine spec_bind (com_numbers w hc).2.2.1 fun u hu => spec_bind (params_spec u _) fun o ho => ?_
  have len : (Slice.len S).val = (nats S.val).length := by simp [nats]
  rw [hu, len] at ho
  cases o with
  | none => rw [if_neg fun h : Serving calls C G _ => ho h.2.2]; exact (spec_ok _).2 rfl
  | some p =>
    rw [if_pos (show Serving calls C G _ from ⟨one.1, one.2, ho.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩⟩)]
    refine (spec_ok _).2 ?_
    rcases ho with ⟨e, -, h⟩ | ⟨e, -, h⟩ <;> simpa [Ends, sizeOf, e] using h
omit set in
theorem admit_block {c C g G} (hc : ComIs c C) (hg : GroupIs g G) {t : task.Task} (one : t.name ≠ none) :
    block.admit eighteen c g t ⦃ r => Ends (fun p _ => ParamsAre p (sizeOf C)) r (check .Task (Admits calls (jobOf t) C G)) ⦄ := by
  have arr {N} (a b : Array U8 N) : a = b ↔ bytes a.val = bytes b.val := ⟨fun h => h ▸ rfl, fun h => (Array.eq_iff _ _).2 (bytes_inj.1 h)⟩
  obtain ⟨nm, e⟩ := Option.ne_none_iff_exists'.1 one
  unfold block.admit
  simp only [e, core.option.Option.Insts.CoreCmpPartialEqOption.eq, array_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ (jobOf t).title = G.title ∧ (jobOf t).committee = G.committee) ?_ fun named hn => ?_
  · simp only [jobOf, e, ← hg.1, ← hg.2.1]
    by_cases c : nm = g.name <;> simp [c, ← arr]
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ (jobOf t).title = G.title ∧ (jobOf t).committee = G.committee ∧
    (jobOf t).attempts = 238) ?_ fun b hb => ?_
  · cases named
    · exact (spec_ok _).2 ⟨nofun, fun h => hn.2 ⟨h.1, h.2.1⟩⟩
    have := attempts_val
    simp only [if_true, Std.lift, bind_tc_ok, eighteen, suite.Eighteen.Insts.Moulin_blockSuiteSuite, (hn.1 rfl).1, (hn.1 rfl).2, true_and]
    exact (spec_ok _).2 (by simp only [jobOf]; scalar_tac)
  simp only [check_eq, bind_tc_ok, hb]
  split_ifs with c <;> simp only [asks, bind_tc_ok]
  · refine spec_mono (serving_spec w hc hg _) fun r hr => ?_
    have : Admits calls (jobOf t) C G ↔ Serving calls C G (nats (alloc.vec.Vec.deref t.signers).val) := by
      rw [Rust.deref_val]; exact ⟨fun h => h.2.2.2, fun h => ⟨c.1, c.2.1, c.2.2, h⟩⟩
    simpa only [check, this] using hr
  · rw [check, if_neg fun h : Admits calls _ C G => c ⟨h.1, h.2.1, h.2.2.1⟩]; exact (spec_ok _).2 rfl
theorem block_new (hrun : BlockRuns t₀ B run) {t : task.Task} {c p g G} (hg : GroupIs g G) (o : U64) :
    block.Block.new J eighteen { t₀ with crs := r } c t p g o ⦃ s => s.channel = c ∧ s.phase = .Nonces ∧ s.params = p ∧ s.public = g ∧
      FileIs s.key_file (G.keyFile calls (Wire.le 8 o.val)) ∧ CoinsIs s.coins .empty ∧ PrepIs B ch 0 s.prep .start ∧
      Began t₀.placement.layout s.prep.program none ∧ s.lifted.val = [] ∧ s.task = t ⦄ := by
  unfold block.Block.new
  simp only [Std.lift, bind_tc_ok, placement.Placement.impl.layout, (group_facts w hg).1]
  refine spec_bind (prep_new w B (ch := ch) hrun.1) fun p hp => spec_bind ((group_facts w hg).2.2 o) fun f hf => spec_bind coins_none fun c hc => ?_
  simp only [secret_new, check.MacCheck.idle, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, ⟨hf, (file_length ..).le⟩, hc, hp.1, hp.2, rfl, rfl⟩
theorem party_starts (hrun : BlockRuns t₀ B run) (c) {id d s S} (y : Slice U8) (fresh) (hd : IdentityIs id d) (hs : ShareIs s S)
    (seat : ∀ j i, admit (bytes y.val) = .ok j → Admits calls j S.com S.group → j.place S.index = .ok i →
      σ = ⟨j.signers, i, S.group.seed⟩ ∧ set.size = sizeOf S.com) :
    block.Block.party J eighteen { t₀ with crs := c } id s y fresh ⦃ r => Ends (fun x z => PartyIs (·.channel) (BlockIs B) x.1 (some z.1) ∧ bytes x.2.val = z.2) r
      (Blocking.party calls (Serves c t₀.placement.layout S.group.seed) d S (bytes y.val) (bytes fresh.val)) ⦄ := by
  have big := usize_big
  refine zeroized ?_ _
  unfold block.Block.start Blocking.party
  simp only [moulin_unaided.committee.Identity.coin_secret, moulin_unaided.share.Share.impl.committee, moulin_unaided.share.Share.group_key,
    moulin_unaided.share.Share.impl.index, moulin_unaided.share.GroupKey.impl.crs_seed, moulin_unaided.share.Share.impl.mod_p,
    moulin_unaided.share.Share.impl.mod_q, bind_tc_ok]
  refine spec_bind (admit5_spec w y) fun r hr => ?_
  rcases r with t | r <;> rcases e : admit (bytes y.val) with z | j <;> simp only [e, Ends] at hr <;>
    simp only [asks, bind_tc_ok, secret_deref, secret_new, ok_bind, err_bind]
  swap
  · exact (spec_ok _).2 hr
  obtain ⟨rfl, formed, two, dm⟩ := hr
  have few : t.signers.val.length < 256 := by simpa [jobOf, nats] using formed.2.2.1
  refine spec_bind (coins_new _ _) fun co hco => spec_bind (admit_block w hs.2.1 hs.1 fun n => ?_) fun r hr => ?_
  · have := formed.2.2.2.2.2; rw [two] at this; simp [jobOf, n] at this
  unfold check at hr ⊢
  by_cases good : Admits calls (jobOf t) S.com S.group <;> simp only [good, if_true, if_false] at hr ⊢ <;> rcases r with p | r <;>
    simp only [Ends] at hr <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
  swap
  · exact (spec_ok _).2 hr
  have q := good.2.2.2.2.1
  refine spec_bind (task_place w few ((List.isChain_iff_pairwise.1 q.2.1).imp ne_of_lt) _) fun r h1 => ?_
  rw [hs.2.2.1] at h1
  rcases r with i | r <;> rcases e1 : (jobOf t).place S.index with z | i' <;> simp only [e1, Ends] at h1 <;>
    simp only [asks, bind_tc_ok, ok_bind, err_bind]
  swap
  · exact (spec_ok _).2 h1
  obtain ⟨rfl, hi⟩ := h1
  obtain ⟨rfl, sized⟩ := seat _ _ e good e1
  refine spec_bind (com_place w hs.2.1 hd) fun r h2 => ?_
  rcases r with i2 | r <;> rcases e2 : S.com.place d.pub with z | i' <;> simp only [e2, Ends] at h2 <;>
    simp only [asks, bind_tc_ok, ok_bind, err_bind]
  swap
  · exact (spec_ok _).2 h2
  obtain ⟨rfl, h2⟩ := h2
  have := hs.2.1.2.2.2.2.1
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i3 h3 => ?_
  simp only [Std.lift, bind_tc_ok, check_eq]
  by_cases same : i2.val + 1 = S.index
  swap
  · rw [if_neg (by rw [← hs.2.2.1] at same; scalar_tac), if_neg same]; simp only [asks, bind_tc_ok]; exact (spec_ok _).2 rfl
  rw [if_pos (by rw [← hs.2.2.1] at same; scalar_tac), if_pos same]
  simp only [asks, bind_tc_ok, ok_bind, channel.Round.new, task_clone]
  have len : t.signers.val.length ≤ 128 := by simpa [jobOf, nats] using quorum_few hs.2.1.2 q
  have fine : Parties.Fine ⟨(jobOf t).kind = 3, (jobOf t).signers, 0⟩ := ⟨by simpa [jobOf, nats] using len, by simp, fun _ => rfl⟩
  refine spec_bind (nonces_spec w fine _) fun fs hfs => spec_bind (parts5_spec (by omega)) fun ps hps => ?_
  have hps' : owned ps.deref.val = parts (jobOf t) := by rw [vec_deref, hps, partsOf_eq _ dm, parts_eq]
  refine spec_bind (nonce_of_spec hco nofun (by simpa [owned] using (congrArg List.length hps').trans (five_short formed two).1)) fun v ⟨hv, lv⟩ => ?_
  refine spec_bind (keys_for_spec w hs (by simpa [jobOf] using q) (by simp; omega)) fun ks hks => ?_
  simp only [placement.Placement.impl.layout, bind_tc_ok]
  refine spec_bind (holds_spec' w c _ _ _ (jobOf t) (by simp [jobOf])) fun f hf => ?_
  simp only [Option.map_some, hs.1.2.2.1] at hf
  simp only [hf]
  split_ifs with serves <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
  swap
  · exact (spec_ok _).2 rfl
  refine spec_bind (channel_party w few dm len (by simp) (by simpa using hi) (key := S.keyFor (jobOf t).signers)
    (by simpa [jobOf] using hks) _ nofun) fun cn hcn => spec_bind (com_numbers w hs.2.1).2.2.2.1 fun o ho => ?_
  refine spec_bind (block_new w (ch := (jobOf t).channel 0 i.val (S.keyFor (jobOf t).signers) true S.group.seed) hrun hs.1 o)
    fun b ⟨b1, b2, b4, b5, b6, _, b7, b8, b9, b10⟩ => ?_
  simp only [Option.map_some, hs.1.2.2.1, show (0#usize).val = 0 from rfl] at hcn
  rw [← b1] at hcn
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun m1 k1 => spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun m2 k2 => ?_
  rw [hps', show bytes (alloc.vec.Vec.deref id.coins).val = d.hk by simpa using hd.2.1] at hv
  rw [show bytes (alloc.vec.Vec.deref id.coins).val = d.hk by simpa using hd.2.1] at hco
  simp only [hv, ok_bind]
  refine begin_of w (block_meets w hrun c) hcn rfl ⟨hfs, by simp [owned, alloc.slice.Slice.into_vec], .cons (fun _ c => ?_) .nil⟩
    fun _ => ⟨⟨rfl, by simpa [jobOf, nats] using hi, q.2.1, fun i h => ⟨(q.2.2 i h).1, (q.2.2 i h).2.trans this⟩⟩,
      by show ¬ decide ((jobOf t).kind = 3) = true; simp [two], b7.1, by rw [b4, sized]; exact hr,
      b5 ▸ hs.1.2.2.2.1, ⟨b6.1.trans (by rw [ho]; rfl), (file_length ..).le⟩, hco, b2,
      ⟨fun _ => ⟨by simpa [k1, Blocking.new] using hs.2.2.2.1, by simpa [k2, Blocking.new] using hs.2.2.2.2.1⟩, b9⟩,
      by rw [b10, partsOf_eq _ dm, ← parts_eq]; rfl, b10 ▸ len, b7, rfl, b8, fun _ => nofun, rfl⟩
  simp only [plain] at c
  simp [plain, Field.sent, c, Field.entryOf, lv]
theorem coordinator_starts (hrun : BlockRuns t₀ B run) (r) {c C g G} (S : Slice U8) (hc : ComIs c C) (hg : GroupIs g G)
    (seat : Serving calls C G (nats S.val) → σ = ⟨nats S.val, 0, G.seed⟩ ∧ set.size = sizeOf C) :
    block.Block.coordinator J eighteen { t₀ with crs := r } c g S ⦃ r => Ends (fun x z => CoordinatorIs (·.channel) (BlockIs B) x.1 z.1 ∧ bytes x.2.val = z.2) r
      (Blocking.coordinator calls C G (nats S.val)) ⦄ := by
  unfold block.Block.coordinator Blocking.coordinator
  simp only [suite.Eighteen.Insts.Moulin_blockSuiteSuite, Std.lift, bind_tc_ok]
  generalize ha : UScalar.cast .U8 suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE.attempts = a
  replace ha : a.val = 238 := by rw [← ha, UScalar.cast_val_eq, attempts_val]; rfl
  refine spec_bind (to_vec_spec _) fun v hv => spec_bind (admit_block w hc hg nofun) fun r hr => ?_
  have ej : jobOf ⟨moulin_unaided.labels.NAME, .Batch, a, g.committee, v, some g.name, none⟩ = ⟨2, 238, G.committee, nats S.val, G.title, []⟩ := by
    simp [jobOf, hv, hg.1, hg.2.1, ha]
  rw [ej] at hr
  unfold check at hr ⊢
  by_cases good : Admits calls ⟨2, 238, G.committee, nats S.val, G.title, []⟩ C G <;> simp only [good, if_true, if_false] at hr ⊢ <;>
    rcases r with p | r <;> simp only [Ends] at hr <;> simp only [asks, bind_tc_ok, ok_bind, err_bind, task_clone]
  swap
  · exact (spec_ok _).2 hr
  obtain ⟨rfl, sized⟩ := seat good.2.2.2
  have q := good.2.2.2.2.1
  have len : v.val.length ≤ 128 := by simpa [hv, nats] using quorum_few hc.2 q
  have formed : Job.Formed ⟨2, 238, G.committee, nats S.val, G.title, []⟩ :=
    ⟨(by decide : 238 < 256), by simp [← hg.1], by simp [nats, ← hv]; omega, q.2.1, fun i h => by have := (q.2.2 i h).2.trans hc.2.2.2.2.1; omega,
      .inr ⟨by simp [← hg.2.1], .inl ⟨rfl, rfl⟩⟩⟩
  refine spec_bind (write_spec w rfl (ej ▸ formed) rfl) fun y hy => spec_bind (channel_coordinator w (by dsimp only; omega) rfl len (by simp)
    (fun _ => []) _ nofun) fun cn hcn => spec_bind (com_numbers w hc).2.2.2.1 fun o ho => ?_
  simp only [ej, Option.map_some, hg.2.2.1, show (0#usize).val = 0 from rfl] at hy hcn
  refine spec_bind (block_new w (ch := Job.channel ⟨2, 238, G.committee, nats S.val, G.title, []⟩ 0 0 (fun _ => []) false G.seed)
    hrun hg o) fun b ⟨b1, b2, b4, b5, b6, b0, b7, b8, b9, b10⟩ => spec_bind (nonces_spec w hcn.fine _) fun fs hfs => ?_
  refine spec_bind (first_round w (x := []) hfs rfl (by simp) nofun) fun R hR => ?_
  exact spec_bind (opens_of w (block_meets w hrun default)
    (st := .new calls ⟨2, 238, G.committee, nats S.val, G.title, []⟩ C G 0 0 .empty) (b1 ▸ hcn) (by simp [Job.channel]) hR
    ⟨⟨rfl, by have := q.1; have := hc.2.2.1; dsimp only at *; omega, q.2.1, fun i h => ⟨(q.2.2 i h).1, (q.2.2 i h).2.trans hc.2.2.2.2.1⟩⟩,
      by simp [Job.channel], b7.1, by rw [b4, sized]; exact hr,
      b5 ▸ hg.2.2.2.1, ⟨b6.1.trans (by rw [ho]; rfl), (file_length ..).le⟩, b0, b2, ⟨nofun, b9⟩, by rw [b10, partsOf_eq _ rfl, ej, ← parts_eq]; rfl, b10 ▸ len, b7, rfl, b8,
      nofun, rfl⟩) fun c h => (spec_ok _).2 ⟨h, hy⟩
end Refine.MoulinBlock
