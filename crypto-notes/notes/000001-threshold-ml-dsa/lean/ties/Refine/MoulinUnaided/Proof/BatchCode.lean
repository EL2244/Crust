import Refine.MoulinUnaided.Proof.Rounds
import Refine.MoulinUnaided.Proof.CoreGauss
import Refine.MoulinUnaided.Proof.DealCode
import Refine.MoulinUnaided.Proof.Messages
/-! # src/batch.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
  {B : Box I pl.layout En σ} {n : ℕ} {k : Size} {run : BatchRun ω} {s : batch.Batch E} {ch : Chan} {st : Batching ε ω}
  {L : channel.Landed} {l : Landed} {fs : List Field} {r : crs.Crs}

/-- What holds in each phase. -/
structure At (σ : Seat) (pl : placement.Placement) (n : ℕ) (k : Size) (s : batch.Batch E) (ch : Chan) (st : Batching ε ω) : Prop where
  (seated : Seated ch σ) (alone : ¬ ch.parties.reshare) (placement : s.placement = pl) (layout : s.prep.layout = pl.layout)
  (count : st.n = n) (few : n ≤ 32) (size : st.k = k) (params : ParamsAre s.params k) (key : KeyIs s.public.key st.pk)
  (file : FileIs s.key_file st.keyFile) (coins : CoinsIs s.coins st.coins) (chan : ChannelIs s.channel ch) (task : ch.task = none)
theorem At.len (a : At σ pl n k s ch st) : (alloc.vec.Vec.len s.channel.parties.signers).val = σ.signers.length ∧
    ch.parties.signers.length = (alloc.vec.Vec.len s.channel.parties.signers).val := by
  have := (PartiesAre.mk a.chan.parties a.chan.fine).signers
  rw [← a.seated.old.2.2.1]; simp [this]
theorem plain_fields (B : Box I pl.layout En σ) (e) : ∀ f ∈ En.fields e σ.signers.length, f.route ≠ .handed := fun f hf => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  have := ((B.shape e).2 i f hi).2.2
  split_ifs at this
  · rw [this.1]; nofun
  · rcases this with h | h <;> rw [h] <;> nofun
variable (w : Wide)
include w
theorem batch_open (a : At σ pl n k s ch st) (B : Box I pl.layout En σ) {s' : batch.Batch E}
    (hs : s'.prep.layout = pl.layout ∧ s'.channel = s.channel) {i : Usize} {before e} {d : alloc.vec.Vec _} {x}
    (hi : i.val = 1 ∧ before = [commitments 3 .signers .signers] ∧ e = .upload ∨
      i.val = 2 ∧ before = [tossing' 1 .signers .signers] ∧ e = .jointKey ∨ i.val = 3 ∧ before = [] ∧ e = .multiply)
    (hd : owned d.val = x) (hx : if ch.party then Lengths x (before ++ En.fields e σ.signers.length) else x = []) :
    batch.Batch.opening I s' i d ⦃ R => RoundIs R ch (Batching.opening En ch e before x) ∧
      (Batching.opening En ch e before x).fields = before ++ En.fields e σ.signers.length ⦄ := by
  have old := a.seated.old
  unfold batch.Batch.opening prep.Prep.impl.layout Batching.opening
  simp only [bind_tc_ok, hs.1, hs.2, old.2.2.1]
  refine spec_bind (batch_opening_spec w a.chan.fine B a.len) fun v hv => spec_mono (first_round w ?_ hd ?_ fun p => ?_) fun R h => ⟨h, rfl⟩
  · rw [a.len.1] at hv; rcases hi with ⟨e1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩ <;> simp only [e1] at hv <;> exact hv
  · split_ifs at hx
    · simpa using (congrArg List.length hx).le
    · simp [hx]
  · rw [if_pos p] at hx
    refine sized_of old.1 hx fun f hf => (List.mem_append.1 hf).elim (fun h => ?_) (plain_fields B e f)
    rcases hi with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp_all [commitments, tossing', plain]
variable (hrun : BatchRuns pl B n k run) (ready : ch.party → B.Ready r) (a : At σ pl n k s ch st)
  (early : ch.party → Below P s.mod_p.val (authValues st.sh) ∧ Below q s.mod_q.val st.sq) (none' : s.lifted.val = [])
abbrev Gone (B : Box I pl.layout En σ) (n k) (s : batch.Batch E) (ch : Chan) := Went (·.channel) (BatchIs pl B n k) ch s.channel
include a early none'
section
include hrun ready
theorem upload_went (hp : PrepIs B ch 0 s.prep st.prep) (hb : Began pl.layout s.prep.program none) (new : st.prep.listed = none)
    (hs : ch.party → st.coins.st ≠ none) (ph : st.phase = .nonces) :
    batch.Batch.upload I s r ⦃ x => Gone B n k s ch x (st.next calls En run ch l) ⦄ := by
  unfold batch.Batch.upload Batching.next
  simp only [ph, a.chan.party]
  split
  · rename_i p
    refine spec_bind (derive_spec a.coins (hs p) _) fun c ⟨C, e, hC, _⟩ => ?_
    rw [a.chan.sid] at e
    refine spec_bind (prep_upload w B a.chan a.seated hC (ready p) p hrun.1 (by rw [hrun.2.1]; decide) hp new) fun ⟨y, p'⟩ hy => ?_
    simp only [e, ok_bind, hrun.2.1] at hy ⊢
    rcases y with y | y <;> rcases e' : st.prep.upload calls En ch C 3 with z | ⟨z, d⟩ <;> simp only [e', Ends] at hy <;>
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · refine spec_bind (batch_open w a B (by exact ⟨hy.2.1.1, rfl⟩) (.inl ⟨by rfl, rfl, rfl⟩) hy.1
        (by rw [if_pos p]; exact hy.2.2.2)) fun R hR => (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, a.placement, hy.2.1.1, a.count, a.few,
          a.size, a.params, a.key, a.file, hC, a.task, rfl, early, none', hy.2.1, hy.2.2.1, hR.2⟩, rfl⟩
    · exact (spec_ok _).2 hy
  · rename_i p
    refine spec_bind (batch_open w a B (by exact ⟨a.layout, rfl⟩) (.inl ⟨by rfl, rfl, rfl⟩) rfl (by rw [if_neg p]; rfl)) fun R hR =>
      (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, a.placement, a.layout, a.count, a.few, a.size, a.params, a.key, a.file, a.coins, a.task,
        rfl, early, none', ?_, by rwa [begun, if_neg p], hR.2⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, -, h6, -⟩ := hp
    exact ⟨h1, h2, h3, h4, h5, by omega, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩
omit ready in
theorem key_went (hp : PrepIs B ch 1 s.prep st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep)) (ph : st.phase = .upload)
    (hl : Heard ch (commitments 3 .signers .signers :: En.fields .upload σ.signers.length) L l) :
    batch.Batch.key I s L ⦃ x => Gone B n k s ch x (st.next calls En run ch l) ⦄ := by
  unfold batch.Batch.key Batching.next
  simp only [ph, a.chan.party]
  obtain ⟨h1, h2, h3, h4, h5, -, h6, h7⟩ := hp
  refine spec_bind (tosses_keep w h2 hl (i := 0#usize) (by rw [hrun.2.1]; rfl) fun _ => .inl a.seated.old.1) fun t ht => ?_
  have hp' : PrepIs B ch 1 { s.prep with tosses := t } { st.prep with listed := some (l, 0) } := ⟨h1, ht, h3, h4, h5, by omega, h6, h7⟩
  split
  · rename_i p
    refine spec_bind (prep_key w B a.chan a.seated a.coins hl (i := 1#usize) p hp' nofun (by rw [hrun.2.1]; decide) List.prefix_rfl)
      fun ⟨y, p'⟩ hy => ?_
    rw [show (1#usize).val = 1 from rfl] at hy
    rcases y with y | y <;> rcases e' : Prep.key calls En ch st.coins { st.prep with listed := some (l, 0) } l 1 with z | ⟨z, d⟩ <;>
      simp only [e', Ends] at hy <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · refine spec_bind (batch_open w a B (by exact ⟨hy.2.1.1, rfl⟩) (.inr (.inl ⟨by rfl, rfl, rfl⟩)) hy.1
        (by rw [if_pos p]; exact hy.2.2.2.2.2)) fun R hR => (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, a.placement, hy.2.1.1, a.count,
          a.few, a.size, a.params, a.key, a.file, a.coins, a.task, rfl, early, none', hy.2.1, ?_, ?_, hR.2⟩, rfl⟩
      · show ∀ x ∈ z.listed, _
        rw [hy.2.2.2.2.1]; rintro _ ⟨⟩ f hf; rw [hl.2.2] at hf; cases hf; rfl
      · simpa only [hy.2.2.1, begun, hy.2.2.2.1] using hb
    · exact (spec_ok _).2 hy
  · rename_i p
    refine spec_bind (batch_open w a B (by exact ⟨h1, rfl⟩) (.inr (.inl ⟨by rfl, rfl, rfl⟩)) rfl (by rw [if_neg p]; rfl))
      fun R hR => (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, a.placement, h1, a.count, a.few, a.size, a.params, a.key, a.file, a.coins,
        a.task, rfl, early, none', ⟨h1, ht, h3, h4, h5, fun _ => nofun, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, ?_, hb, hR.2⟩, rfl⟩
    rintro _ ⟨⟩ f hf; rw [hl.2.2] at hf; cases hf; rfl
theorem multiply_went (hp : PrepIs B ch 2 s.prep st.prep) (ours : Ours st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep))
    (ph : st.phase = .key) (hl : Heard ch (tossing' 1 .signers .signers :: En.fields .jointKey σ.signers.length) L l) :
    batch.Batch.multiply I s r L ⦃ x => Gone B n k s ch x (st.next calls En run ch l) ⦄ := by
  unfold batch.Batch.multiply Batching.next
  simp only [ph, a.chan.party]
  split
  · rename_i p
    refine spec_bind (prep_multiply w B a.chan a.seated a.coins hl (ready p) p hp (by rw [hrun.2.1]; decide) ours rfl
      ⟨trivial, nofun, rfl⟩ List.prefix_rfl) fun ⟨y, p'⟩ hy => ?_
    rcases y with y | y <;> rcases e' : Prep.multiply calls En ch st.coins st.prep l with z | ⟨z, d⟩ <;>
      simp only [e', Ends] at hy <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · refine spec_bind (batch_open w a B (by exact ⟨hy.2.1.1, rfl⟩) (.inr (.inr ⟨by rfl, rfl, rfl⟩)) hy.1
        (by rw [if_pos p]; exact hy.2.2.2.2.2.2)) fun R hR => (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, a.placement, hy.2.1.1, a.count,
          a.few, a.size, a.params, a.key, a.file, a.coins, a.task, rfl, early, none', hy.2.1, ?_, ?_, hR.2⟩, rfl⟩
      · unfold Ours; rwa [hy.2.2.2.2.1]
      · simpa only [hy.2.2.1, begun, hy.2.2.2.1] using hb
    · exact (spec_ok _).2 hy
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
    exact spec_bind (batch_open w a B (by exact ⟨h1, rfl⟩) (.inr (.inr ⟨by rfl, rfl, rfl⟩)) rfl (by rw [if_neg p]; rfl)) fun R hR =>
      (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, a.placement, h1, a.count, a.few, a.size, a.params, a.key, a.file, a.coins, a.task, rfl,
        early, none', ⟨h1, h2, h3, h4, h5, fun _ => h6 le_rfl, fun _ => h7 (.inr p), by rw [if_neg p]; trivial⟩, ours, hb, hR.2⟩, rfl⟩
end

/-! ## Loading -/
omit w a early none' X in
theorem rows_moved {me : Fetched} {p first k pk d dw a x} (h : RowsAre (settingOf me p first k pk d dw a) (me.pub a) x) (pads dithers)
    (p' pk' d' dw') : RowsAre (settingOf { me with pads := pads, dithers := dithers } p' first k pk' d' dw' a) (me.pub a) x :=
  ⟨h.1, h.2, h.3, h.4, h.5⟩
omit w a early none' X in
theorem slot_lt (a : Slot) : slotNo a < 32 := by have := a.1.isLt; have := a.2.isLt; unfold slotNo; omega
omit w a early none' in
theorem len_1536 : moulin_core.fips.LEN_K = ok 1536#usize := size_ok KeyEnd.len_spec
omit w a early none' in
theorem nonce_val : batch.NONCE = ok 2816#usize := size_ok (by
  unfold batch.NONCE; rw [len_1280, len_1536]; simp only [bind_tc_ok]; exact spec_mono (Usize.add_spec (by scalar_tac)) fun _ h => h)
omit w early none' in
theorem lift_spec {me : Fetched} {first a' dk} {i : Usize} (hi : i.val = slotNo a') {rows} {s' : batch.Batch E}
    (hs : s'.coins = s.coins ∧ s'.channel = s.channel ∧ s'.params = s.params ∧ s'.public = s.public) (hk : st.coins.key .dither = some dk)
    (hr : RowsAre (settingOf me true first k st.pk 0 0 a') (me.pub a') rows) {z : Slice U64}
    (hz : Below P z.val (Fin.append (me.pads.1 a').1 (me.pads.1 a').2))
    (hd : me.dithers a' = (fun i : Fin _ => wideDraw k.row.d₁ (fun j => calls.prf dk (purpose "draw")
      [ascii "dither", le 2 (4 * (2 * slotNo a') + j), ch.dg]) i, fun i : Fin _ => wideDraw k.row.d₂ (fun j => calls.prf dk (purpose "draw")
      [ascii "dither", le 2 (4 * (2 * slotNo a' + 1) + j), ch.dg]) i)) {v : alloc.vec.Vec U64} (hv : v.val.length ≤ 2 ^ 20)
    (hl : s'.lifted.val.length ≤ 32) : batch.Batch.lift_attempt I s' i rows z v ⦃ x => x.1 = .Ok () ∧ ∃ y u : alloc.vec.Vec _,
      x.2.1 = { s' with lifted := u } ∧ u.val = s'.lifted.val ++ [y] ∧ Below q y.val (me.lifted first k a').1 ∧ ∃ t : List U64,
        x.2.2.val = v.val ++ t ∧ Below P t (packed st.pk.A (me.lifted first k a') - (me.batch.2.2 a').2.2) ⦄ := by
  have := slot_lt a'; have := usize_big
  unfold batch.Batch.lift_attempt
  simp only [Std.lift, bind_tc_ok, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, len_1280, len_1536]
  refine spec_bind (U16.mul_spec (by scalar_tac)) fun m hm => ?_
  have hm : m.val = 2 * slotNo a' := by scalar_tac
  refine spec_bind (dither_spec a.coins (by omega) _) fun x hx => ?_
  rw [hk] at hx
  rcases x with x | x <;> simp only [Ends, due] at hx
  obtain ⟨⟨g, e, h1⟩, -⟩ := dither_sample a.params hx
  simp only [asks, bind_tc_ok, e]
  refine spec_bind h1 fun d₁ k1 => spec_bind (U16.add_spec (by scalar_tac)) fun m' hm' => ?_
  have hm' : m'.val = 2 * slotNo a' + 1 := by scalar_tac
  refine spec_bind (dither_spec a.coins (by omega) _) fun x' hx' => ?_
  rw [hk] at hx'
  rcases x' with x' | x' <;> simp only [Ends, due] at hx'
  obtain ⟨-, g', e', h2⟩ := dither_sample a.params hx'
  simp only [asks, bind_tc_ok, e']
  refine spec_bind h2 fun d₂ k2 => ?_
  simp only [hm, hm', a.chan.dg] at k1 k2
  simp only [moulin_core.fips.PublicKey.impl.matrix, secret_deref, bind_tc_ok]
  refine spec_bind ((lifting me true first k st.pk 0 0 a' _ a.params).1 _ rows z _ _ a.key.1 hr hz (by rw [hd]; simpa using k1.1)
    (by rw [hd]; simpa using k2.1) (by rw [hd]; exact k1.2) (by rw [hd]; exact k2.2)) fun ⟨y, t⟩ ⟨k3, k4⟩ => ?_
  have := k4.length
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  exact spec_bind (extend_spec' _ (fun _ => rfl) v _ (by simp at this ⊢; omega)) fun v' k5 =>
    spec_bind (alloc.vec.Vec.push_spec _ y (by omega)) fun u k6 => (spec_ok _).2 ⟨rfl, y, u, rfl, k6, k3, _, by simpa using k5, k4⟩
omit w a early none' X in
theorem below_of {ty m n} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Holding l (List.ofFn x)) : Below m l x := by
  simpa [Holding, Below, List.map_ofFn, Function.comp_def] using h
omit w a early none' X in
theorem pad_ofFn (O s i) {m n} (x : Fin n → ZMod m) : ch.pad O s i (List.ofFn x) = List.ofFn (x + ch.zero O s i m n) := by
  refine List.ext_getElem (by simp [Chan.pad]) fun j h1 h2 => ?_
  simp only [Chan.pad, List.getElem_ofFn, Pi.add_apply, Fin.getElem_fin]
  congr 1
  have : ∀ a b (e : a = b) (h : j < a) (h' : j < b), ch.zero O s i m a ⟨j, h⟩ = ch.zero O s i m b ⟨j, h'⟩ := by rintro a b rfl _ _; rfl
  exact this _ _ List.length_ofFn _ _
omit w a early none' X in
theorem chunk_split (x : List Fp) (j : ℕ) : chunk 2816 x j =
    Fin.append (chunk 1280 (x.drop (2816 * j)) 0) (chunk 1536 ((x.drop (2816 * j)).drop 1280) 0) := by
  funext i
  refine Fin.addCases (m := 1280) (n := 1536) (fun i => ?_) (fun i => ?_) i <;>
    simp [chunk, List.getD_eq_getElem?_getD, List.getElem?_drop, add_assoc]
omit w a early none' in
theorem slice_turn {z : alloc.vec.Vec U64} {v : alloc.vec.Vec (Usize × online.AttemptRows)} {i : Usize} (hi : i.val < v.val.length)
    (few : v.val.length ≤ 32) (hz : z.val.length = 2816 * v.val.length) {β} {f : Slice U64 → Usize → online.AttemptRows → Result β} {Q}
    (h : ∀ y : Slice U64, y.val = z.val.slice (2816 * i.val) (2816 * i.val + 2816) → f y v.val[i.val].1 v.val[i.val].2 ⦃ Q ⦄) :
    (do let a ← 2816#usize * i; let b ← i + 1#usize; let c ← 2816#usize * b
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) z ⟨a, c⟩
        let (j, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × online.AttemptRows)) v i
        let (_, r) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × online.AttemptRows)) v i
        f y j r) ⦃ Q ⦄ := by
  have := usize_big
  simp only [alloc.vec.Vec.index_slice_index]
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨y, hy⟩
  refine spec_bind (alloc.vec.Vec.index_usize_spec v i hi) fun ⟨j, _⟩ e => spec_bind (alloc.vec.Vec.index_usize_spec v i hi) fun ⟨_, r⟩ e' => ?_
  have := h y (by rw [hy, ha, hc, hb]; rfl)
  rwa [show v.val[i.val].1 = j by rw [← e], show v.val[i.val].2 = r by rw [← e']] at this
omit w early none' in
theorem loop_gone (hk : st.coins.key .dither = none) {v : alloc.vec.Vec (Usize × online.AttemptRows)} (few : v.val.length ≤ 32)
    (pos : 0 < v.val.length) (small : ∀ x ∈ v.val, x.1.val < 32) {z : alloc.vec.Vec U64} (hz : z.val.length = 2816 * v.val.length)
    {s' : batch.Batch E} (hs : s'.coins = s.coins) (u) : batch.Batch.loading_loop I ⟨0#usize, alloc.vec.Vec.len v⟩ s' v u z true ⦃ t =>
      t.1.coins = s.coins ∧ t.2.2 = false ⦄ := by
  unfold batch.Batch.loading_loop
  refine index_loop _ (fun i (t : batch.Batch E × alloc.vec.Vec U64 × Bool) => t.1.coins = s.coins ∧ t.2.2 = decide (i = 0))
    _ _ _ _ (by simp) ⟨hs, rfl⟩ ?_ ?_
  · rintro i it it' ⟨s', v', d⟩ hi e ⟨h1, -⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [batch.Batch.loading_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, nonce_val,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine slice_turn hi few hz fun zz _ => ?_
    have := small _ (List.getElem_mem hi)
    unfold batch.Batch.lift_attempt
    simp only [Std.lift, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (U16.mul_spec (by scalar_tac)) fun m hm => spec_bind (dither_spec (h1 ▸ a.coins) (by scalar_tac) _) fun o ho => ?_
    rw [hk] at ho
    rcases o with o | o <;> simp only [Ends, due] at ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.is_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by simp⟩
  · rintro it it' ⟨s', v', d⟩ e ⟨h1, h2⟩
    simp only [batch.Batch.loading_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans (decide_eq_false (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega))⟩
/-- The masked commitment of an attempt. -/
def hidden (me : Fetched) (first : Bool) (k : Size) (A : Mat) (a : Slot) : List Fp :=
  List.ofFn (packed A (me.lifted first k a) - (me.batch.2.2 a).2.2)
omit w early none' in
theorem loop_live {me : Fetched} {first dk} {live : List Slot} (hk : live ≠ [] → st.coins.key .dither = some dk)
    {v : alloc.vec.Vec (Usize × online.AttemptRows)} (few : live.length ≤ 32) (hv : List.Forall₂ (fun z a => z.1.val = slotNo a ∧
      RowsAre (settingOf me true first k st.pk 0 0 a) (me.pub a) z.2) v.val live) {z : alloc.vec.Vec U64} {zs}
    (hz : Holding z.val zs) (lz : zs.length = 2816 * live.length)
    (pads : ∀ i (h : i < live.length), Fin.append (me.pads.1 live[i]).1 (me.pads.1 live[i]).2 = chunk 2816 zs i)
    (hd : ∀ a', me.dithers a' = (fun i : Fin _ => wideDraw k.row.d₁ (fun j => calls.prf dk (purpose "draw")
      [ascii "dither", le 2 (4 * (2 * slotNo a') + j), ch.dg]) i, fun i : Fin _ => wideDraw k.row.d₂ (fun j => calls.prf dk (purpose "draw")
      [ascii "dither", le 2 (4 * (2 * slotNo a' + 1) + j), ch.dg]) i)) {s' : batch.Batch E}
    (hs : s'.coins = s.coins ∧ s'.channel = s.channel ∧ s'.params = s.params ∧ s'.public = s.public) (new : s'.lifted.val = [])
    {u : alloc.vec.Vec U64} {x} (hu : Holding u.val x) (lx : x.length ≤ 5895) :
    batch.Batch.loading_loop I ⟨0#usize, alloc.vec.Vec.len v⟩ s' v u z true ⦃ t => t.2.2 = true ∧
      Holding t.2.1.val (x ++ live.flatMap (hidden me first k st.pk.A)) ∧ ∃ u, t.1 = { s' with lifted := u } ∧
        List.Forall₂ (fun (y : alloc.vec.Vec U32) a => Below q y.val (me.lifted first k a).1) u.val live ⦄ := by
  have len := hv.length_eq; have lz' := hz.length
  unfold batch.Batch.loading_loop
  refine index_loop _ (fun i (t : batch.Batch E × alloc.vec.Vec U64 × Bool) => t.2.2 = true ∧
      Holding t.2.1.val (x ++ (live.take i).flatMap (hidden me first k st.pk.A)) ∧ ∃ u, t.1 = { s' with lifted := u } ∧
        List.Forall₂ (fun (y : alloc.vec.Vec U32) a => Below q y.val (me.lifted first k a).1) u.val (live.take i))
      _ _ _ _ (by simp) ⟨rfl, by simpa using hu, s'.lifted, rfl, new ▸ .nil⟩ ?_ ?_
  · rintro i it it' ⟨s'', v', d⟩ hi e ⟨h1, h2, u, h3, h4⟩
    have hi : i.val < v.val.length := by simpa using hi
    have hi' : i.val < live.length := by omega
    dsimp only at h1 h2 h3; subst h1 h3
    simp only [batch.Batch.loading_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, nonce_val,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine slice_turn hi (by omega) (by omega) fun zz hzz => ?_
    have at' := hv.get hi hi'
    simp only [List.get_eq_getElem] at at'
    have lv := h2.length; have lu := h4.length_eq
    have := length_flatMap_le (l := live.take i) (g := hidden me first k st.pk.A) (c := 768) fun _ _ => List.length_ofFn.le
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
    simp only [batch.Batch.loading_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [len])] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit w a early none' in
theorem BatchKeeps.few {r y x} (h : BatchKeeps n k r y x) : x.2.Nodup ∧ x.2.length ≤ 32 ∧ y.attempts.val.length = x.2.length :=
  have nd : x.2.Nodup := ((List.isChain_iff_pairwise.1 h.2.1).imp ne_of_lt).of_map slotNo fun _ _ h e => h (e ▸ rfl)
  ⟨nd, by simpa using nd.length_le_card, (h.2.2.2 ⟨0, 0, 0⟩).length_eq⟩
theorem loading_spec (p : ch.party) {y x} (hy : BatchKeeps n k (roleOf ch) y x) : batch.Batch.loading I s y ⦃ r =>
    Ends (fun v me => ∃ c a b u, r.2 = { s with coins := c, mod_p := a, mod_q := b, lifted := u } ∧ CoinsIs c (st.coins.erase .dither) ∧
      Below q b.val (ch.parties.weight Fq ch.place • st.sq + me.pads.2) ∧
      List.Forall₂ (fun (y : alloc.vec.Vec U32) a => Below q y.val (me.lifted (roleOf ch).2 k a).1) u.val x.2 ∧
      (∃ pads dithers, me = { x.1 with pads := pads, dithers := dithers }) ∧
      bytes v.val = packMod (ch.pad calls "load" [ch.dg, ch.parties.lw calls] (List.ofFn (authValues
        (ch.parties.weight Fp ch.place • st.sh - me.batch.1)) ++ x.2.flatMap (hidden me (roleOf ch).2 k st.pk.A)))) r.1
      (st.loadedShares calls ch x) ⦄ := by
  have big := usize_big; have old := a.seated.old
  obtain ⟨nd, cnt, len⟩ := hy.few
  obtain ⟨k1, k2, k3, k4⟩ := hy
  replace k4 := k4 st.pk
  have hj : s.channel.place.val < ch.parties.signers.length := a.chan.place ▸ old.2.1
  unfold batch.Batch.loading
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
  unfold Batching.loadedShares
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
  simp only [hdk, ok_bind, a.size]
  generalize hme : ({ x.1 with pads := _, dithers := _ } : Fetched) = me
  have h1 : Holding v1.val (List.ofFn (authValues (ch.parties.weight Fp ch.place • st.sh - me.batch.1))) := by
    rw [hv1, ← hme, with_capacity_val, List.nil_append, show (alloc.vec.Vec.deref v).val = v.val by simp]; exact Holding.of hv
  refine spec_bind (loop_live a (me := me) (first := (roleOf ch).2) hk cnt (k4.imp fun _ _ h => ⟨h.1, hme ▸ rows_moved h.2 _ _ _ _ _ _⟩) hz'
    List.length_ofFn (fun i h => by rw [← hme, chunk_split]; simp only [nd.idxOf_getElem]) (fun _ => by rw [← hme])
    (s' := { s with mod_p := alloc.vec.Vec.new _, mod_q := ⟨ks'⟩ }) ⟨rfl, rfl, rfl, rfl⟩ none' h1 List.length_ofFn.le)
    fun ⟨s', v', d⟩ ⟨h1, h2, u, h3, h4⟩ => ?_
  dsimp only at h1 h2 h3; subst h1 h3
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (erase_spec a.coins _) fun c hc => ?_
  simp only [check_eq, asks, bind_tc_ok, if_true]
  have := length_flatMap_le (l := x.2) (g := hidden me (roleOf ch).2 k st.pk.A) (c := 768) fun _ _ => List.length_ofFn.le
  refine spec_bind (pad_loading_spec w a.chan h2 (by rw [List.length_append, List.length_ofFn]; omega) old.2.2.2) fun v3 h3 => ?_
  unfold Wide at w
  refine spec_bind (write_values_p (by rw [show (alloc.vec.Vec.deref ⟨v3⟩).val = v3.val by simp]; exact h3) (by rw [Chan.pad, List.length_ofFn, List.length_append, List.length_ofFn]; omega))
    fun v4 h5 => (spec_ok _).2 ⟨c, _, _, u, rfl, hc, ?_, h4, ⟨_, _, hme.symm⟩, h5⟩
  rw [← hme]; exact below_of hks'
omit w a early none' X in
theorem first_load (x : BatchShare) (h v) : x.first h v .load = h - x.1 := by simp [BatchShare.first, Field.of]
omit w a early none' X in
theorem first_dw (x : BatchShare) (h v a) : x.first h v .dw a = v a - (x.2.2 a).2.2 := by simp [BatchShare.first, Field.of]
omit w a early none' X in
theorem packMod_length {v : List Fp} : (packMod v).length = len [.mod P v.length] := by simp [packMod, Form.len, Form.mod]
theorem load_went {x} (hy : ∃ y ∈ s.kept, BatchKeeps n k (roleOf ch) y x) :
    batch.Batch.load I s ⦃ r => Gone B n k s ch r (st.load calls ch x) ⦄ := by
  obtain ⟨y, e, hy⟩ := hy
  obtain ⟨-, cnt, len⟩ := hy.few
  have big := usize_big
  have field {β} {f : wire.Field → Result β} {Q} (h : ∀ g, FieldsAre [g] ch.parties [.values (5895 + 768 * x.2.length)] → f g ⦃ Q ⦄) :
      (do let a ← 768#usize * alloc.vec.Vec.len y.attempts; let b ← 5895#usize + a; let g ← wire.Field.values b; f g) ⦃ Q ⦄ :=
    spec_bind (Usize.mul_spec (by simp; omega)) fun a ha => spec_bind (Usize.add_spec (by scalar_tac)) fun b hb =>
      spec_bind (values_spec b) fun g hg => h g (one_field (by rwa [show b.val = 5895 + 768 * x.2.length by scalar_tac] at hg) (by omega))
  unfold batch.Batch.load Batching.load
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
      fun _ => sized_of a.seated.old.1 ?_ (by simp [Field.values])) fun R hR => (spec_ok _).2 ⟨?_, ⟨a.seated, a.alone, a.placement,
        a.layout, a.count, a.few, a.size, a.params, a.key, a.file, h1, a.task, rfl, ⟨y, rfl, hy.1, hy.2.1, hy.2.2.1, fun pk =>
          (hy.2.2.2 pk).imp fun _ _ h => ⟨h.1, rows_moved h.2 _ _ _ _ _ _⟩⟩, rfl, by rw [if_pos p]; exact ⟨h2, h3⟩⟩, rfl⟩
    · have : ∀ l : List Slot, (l.flatMap (hidden { x.1 with pads := pads, dithers := ds } (roleOf ch).2 k st.pk.A)).length = 768 * l.length :=
        fun l => by induction l with
          | nil => rfl
          | cons b l ih => rw [List.flatMap_cons, List.length_append, ih, hidden, List.length_ofFn, List.length_cons]; ring
      simp only [Lengths, List.map_cons, List.map_nil, h4, packMod_length, Chan.pad, List.length_ofFn, List.length_append, this, Field.values]
    · rw [h4, ef] at hR
      simp only [first_load, first_dw, a.size]
      exact hR
  · rename_i p
    refine field fun g hg => spec_bind (first_round w (x := []) (by simpa [alloc.slice.Slice.into_vec] using hg) rfl (by simp)
      fun h => absurd h p) fun R hR => (spec_ok _).2 ⟨hR, ⟨a.seated, a.alone, a.placement, a.layout, a.count, a.few, a.size, a.params,
        a.key, a.file, a.coins, a.task, rfl, ⟨y, rfl, hy⟩, rfl, by rw [if_neg p]; exact none'⟩, rfl⟩
include hrun ready
theorem final_went {x v} {i : Usize} (hy : ∃ y ∈ s.kept, BatchKeeps n k (roleOf ch) y x) (hl : Heard ch fs L l) (ours : Ours st.prep)
    (h : i.val = 0 ∧ PrepIs B ch 4 s.prep st.prep ∧ B.Weighed s.prep.program v ∨ ∃ j, i.val = j + 1 ∧ FinalIs B ch j v s.prep st.prep fs) :
    batch.Batch.final_check I s i r L ⦃ y => Gone B n k s ch y (st.final calls En ch l i.val x v) ⦄ := by
  have five : prep.CHECK_ROUNDS.val = 5 := by unfold prep.CHECK_ROUNDS; rfl
  unfold batch.Batch.final_check Batching.final
  split
  · rw [if_pos (by scalar_tac)]; exact load_went w a early none' hy
  rw [if_neg (by scalar_tac)]
  refine spec_bind (prep_final w B a.chan a.seated a.coins hl ready (by rw [hrun.2.1]) ours (h.imp_right fun ⟨j, e, h⟩ =>
    ⟨j, e, by have := h.1; scalar_tac, h⟩)) fun ⟨o, p, c⟩ ho => (spec_ok _).2 ?_
  rcases o with R | R <;> rcases e' : st.prep.finalCheck calls En ch st.coins l v i.val with z | ⟨p', c', R'⟩ <;> simp only [e', Ends] at ho
  · exact ⟨ho.1, ⟨a.seated, a.alone, a.placement, ho.2.2.1.2.1.1, a.count, a.few, a.size, a.params, a.key, a.file, ho.2.1, a.task,
      ⟨i, rfl, rfl⟩, early, none', ho.2.2.1, hy⟩, rfl⟩
  · exact ho
theorem run_went {t T} (ht : s.stages = some t) (hl : Heard ch fs L l) (ours : Ours st.prep) (hp : PrepIs B ch 4 s.prep st.prep)
    (h : Walks batch.program.BatchProgram.stage (fun s p x => B.Weighed p x.2 ∧
      batch.program.BatchProgram.keep s p ⦃ y => BatchKeeps n k (roleOf ch) y x.1 ⦄) T t s.prep.program) :
    batch.Batch.run_program I s r L ⦃ y => Gone B n k s ch y (st.proceed calls En ch l T) ⦄ := by
  unfold batch.Batch.run_program
  simp only [ht, asks, bind_tc_ok, Std.uncurry_apply_pair]
  rcases T with (e | ⟨x, v⟩) | ⟨x, next⟩ <;> refine spec_bind h fun ⟨o, t', p⟩ ho => ?_
  · obtain rfl : o = _ := ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · obtain ⟨e, h1, h2⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_false]
    exact spec_bind h2 fun y hy => final_went w hrun ready (s := { s with prep := { s.prep with program := p }, stages := none, kept := some y })
      { a with } early none' ⟨y, rfl, hy⟩ hl ours (.inl ⟨rfl, hp, h1⟩)
  · obtain ⟨e, h1, h2, h3⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    exact spec_bind (prep_opening w a.chan a.seated (p := { s.prep with program := p }) h2 h1).2 fun R hR => (spec_ok _).2
      ⟨hR, ⟨a.seated, a.alone, a.placement, a.layout, a.count, a.few, a.size, a.params, a.key, a.file, a.coins, a.task, rfl, early, none',
        hp, ours, _, rfl, h1, t', rfl, h3⟩, rfl⟩
theorem start_went (hp : PrepIs B ch 3 s.prep st.prep) (ours : Ours st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep))
    (ph : st.phase = .products) (hl : Heard ch (En.fields .multiply σ.signers.length) L l) :
    batch.Batch.start_program I s r L ⦃ x => Gone B n k s ch x (st.next calls En run ch l) ⦄ := by
  unfold batch.Batch.start_program Batching.next
  simp only [ph]
  refine spec_bind (prep_products w B a.chan a.seated (i := 0#usize) hp hl List.prefix_rfl (Q := fun s' p =>
    let mine := if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none
    batch.program.BatchProgram.new p pl s.params ⦃ r => match r.1 with
      | .Err a => run mine (l.values P 0) = .done (.error a)
      | .Ok s => Walks batch.program.BatchProgram.stage (fun s p x => B.Weighed p x.2 ∧ batch.program.BatchProgram.keep s p ⦃ y =>
          BatchKeeps n k (role mine) y x.1 ⦄) (run mine (l.values P 0)) s r.2 ⦄) fun s' y z e h =>
      hrun.2.2.2 _ _ _ y z _ a.params ?_ h) fun ⟨o, p⟩ ho => ?_
  · have : s'.fresh = st.prep.fresh := by
      unfold Prep.takeProducts at e
      split_ifs at e
      · rcases e1 : due st.prep.engine with _ | x <;> simp only [e1, ok_bind, err_bind, reduceCtorEq] at e
        rcases e2 : En.projected x l (0#usize).val with _ | x <;> simp only [e2, ok_bind, err_bind, reduceCtorEq] at e
        cases e; rfl
      · cases e; rfl
    unfold begun at hb; unfold started; split_ifs at hb ⊢ <;> simpa [this] using hb
  rw [show (0#usize).val = 0 from rfl] at ho
  rcases o with o | o <;> rcases e' : st.prep.takeProducts En ch l 0 with z | s' <;> simp only [e', Ends] at ho <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, a.placement]
  swap
  · exact (spec_ok _).2 ho
  refine spec_bind ho.2.1 fun ⟨o', p'⟩ h => ?_
  rcases o' with t | b <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair] <;> dsimp only at h
  · have er : role (if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none) = roleOf ch := by
      unfold role roleOf; split_ifs with p <;> simp [p]
    rw [er] at h
    exact run_went w hrun ready (s := { s with placement := pl, prep := { p with program := p' }, stages := some t })
      (st := { st with prep := { s' with products := [] }, phase := .products }) { a with placement := rfl, layout := ho.1.1 } early none' rfl hl
      (by unfold Ours at ours ⊢; rwa [← ho.2.2.2] at ours) ho.1 h
  · rw [h]; exact (spec_ok _).2 rfl
omit hrun ready early none'

/-! ## The loaded key -/
omit w a X in
theorem auth_of (v : List Fp) : authValues (authOf v) = chunk 5895 v 0 := by
  funext ⟨i, hi⟩
  obtain ⟨j, c, rfl⟩ : ∃ j, ∃ c : Fin 3, i = 3 * j + c := ⟨i / 3, ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩, (Nat.div_add_mod i 3).symm⟩
  have := c.isLt
  rcases lt_trichotomy j 982 with h | rfl | h
  · exact (auth_key _ h c _).trans (coords_group _ c _)
  · exact (auth_mac _ c _).trans (coords_group _ c _)
  · obtain ⟨j, rfl⟩ : ∃ i, j = 983 + i := ⟨j - 983, by omega⟩
    exact (congrArg _ (Fin.ext (by dsimp only; omega))).trans
      ((auth_tag (authOf v) (j := j) (by omega) c (by omega)).trans (coords_group _ c hi))
omit w a X in
theorem first_of {l : List U64} {v : List Fp} (h : Holding l v) {n} (hn : n ≤ l.length) : Below P (l.take n) (chunk n v 0) := by
  simpa [List.slice] using Holding.chunk h (n := n) (k := 0) (by simpa)
/-- The attempt with the returned sums at its place among those that are not void. -/
def itemOf (me : Fetched) (first : Bool) (k : Size) (A : Mat) (v : List Fp) (live : List Slot) (a : Slot) : Item :=
  ⟨chunk 768 (v.drop 5895) (live.idxOf a), liftVec k.lift₁ (me.pub a).1 0, me.attempt first k A a⟩
omit w in
theorem attempts_spec (hn : pl.attempts ⦃ a => a.val = n ⦄) {y x} (hy : BatchKeeps n k (roleOf ch) y x) {u : Slice U64} {v} (hu : Holding u.val v)
    (hv : v.length = 5895 + 768 * x.2.length) (lifted : if ch.party then List.Forall₂ (fun (y : alloc.vec.Vec U32) a =>
      Below q y.val (x.1.lifted (roleOf ch).2 k a).1) s.lifted.val x.2 else s.lifted.val = []) (d ks) :
    batch.Batch.attempts I s y.attempts u ⦃ r => (∃ z, r.2 = { s with lifted := z }) ∧ List.Forall₂ (Option.Rel fun b t =>
      AttemptIs (Fixed.setting ⟨ch.party, (roleOf ch).2, k, st.pk, d, ks⟩ t) b) r.1.val
      ((List.range n).map fun i => (x.2.find? (slotNo · = i)).map (itemOf x.1 (roleOf ch).2 k st.pk.A v x.2)) ⦄ := by
  obtain ⟨nd, cnt, len⟩ := hy.few
  obtain ⟨-, k2, k3, k4⟩ := hy
  replace k4 := k4 st.pk
  have big := usize_big; have few := a.few; have lu := hu.length
  let R (b : online.Attempt) (t : Item) := AttemptIs (Fixed.setting ⟨ch.party, (roleOf ch).2, k, st.pk, d, ks⟩ t) b
  let g (j i : ℕ) := ((x.2.drop j).find? (slotNo · = i)).map (itemOf x.1 (roleOf ch).2 k st.pk.A v x.2)
  unfold batch.Batch.attempts batch.Batch.attempts_loop0 batch.Batch.attempts_loop1
  rw [a.placement]
  refine spec_bind hn fun m hm => spec_bind (index_loop _ (fun i (t : alloc.vec.Vec (Option online.Attempt)) => t.val = List.replicate i none)
    (fun t => t.val = List.replicate n none) _ _ _ (by simp) rfl (fun i it it' t hi e h => ?_) fun it it' t e h => ?_) fun t ht => ?_
  · simp only [batch.Batch.attempts_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (alloc.vec.Vec.push_spec t none (by simp [h]; omega)) fun t' h' =>
      (spec_ok _).2 ⟨_, rfl, by rw [h', h, List.replicate_succ']⟩
  · simp only [batch.Batch.attempts_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, hm ▸ h⟩
  refine spec_bind (loop.spec_decr_nat (fun z => z.1.val.length) (fun z => ∃ j ≤ x.2.length, z.1.val = y.attempts.val.take j ∧
    z.2.1.val = s.lifted.val.take j ∧ List.Forall₂ (Option.Rel R) z.2.2.val ((List.range n).map (g j)))
    (fun z => List.Forall₂ (Option.Rel R) z.2.val ((List.range n).map (g 0))) _ _ ?_ ⟨_, le_rfl, by simp [len], ?_, ?_⟩)
    fun ⟨z, t⟩ h => (spec_ok _).2 ⟨⟨z, rfl⟩, h⟩
  · rintro ⟨rows, z, t⟩ ⟨j, hj, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [batch.Batch.attempts_loop1.body, packed_val, with_macs, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.pop_spec Global rows) fun ⟨o, rows'⟩ ⟨e1, e2⟩ => ?_
    dsimp only at e1 e2
    rcases j with _ | j
    · rw [h1] at e1; subst e1; exact (spec_ok _).2 h3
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
    refine spec_bind (Pₘ := fun yy : alloc.vec.Vec U32 => ch.party → Below q yy.val (x.1.lifted (roleOf ch).2 k x.2[j]).1) ?_ fun yy hyy => ?_
    · dsimp only at e3
      split_ifs at lifted with p
      · have l := lifted.length_eq
        rw [h2, List.take_succ_eq_append_getElem (by omega), List.getLast?_concat] at e3; subst e3
        exact (spec_ok _).2 fun _ => lifted.get (by omega) hj
      · cases o' <;> exact (spec_ok _).2 fun h => absurd h p
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun i5 c5 => ?_
    have c5 : i5.val = 5895 + 768 * j + 768 := by scalar_tac
    clear k2 k4
    have lt := k3 _ (List.getElem_mem hj)
    clear k3
    step as ⟨sl, hsl⟩
    have hsl : Below P sl.val (chunk 768 (v.drop 5895) j) := by
      have : Holding (u.val.drop 5895) (v.drop 5895) := by simpa [Holding, nats, List.map_drop] using congrArg (List.drop 5895) hu
      have := this.chunk (n := 768) (k := j) (by simp; omega)
      rwa [hsl, c3, c5, List.slice, show 5895 + 768 * j + 768 - (5895 + 768 * j) = 768 * j + 768 - 768 * j by omega, ← List.drop_drop]
    refine spec_bind ((lifting x.1 ch.party (roleOf ch).2 k st.pk d _ x.2[j] _ a.params).2.1 own yy sl
      ⟨at'.2.1, at'.2.2, at'.2.3, at'.2.4, at'.2.5⟩ hyy hsl) fun b hb => ?_
    have lt' : number.val < t.val.length := by have := at'.1; rw [h3.length_eq]; simp at this ⊢; omega
    step as ⟨_, back, _, hback⟩
    refine ⟨⟨j, by omega, e2, ?_, ?_⟩, by rw [lr, h1, List.length_take]; omega⟩
    · rw [show z'.val = _ from e4, h2]
      rcases lt_or_ge j s.lifted.val.length with c | c
      · rw [List.take_succ_eq_append_getElem c, List.dropLast_concat]
      · split_ifs at lifted
        · have := lifted.length_eq; omega
        · simp [lifted]
    · rw [hback]
      refine List.forall₂_of_length_eq_of_get (by simpa using h3.length_eq) fun i c1 c2 => ?_
      have c3 : i < n := by simpa using c2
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
  · rw [ht]; exact List.forall₂_of_length_eq_of_get (by simp) fun i _ _ => by simp [g]
theorem check_went (hrun : BatchRuns pl B n k run) {x} (hy : ∃ y ∈ s.kept, BatchKeeps n k (roleOf ch) y x)
    (hl : Heard ch [.values (5895 + 768 * x.2.length)] L l) (own : if ch.party then
      Below q s.mod_q.val (ch.parties.weight Fq ch.place • st.sq + x.1.pads.2) ∧ List.Forall₂
        (fun (y : alloc.vec.Vec U32) a => Below q y.val (x.1.lifted (roleOf ch).2 k a).1) s.lifted.val x.2 else s.lifted.val = []) :
    batch.Batch.check_key I s L ⦃ r => Gone B n k s ch r (st.checkKey calls ch l x) ⦄ := by
  obtain ⟨y, e, hy⟩ := hy
  obtain ⟨-, cnt, -⟩ := hy.few
  unfold batch.Batch.check_key Batching.checkKey
  refine spec_bind (values_of w hl (i := 0#usize) rfl (fun _ => .inl a.seated.old.1) (by omega)) fun u ⟨hu, hv⟩ => ?_
  rw [show (0#usize).val = 0 from rfl] at hu hv
  have lu := hu.length
  have hu' : Holding (alloc.vec.Vec.deref u).val (l.values P 0) := by simpa using hu
  simp only [show s.kept = some y from e, asks, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine spec_bind (loads.2.2 _ _ _ _ _ (authOf (l.values P 0)) hy.1 (auth_of _ ▸ first_of hu' (by simp; omega))) fun o ho => ?_
  refine spec_bind (attempts_spec (s := { s with kept := none }) { a with } hrun.2.2.1 hy hu' hv (by split_ifs at own ⊢; exacts [own.2, own])
    (authOf (l.values P 0)).1 (ch.parties.weight Fq ch.place • st.sq + x.1.pads.2)) fun ⟨t, s'⟩ ⟨⟨z, e'⟩, ht⟩ => ?_
  obtain rfl : s' = _ := e'
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (check_commit w (a := "load-commit") (b := "load-open") (x := .LoadCommit) (y := .LoadOpen) (by rfl) rfl rfl (fun _ => ⟨nofun, nofun⟩) a.chan a.coins
    (first := (roleOf ch).2) (δ := [x.1.batch.check (authOf (l.values P 0))]) fun _ => ?_) fun r hr => ?_
  · simpa [alloc.slice.Slice.into_vec, BatchShare.check] using
      (shown _ _ _ o _ _ _ _ _ ho (by have := usize_big; omega)).2.2
  simp only [List.sum_singleton] at hr
  rcases r with ⟨m, R⟩ | r <;> rcases e' : Checking.start calls ch "load-commit" "load-open" (if ch.party then
    some (st.coins, x.1.batch.check (authOf (l.values P 0))) else none) with b | ⟨c, R'⟩ <;> simp only [e', Ends] at hr <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  swap
  · exact (spec_ok _).2 hr
  refine spec_bind (erase_spec a.coins _) fun c' hc => spec_bind ((lifting x.1 ch.party (roleOf ch).2 k st.pk (authOf (l.values P 0)).1 0 (0, 0)
    _ a.params).2.2 _ _ a.key ?_) fun ld hld => ?_
  · have := first_of hu' (n := 2944) (by simp; omega)
    convert this using 1
    funext i
    have h := congrFun (auth_of (l.values P 0)) ⟨i, by omega⟩
    rw [authValues, append_low _ _ (by omega), append_low _ _ (by omega)] at h
    exact h
  simp only [secret_deref, secret_new, bind_tc_ok]
  refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun ks hks => spec_bind (kept_spec a.chan) fun c'' hc'' =>
    spec_bind (to_vec_spec _) fun kf hkf => (spec_ok _).2 ⟨hr.2.1, ⟨a.seated, a.alone, a.placement, a.layout, a.count, a.few, a.size,
      a.params, a.key, a.file, hc, a.task, rfl, hr.1, ⟨_, rfl, hc'', a.chan.fine.2.2 a.alone, rfl, fun _ => ?_, fun p => ?_, ?_, ?_, ?_⟩,
      rfl, hr.2.2.2⟩, rfl⟩
  · rw [a.size]; exact { hld with }
  · rw [if_pos p] at own; simpa [hks] using own.1
  · rw [a.size, a.count]; exact ht
  · simpa [a.count] using a.few
  · exact ⟨by simpa [hkf] using a.file.1, a.file.2⟩
omit a w

/-! ## The session -/
theorem BatchIs.absorb (h : BatchIs pl B n k s ch st fs) (sid d) : BatchIs pl B n k s { ch with sid := sid, dg := d, task := none } st fs := by
  obtain ⟨n', k', pk, f, sh, sq, c, p, ph, rd⟩ := st
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  cases ph <;> first | exact ⟨rfl, h.2⟩ | exact h
include w in
theorem batch_meets (hrun : BatchRuns pl B n k run) (r) : Meets (·.channel) (fun s c => { s with channel := c })
    (fun s ch st fs => BatchIs pl B n k s ch st fs ∧ (ch.party → Stocks r pl.layout σ.crs σ.signers ∧ B.Ready r)) (batchCode I) calls
      (batching calls En run) r
    PreparedIs PreparedIs where
  lens _ := rfl
  get _ _ := rfl
  back _ := rfl
  served s ch st fs h hc hp := served_eq w hc hp h.1.1 h.1.2.2.2.1 (iff_of_true rfl (h.2 hp).1)
  keep s ch st fs c h := by
    obtain ⟨n', k', pk, f, sh, sq, c, p, ph, rd⟩ := st
    cases ph <;> exact ⟨h, h⟩
  first s ch st fs h t := by
    obtain ⟨n', k', pk, f, sh, sq, c, p, ph, rd⟩ := st
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, h⟩, -⟩ := h
    cases ph <;> first | exact (t h.1).elim | (rw [h.2.2.2.2.2.2.2]; nofun)
  hand s ch st g x h hc hp hx _ := by
    obtain ⟨n', k', pk, f, sh, sq, c, p, ph, rd⟩ := st
    obtain ⟨⟨h1, -, -, h4, -, -, -, -, -, -, -, h⟩, -⟩ := h
    have old := h1.old
    have e : (alloc.vec.Vec.len s.channel.parties.signers).val = ch.parties.signers.length := by
      simpa using (PartiesAre.mk hc.parties hc.fine).signers
    have := prep_hand_out w B (g := g) (m := alloc.vec.Vec.len s.channel.parties.signers) h4 (by rw [e, old.2.2.1]) (by omega) (e ▸ hc.fine.1) hx
      (by rw [e, hp]) fun f hf a b ef => ?_
    · rw [e] at this; exact this
    rw [e, old.2.2.1]
    have no (e) (he : e ≠ .multiply) : f ∉ En.fields e σ.signers.length := fun hf => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
      have := ((B.shape e).2 i f hi).2.2
      rw [if_neg (by simp [he]), ef] at this; simp at this
    have one {fs : List Field} (e : g.fields = fs) : f ∈ fs := e ▸ hf
    cases ph
    · have := one h.2.2.2.2.2.2.2; simp [nonces, plain] at this; subst this; cases ef
    · rcases List.mem_cons.1 (one h.2.2.2.2.2.2) with rfl | c
      exacts [(nomatch ef), absurd c (no _ nofun)]
    · rcases List.mem_cons.1 (one h.2.2.2.2.2.2.2) with rfl | c
      exacts [(nomatch ef), absurd c (no _ nofun)]
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (one h.2.2.2.2.2.2.2)
      have := ((B.shape _).2 i f hi).2.2
      rcases Nat.eq_zero_or_pos i with rfl | c
      · exact hi
      · rw [if_neg (by omega), ef] at this; simp at this
    · obtain ⟨_, e, -⟩ := h.2.2.2.2.2.2
      cases List.mem_singleton.1 (one e); cases ef
    · rename_i r _ _
      have := one h.2.2.2.2.1.2.2.2.2.2
      unfold Prep.checkFields at this
      split at this <;> first | exact absurd this (no _ nofun) | (cases List.mem_singleton.1 this; cases ef)
    · cases List.mem_singleton.1 (one h.2.2.2.1); cases ef
    · cases List.mem_singleton.1 (one h.2.2.2.2.2); cases ef
    · cases List.mem_singleton.1 (one h.2.2.2.2.2); cases ef
  step s ch st L l h hc hL hF := by
    obtain ⟨sid, d, e, -⟩ := absorb_eq calls ch l
    obtain ⟨h, lent⟩ := h
    replace h := h.absorb sid d
    have hl : Heard (ch.absorb calls l) l.fields L l := ⟨hL, e ▸ hF, rfl⟩
    have hp : (ch.absorb calls l).party = ch.party := by rw [e]
    have ht : (ch.absorb calls l).task = none := by rw [e]
    rw [← e] at h; rw [← hp] at lent ⊢
    generalize ch.absorb calls l = ch at *
    obtain ⟨n', k', pk, f, sh, sq, c, p, ph, rd⟩ := st
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h⟩ := h
    have a : At σ pl n k s ch ⟨n', k', pk, f, sh, sq, c, p, ph, rd⟩ := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hc, ht⟩
    have arm {s' : batch.Batch E} {f z} (e : s'.channel = s.channel) (h : f ⦃ x => Gone B n k s' ch x z ⦄) : f ⦃ x => Went (·.channel)
        (fun s ch st fs => BatchIs pl B n k s ch st fs ∧ (ch.party → Stocks r pl.layout σ.crs σ.signers ∧ B.Ready r)) ch s.channel x z ⦄ :=
      spec_mono h fun ⟨x, _⟩ h => by
        cases x <;> cases z <;> simp only [Went, Ends] at h ⊢
        exacts [⟨h.1, ⟨h.2.1, lent⟩, h.2.2.trans e⟩, h]
    show batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.step I s r L ⦃ _ ⦄
    unfold batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.step
    have ready : ch.party → B.Ready r := fun p => (lent p).2
    cases ph
    · obtain ⟨k1, k2, k3, k4, k5, k6, k7, -⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (upload_went w hrun ready a k2 k3 k4 k6 k5 k7 rfl))
    · obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (key_went w hrun a k2 k3 k4 k5 rfl (k6 ▸ hl)))
    · obtain ⟨-, k1, k2, k3, k4, k5, k6, k7⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (multiply_went w hrun ready a k2 k3 k4 k5 k6 rfl (k7 ▸ hl)))
    · obtain ⟨-, k1, k2, k3, k4, k5, k6, k7⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (start_went w hrun ready a k2 k3 k4 k5 k6 rfl (k7 ▸ hl)))
    · obtain ⟨-, k1, k2, k3, k4, k5, m, k6, k7, t, k8, k9⟩ := h
      rw [k1]
      refine spec_bind (values_of w (k6 ▸ hl) (i := 0#usize) rfl (fun _ => .inl h1.old.1) k7) fun v ⟨hv, hn⟩ => ?_
      exact spec_bind (k9 _ _ (by simpa using hv) hn) fun p' hp' => went_arm hc (arm rfl (run_went w hrun ready
        (s := { s with phase := .Program, prep := { s.prep with program := p' } }) { a with } k2 k3 k8 hl k5 k4 hp'))
    · obtain ⟨-, ⟨i, k1, rfl⟩, k2, k3, k4, k5⟩ := h
      rw [k1]
      refine spec_bind (Usize.add_spec (by have := k4.1; have := usize_big; simp; omega)) fun j hj => ?_
      have hj : j.val = i.val + 1 := by simpa using hj
      exact went_arm hc (arm rfl (by have := final_went w hrun ready a k2 k3 k5 hl k4.2.2.1 (.inr ⟨_, hj, k4⟩); rwa [hj] at this))
    · obtain ⟨-, k1, k2, k3, k4⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (check_went w a hrun k2 (k3 ▸ hl) k4))
    · obtain ⟨-, k1, k2, k3, k4, k5⟩ := h
      rw [k1]; simp only [Std.lift, bind_tc_ok]
      exact spec_bind (check_open w hc.fine k2 (k5 ▸ hl) (more := []) ⟨List.map_eq_nil_iff.2 (List.eq_nil_of_length_eq_zero (by simp)), by simp, by simp,
          fun f hf => absurd (List.length_pos_of_mem hf) (by simp)⟩
        (by simp) (by simp)) fun ⟨R, m⟩ hr => (spec_ok _).2 ⟨_, rfl, hc, rfl, hr.2,
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ht, rfl, hr.1, k3, k4, rfl⟩, lent⟩
    · obtain ⟨-, k1, k2, ⟨q, k3, k3'⟩, k4, k5⟩ := h
      rename_i c' l₀ b
      rw [k1]
      unfold batch.Batch.ready
      refine spec_bind (check_settle w hc (fun _ => h1.old.2.1) k2 (k5 ▸ hl)) fun ⟨o, m⟩ ho => ?_
      simp only [batching]
      rcases o with o | o <;> rcases e' : c'.settle calls ch.sid l₀ l with z | z <;> simp only [e', Ends] at ho <;>
        simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
      swap
      · exact (spec_ok _).2 (congrArg _ ho)
      refine spec_bind (kept_spec hc) fun c'' hc'' => ?_
      simp only [show s.prepared = some q from k3]
      refine (spec_ok _).2 ⟨_, rfl, hc, rfl, ?_⟩
      have : PreparedIs { q with channel := c'' } { b with ch := { ch with task := none, next := 1 } } :=
        { k3' with channel := hc'', alone := hc.fine.2.2 h2, party := k4.symm.trans k3'.party }
      simp only [Left, batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.party_result,
        batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared.coordinator_result, asks, bind_tc_ok,
        Std.uncurry_apply_pair]
      split_ifs <;> exact (spec_ok _).2 this

/-! ## The starts -/
theorem batch_size_spec (i : Usize) : task.batch_size i ⦃ b => b = true ↔ 0 < i.val ∧ i.val ≤ 32 ∧ i.val % 4 = 0 ⦄ := by
  have four : moulin_core.dist.ATTEMPTS = ok 4#usize := size_ok (by
    unfold moulin_core.dist.ATTEMPTS moulin_core.dist.BLOCK moulin_core.hadamard.ORDER; 
    have := usize_big
    refine spec_bind (Usize.mul_spec (by simp [global_simps]; omega)) fun b hb => spec_mono (Usize.div_spec b (by rw [coordinates]; decide)) fun x hx => ?_
    rw [hx, hb, coordinates]; simp [global_simps])
  have most : moulin_core.dist.MOST_ATTEMPTS.val = 32 := by unfold moulin_core.dist.MOST_ATTEMPTS; rfl
  unfold task.batch_size
  simp only [four, bind_tc_ok, Std.lift]
  refine spec_bind (Usize.sub_spec (by simp)) fun j hj => ?_
  have : (i &&& j).val = i.val % 4 := by rw [UScalar.val_and, show j.val = 2 ^ 2 - 1 by simpa using hj.1, Nat.and_two_pow_sub_one_eq_mod]
  split
  · split <;> exact (spec_ok _).2 (by scalar_tac)
  · exact (spec_ok _).2 (by scalar_tac)
include w
theorem admit_batch {c C g G} (hc : ComIs c C) (hg : GroupIs g G) (h0 : C.set = 0) {t : task.Task} (one : t.kind = .Batch → t.name ≠ none) :
    batch.admit c g t ⦃ r => Ends (fun p _ => ParamsAre p (sizeFor t.signers.val.length) ∧ t.kind = .Batch) r
      (check .Task ((jobOf t).Batches calls C G)) ⦄ := by
  have arr {N} (a b : Array U8 N) : a = b ↔ bytes a.val = bytes b.val := ⟨fun h => h ▸ rfl, fun h => (Array.eq_iff _ _).2 (bytes_inj.1 h)⟩
  unfold batch.admit
  refine spec_bind (Pₘ := fun b => b = true ↔ t.kind = .Batch) (by
    cases t.kind <;> simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, task.Kind.read_discriminant]) fun b hb => ?_
  refine spec_bind (Pₘ := fun x : share.GroupKey × Bool => x.1 = g ∧ (x.2 = true ↔ (jobOf t).kind = 2 ∧ (jobOf t).title = G.title ∧
    (jobOf t).committee = G.committee)) ?_ fun ⟨_, named⟩ ⟨e, hn⟩ => ?_
  · cases b
    · exact (spec_ok _).2 ⟨rfl, by cases e : t.kind <;> simp_all [jobOf]⟩
    obtain ⟨nm, e⟩ := Option.ne_none_iff_exists'.1 (one (hb.1 rfl))
    simp only [if_true, e, core.option.Option.Insts.CoreCmpPartialEqOption.eq, array_eq, bind_tc_ok, jobOf, hb.1 rfl, ← hg.1, ← hg.2.1]
    by_cases c : nm = g.name <;> simp [c, ← arr]
  obtain rfl : _ = g := e
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (com_quorum w hc _) fun b1 h1 => spec_bind (Pₘ := fun x : Bool => x = true ↔ C.Quorum (jobOf t).signers ∧
    0 < t.attempts.val ∧ t.attempts.val ≤ 32 ∧ t.attempts.val % 4 = 0) ?_ fun sized hs => ?_
  · cases b1
    · exact (spec_ok _).2 (by simpa [jobOf] using fun h => absurd (by simpa using h1.2 (by simpa using h)) id)
    have : C.Quorum (jobOf t).signers := by simpa [jobOf] using h1.1 rfl
    simp only [if_true, Std.lift, bind_tc_ok, this, true_and]
    exact spec_mono (batch_size_spec _) fun _ h => by simpa using h
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ (jobOf t).Batches calls C G) ?_ fun b2 h2 => ?_
  · unfold Job.Batches
    cases named
    · exact (spec_ok _).2 ⟨nofun, fun h => hn.2 ⟨h.1, h.2.1, h.2.2.1⟩⟩
    cases sized
    · exact (spec_ok _).2 ⟨nofun, fun h => hs.2 ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩⟩
    refine spec_bind (com_numbers w hc).2.2.2.2.1 fun d hd => ?_
    obtain ⟨a1, a2, a3⟩ := hn.1 rfl; obtain ⟨a4, a5, a6, a7⟩ := hs.1 rfl
    rw [array_eq]
    exact (spec_ok _).2 ⟨fun h => ⟨a1, a2, a3, a4, a5, a6, a7, by rw [← hg.1, ← hd, of_decide_eq_true h]⟩,
      fun h => decide_eq_true ((arr ..).2 (by rw [hg.1, hd]; exact h.2.2.2.2.2.2.2))⟩
  simp only [check_eq, check, bind_tc_ok, h2]
  split_ifs with c <;> simp only [asks, bind_tc_ok]
  · have q := c.2.2.2.1
    have : t.signers.val.length ≤ 128 := by simpa [jobOf, nats] using quorum_few hc.2 q
    refine spec_mono (com_params w hc h0 (by simpa using this)) fun r ⟨p, e, h, _⟩ => e ▸ ⟨by simpa using h, ?_⟩
    have := c.1; cases e : t.kind <;> simp_all [jobOf]
  · exact (spec_ok _).2 rfl
theorem batch_new (hrun : BatchRuns pl B n k run) (hn : Placed n pl) {c} {m : U8} (hm : m.val = n) {p g G} (hg : GroupIs g G) (o : U64) :
    batch.Batch.new I c m p g o ⦃ s => s.channel = c ∧ s.phase = .Nonces ∧ s.placement = pl ∧ s.params = p ∧ s.public = g ∧
      FileIs s.key_file (G.keyFile calls (le 8 o.val)) ∧ CoinsIs s.coins .empty ∧ PrepIs B ch 0 s.prep .start ∧
      Began pl.layout s.prep.program none ∧ s.lifted.val = [] ⦄ := by
  obtain ⟨m', e, hn⟩ := hn
  obtain rfl : m' = UScalar.cast .Usize m := by scalar_tac
  unfold batch.Batch.new
  simp only [Std.lift, bind_tc_ok, hn, placement.Placement.impl.layout, (group_facts w hg).1]
  refine spec_bind (prep_new w B (ch := ch) hrun.1) fun p hp => spec_bind ((group_facts w hg).2.2 o) fun f hf => spec_bind coins_none fun c hc => ?_
  simp only [secret_new, check.MacCheck.idle, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, rfl, ⟨hf, (file_length ..).le⟩, hc, hp.1, hp.2, rfl⟩
theorem batches : Batches := by
  intro E ε ω I En σ pl B n k run hrun
  refine ⟨fun c => ⟨fun a b => party_of ⟨a, b⟩ ((batch_meets w hrun c).party w answers),
    fun a => party_waits fun _ _ _ _ h hc hp => served_eq w hc hp h.1 h.2.2.2.1 (iff_of_false nofun a), coordinator_of ((batch_meets w hrun c).coordinator w answers)⟩,
    fun c id d s S y fresh hd hs h0 seat => ?_, fun c C g G S a hc hg h0 seat => ?_⟩
  · have big := usize_big
    refine erased ?_ _
    unfold batch.Batch.start Batching.party
    refine spec_bind (admit_spec w y) fun r hr => ?_
    rcases r with t | r <;> rcases e : Job.admit (bytes y.val) with z | j <;> simp only [e, Ends] at hr <;>
      simp only [asks, bind_tc_ok, secret_deref, secret_new, ok_bind, err_bind]
    swap
    · exact (spec_ok _).2 hr
    obtain ⟨rfl, formed, dm⟩ := hr
    have few : t.signers.val.length < 256 := by simpa [jobOf, nats] using formed.2.2.1
    refine spec_bind (coins_new _ _) fun co hco => spec_bind (admit_batch w hs.2.1 hs.1 h0 fun b n => ?_) fun r hr => ?_
    · have := formed.2.2.2.2.2; simp [jobOf, b, n] at this
    unfold check at hr ⊢
    by_cases good : (jobOf t).Batches calls S.com S.group <;> simp only [good, if_true, if_false] at hr ⊢ <;> rcases r with p | r <;>
      simp only [Ends] at hr <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
    swap
    · exact (spec_ok _).2 hr
    have q := good.2.2.2.1
    refine spec_bind (task_place w few ((List.isChain_iff_pairwise.1 q.2.1).imp ne_of_lt) _) fun r h1 => ?_
    rw [hs.2.2.1] at h1
    rcases r with i | r <;> rcases e1 : (jobOf t).place S.index with z | i' <;> simp only [e1, Ends] at h1 <;>
      simp only [asks, bind_tc_ok, ok_bind, err_bind]
    swap
    · exact (spec_ok _).2 h1
    obtain ⟨rfl, hi⟩ := h1
    obtain ⟨rfl, rfl, rfl, placed⟩ := seat _ _ e good e1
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
    simp only [asks, bind_tc_ok, ok_bind, channel.Round.new]
    have len : t.signers.val.length ≤ 128 := by simpa [jobOf, nats] using quorum_few hs.2.1.2 q
    have fine : Parties.Fine ⟨(jobOf t).kind = 3, (jobOf t).signers, 0⟩ := ⟨by simpa [jobOf, nats] using len, by simp, fun _ => rfl⟩
    refine spec_bind (nonces_spec w fine _) fun fs hfs => spec_bind (nonce_spec hco nofun (by omega)) fun v ⟨hv, lv⟩ => ?_
    refine spec_bind (keys_for_spec w hs (by simpa [jobOf] using q) (by simp; omega)) fun ks hks => ?_
    refine spec_bind (channel_party w few dm len (by simp) (by simpa using hi) (key := S.keyFor (jobOf t).signers)
      (by simpa [jobOf] using hks) _ nofun) fun cn hcn => spec_bind (com_numbers w hs.2.1).2.2.2.1 fun o ho => ?_
    refine spec_bind (batch_new w (ch := (jobOf t).channel 0 i.val (S.keyFor (jobOf t).signers) true S.group.seed) hrun placed rfl hs.1 o)
      fun b ⟨b1, b2, b3, b4, b5, b6, _, b7, b8, b9⟩ => ?_
    simp only [prep.Prep.impl.layout, bind_tc_ok, b7.1, b1]
    simp only [Option.map_some, hs.1.2.2.1, show (0#usize).val = 0 from rfl] at hcn
    refine spec_bind (holds_spec' w c _ _ _ (jobOf t) (by simpa [partiesOf, Job.channel] using congrArg (·.signers) hcn.parties)) fun f hf => ?_
    simp only [Option.map_some, hs.1.2.2.1] at hf
    simp only [hf]
    split_ifs with serves <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
    swap
    · exact (spec_ok _).2 rfl
    refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun m1 k1 => spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun m2 k2 => ?_
    rw [partsOf_eq _ dm, show bytes (alloc.vec.Vec.deref id.coins).val = d.hk by simpa using hd.2.1] at hv
    rw [show bytes (alloc.vec.Vec.deref id.coins).val = d.hk by simpa using hd.2.1] at hco
    simp only [hv, ok_bind]
    refine begin_of w (batch_meets w hrun c) hcn rfl ⟨hfs, by simp [owned, alloc.slice.Slice.into_vec], .cons (fun _ c => ?_) .nil⟩
      fun _ => ⟨⟨rfl, by simpa [jobOf, nats] using hi, q.2.1, fun i h => ⟨(q.2.2 i h).1, (q.2.2 i h).2.trans this⟩⟩, by show ¬ decide ((jobOf t).kind = 3) = true; simp [good.1],
        b3, b7.1, rfl, good.2.2.2.2.2.1, rfl, by simpa [b4, jobOf, nats] using hr.1, b5 ▸ hs.1.2.2.2.1, ⟨b6.1.trans (by rw [ho]; rfl), (file_length ..).le⟩, hco, b2,
        fun _ => ⟨by simpa [k1, Batching.new] using hs.2.2.2.1, by simpa [k2, Batching.new] using hs.2.2.2.2.1⟩, b9, b7, rfl, b8, fun _ => nofun, rfl⟩
    simp only [plain] at c
    simp [plain, Field.sent, c, Field.entryOf, lv]
  · unfold batch.Batch.coordinator Batching.coordinator
    refine spec_bind (to_vec_spec _) fun v hv => spec_bind (admit_batch w hc hg h0 fun _ => nofun) fun r hr => ?_
    have ej : jobOf ⟨labels.NAME, .Batch, a, g.committee, v, some g.name, none⟩ = ⟨2, a.val, G.committee, nats S.val, G.title, []⟩ := by
      simp [jobOf, hv, hg.1, hg.2.1]
    rw [ej] at hr
    unfold check at hr ⊢
    by_cases good : Job.Batches calls ⟨2, a.val, G.committee, nats S.val, G.title, []⟩ C G <;> simp only [good, if_true, if_false] at hr ⊢ <;>
      rcases r with p | r <;> simp only [Ends] at hr <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
    swap
    · exact (spec_ok _).2 hr
    obtain ⟨rfl, rfl, rfl, placed⟩ := seat good
    have q := good.2.2.2.1
    have len : v.val.length ≤ 128 := by simpa [hv, nats] using quorum_few hc.2 q
    refine spec_bind (task_write w (by dsimp only; omega) rfl) fun y hy => spec_bind (channel_coordinator w (by dsimp only; omega) rfl len (by simp)
      (fun _ => []) _ nofun) fun cn hcn => spec_bind (com_numbers w hc).2.2.2.1 fun o ho => ?_
    simp only [ej, Option.map_some, hg.2.2.1, show (0#usize).val = 0 from rfl] at hy hcn
    refine spec_bind (batch_new w (ch := Job.channel ⟨2, a.val, G.committee, nats S.val, G.title, []⟩ 0 0 (fun _ => []) false G.seed)
      hrun placed rfl hg o) fun b ⟨b1, b2, b3, b4, b5, b6, b0, b7, b8, b9⟩ => spec_bind (nonces_spec w hcn.fine _) fun fs hfs => ?_
    refine spec_bind (first_round w (x := []) hfs rfl (by simp) nofun) fun R hR => ?_
    refine spec_bind (opens_of w (batch_meets w hrun default)
      (st := .new calls ⟨2, a.val, G.committee, nats S.val, G.title, []⟩ C G 0 0 .empty) (b1 ▸ hcn) (by simp [Job.channel]) hR
      ⟨⟨rfl, by have := q.1; have := hc.2.2.1; dsimp only at *; omega, q.2.1, fun i h => ⟨(q.2.2 i h).1, (q.2.2 i h).2.trans hc.2.2.2.2.1⟩⟩,
        by simp [Job.channel], b3, b7.1, rfl, good.2.2.2.2.2.1, by simp [Batching.new, nats], by simpa [b4, hv] using hr.1,
        b5 ▸ hg.2.2.2.1, ⟨b6.1.trans (by rw [ho]; rfl), (file_length ..).le⟩, b0, b2, nofun, b9, b7, rfl, b8, nofun, rfl⟩) fun c h => (spec_ok _).2 ⟨h, hy⟩
end Refine.MoulinUnaided.Wire
