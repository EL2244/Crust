import Refine.MoulinUnaided.Proof.KeySteps
/-! # src/keygen.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
  {B : Box I pl.layout En σ} {k : Size} {R : KeyRun ω} {K : Kem} {expand : Rho → Mat} {s : keygen.Keygen E} {ch : Chan} {st : Making ε ω}
  {L : channel.Landed} {l : Landed} {fs : List Field} {r : crs.Crs}

/-- What holds in each phase. -/
structure AtGen (σ : Seat) (pl : placement.Placement) (k : Size) (s : keygen.Keygen E) (ch : Chan) (st : Making ε ω) : Prop where
  (seated : Seated ch σ) (parties : ch.parties = ⟨false, st.new.indices, 0⟩) (crs : ch.crs = none) (old : st.old = none)
  (com : ComIs s.committee st.new) (ctx : st.ctx = st.new.hash calls) (placement : s.placement = pl) (layout : s.prep.layout = pl.layout)
  (params : ParamsAre s.params k) (coins : CoinsIs s.coins st.coins) (points : PointsIs s.points st.points)
  (chan : ChannelIs s.channel ch) (task : ch.task = none)
theorem AtGen.size (a : AtGen σ pl k s ch st) : σ.signers.length = st.new.N ∧ (ch.parties.places .signers).length = st.new.N ∧
    ch.parties.keyed ch.place = ch.parties.others .signers ch.place := by
  rw [← a.seated.old.2.2.1, a.parties]; simp [Com.indices, Parties.places, Parties.keyed, Parties.others]
theorem AtGen.gen (a : AtGen σ pl k s ch st) : st.gen = true ∧ st.dst = .signers := by simp [Making.gen, Making.dst, a.old]
abbrev Made (expand) (B : Box I pl.layout En σ) (k R) (s : keygen.Keygen E) (ch : Chan) :=
  Went (·.channel) (KeygenIs expand pl B k R) ch s.channel
variable (w : Wide)
include w
theorem gen_open (a : AtGen σ pl k s ch st) (B : Box I pl.layout En σ) {s' : keygen.Keygen E}
    (hs : s'.prep.layout = pl.layout ∧ s'.committee = s.committee) {ch' : Chan} (same : ch'.parties = ch.parties) (i : Usize)
    {d : alloc.vec.Vec _} {x} (hd : owned d.val = x) (few : x.length ≤ (keyFields En true σ.signers.length i).length)
    (hx : ch'.party → List.Forall₂ (Sized ch') (keyFields En true σ.signers.length i) (withFirst (keyFields En true σ.signers.length i) x).data) :
    keygen.Keygen.opening I s' i d ⦃ R => RoundIs R ch' (withFirst (keyFields En true ch'.parties.signers.length i) x) ⦄ := by
  unfold keygen.Keygen.opening prep.Prep.impl.layout
  simp only [bind_tc_ok, hs.1, hs.2, same, a.seated.old.2.2.1]
  refine spec_bind (com_numbers w a.com).2.1 fun m hm => ?_
  have hm : m.val = σ.signers.length := hm.trans a.size.1.symm
  exact spec_bind (keygen_opening_spec w a.chan.fine B ⟨hm, a.seated.old.2.2.1 ▸ hm.symm⟩) fun v hv =>
    first_round w (same ▸ hm ▸ hv) hd few hx
omit w X in
theorem plain_cons {f} (hf : f.route ≠ .handed) (h : ∀ g ∈ fs, g.route ≠ .handed) : ∀ g ∈ f :: fs, g.route ≠ .handed :=
  List.forall_mem_cons.2 ⟨hf, h⟩
variable (hrun : KeygenRuns pl B k R) (hK : Encapsulates K) (ready : ch.party → B.Ready r) (a : AtGen σ pl k s ch st)
include a
section
include hrun hK ready
theorem gen_upload (hp : PrepIs B ch 0 s.prep st.prep) (new : st.prep.listed = none) (hb : Began pl.layout s.prep.program none)
    (hs : ch.party → st.coins.st ≠ none ∧ Seeds s.kem_seed st.kem) (ph : st.phase = .nonces) :
    keygen.Keygen.upload I s r ⦃ x => Made expand B k R s ch x (st.next calls expand K En ch l) ⦄ := by
  have old := a.seated.old; have big := usize_big
  unfold keygen.Keygen.upload Making.next Making.opening Making.gap
  simp only [ph, a.chan.party, a.gen.1, a.old, if_true, Option.map_none, Option.getD_none, List.nil_append]
  split
  · rename_i p
    refine spec_bind (derive_spec a.coins (hs p).1 _) fun c ⟨C, e, hC, _⟩ => spec_bind (erase_spec hC _) fun c' hc' => ?_
    rw [a.chan.sid] at e
    refine spec_bind (encapsulate_spec w hK a.chan p hc' a.com a.com (a.chan.kind a.crs) ⟨fun i hi => ?_, by simp [a.parties]⟩) fun o ho => ?_
    · rw [a.parties] at hi; have := List.mem_range'_1.1 hi; omega
    simp only [e, ok_bind, keyOf'] at ho ⊢
    rcases ho.split with ⟨z, rfl, e1⟩ | ⟨y, mine, rfl, e1, hy⟩ <;> simp only [e1, asks, bind_tc_ok, ok_bind, err_bind]
    · exact (spec_ok _).2 rfl
    refine spec_bind (prep_upload w B a.chan a.seated hc' (ready p) p hrun.1 (by rw [hrun.2.1]) hp new) fun ⟨o, p'⟩ ho => ?_
    simp only [hrun.2.1, keyOf'] at ho
    rcases ho.split with ⟨z, e, e2⟩ | ⟨d, ⟨p'', d'⟩, e, e2, h⟩ <;> obtain rfl : o = _ := e <;>
      simp only [e2, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    have ld := h.2.2.2.length; have few := (B.shape .upload).1
    refine spec_bind (to_vec_spec _) fun v hv => spec_bind (alloc.vec.Vec.push_spec d v (by
      rw [← List.length_map (f := fun x : alloc.vec.Vec U8 => bytes x.val), show d.val.map _ = d' from h.1, ld]; simp; omega)) fun d2 hd2 => ?_
    refine spec_bind (gen_open w a B (by exact ⟨h.2.1.1, rfl⟩) rfl _ (x := d' ++ [mine.flatMap (·.1)])
      (by rw [hd2, ← show owned d.val = d' from h.1, ← hy.1]; simp [owned, hv]) (by simp [keyFields, ld]) fun _ => ?_) fun Rd hR =>
      (spec_ok _).2 ⟨hR, ⟨a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, h.2.1.1, a.params, hc', a.points, a.task, rfl,
        h.2.1, h.2.2.1, fun _ => ⟨hy, (hs p).2⟩, by rw [old.2.2.1]; rfl⟩, rfl⟩
    refine sized_append (fs := commitments 4 .signers .signers :: En.fields .upload _) (sized_of old.1 h.2.2.2
      (plain_cons nofun (plain_fields B _))) ld (.cons (sized_handed fun _ => ?_) .nil)
    rw [← a.size.2.2, ← hy.2.2.1, List.length_flatMap, List.map_congr_left (g := fun _ => 1568) fun x hx => (hy.2.2.2 x hx).1]
    simp [len, Form.len, Form.bytes, mul_comm]
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, -, h6, -⟩ := hp
    exact spec_bind (gen_open w a B (by exact ⟨a.layout, rfl⟩) rfl _ (x := []) rfl (by simp) fun h => absurd h p) fun Rd hR =>
      (spec_ok _).2 ⟨hR, ⟨a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, a.layout, a.params, a.coins, a.points, a.task,
        rfl, ⟨h1, h2, h3, h4, h5, by omega, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, by rwa [begun, if_neg p],
        fun h => absurd h p, by rw [old.2.2.1]; rfl⟩, rfl⟩
omit ready hrun in
theorem gen_dealt {mine x least Q} (p : ch.party) (hs : SealedIs ch s.encapsulated mine ∧ Seeds s.kem_seed st.kem)
    (goes : Deals' R pl.dealt_masks pl (some (x, least)) s.prep.program Q) (hl : Heard ch (keyFields En true σ.signers.length 1) L l) :
    keygen.Keygen.dealt I s L ⦃ o => let keys := setKeys calls K ch st.kem st.ctx mine (l.tail 1)
      let f := st.coins.stream calls .early "wide" 0 []
      let out ch f := dealOut calls ch st.coins .signers st.new (R.masks x least) (wideMasks calls f)
      (∃ z, o.1 = .Err z ∧ (keys = .error z ∨ ∃ key, keys = .ok { ch with key := key } ∧
        (f = .error z ∨ ∃ g, f = .ok g ∧ out { ch with key := key } g = .error z))) ∨
      ∃ key g y y' own own' c b e v p', keys = .ok { ch with key := key } ∧ f = .ok g ∧ out { ch with key := key } g = .ok (y', own') ∧
        o = (.Ok y, { s with channel := c, kem_seed := b, encapsulated := e, points := own, wide := v, prep := { s.prep with program := p' } }) ∧
        ChannelIs c { ch with key := key } ∧ bytes y.val = y' ∧ PointsIs own own' ∧
        y'.length = 36197 * (ch.parties.others .signers ch.place).length ∧
        (IntsAre v.val (wideMasks calls g) ∧ size (wideMasks calls g) ≤ 2 ^ 61) ∧ Q p' ⦄ := by
  unfold keygen.Keygen.dealt
  refine spec_bind (com_numbers w a.com).2.2.2.2.1 fun ctx hctx => last_private w hl p (e := [.bytes 1568]) (src := .signers)
    (dst := .signers) rfl (by simpa [Parties.places] using a.seated.old.2.1) fun got hgot lg => ?_
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (set_keys_spec w hK a.chan p hs.1 (a.chan.kind a.crs) _ ctx (by simpa [← hs.2.1] using hs.2.2) (by
    rw [lg, hs.1.2.2.1, a.size.2.2]; simp [len, Form.len, Form.bytes])) fun ⟨o, e', c⟩ ho => ?_
  rw [show bytes (alloc.vec.Vec.deref s.kem_seed).val = st.kem by simpa using hs.2.1, hctx, ← a.ctx, hgot] at ho
  rcases ho.split with ⟨z, e, e1⟩ | ⟨_, ch', e, e1, hc, same, -⟩ <;> obtain rfl : o = _ := e <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, secret_new, a.placement]
  · exact (spec_ok _).2 (.inl ⟨z, rfl, .inl e1⟩)
  obtain ⟨key, rfl⟩ : ∃ key, ch' = { ch with key := key } := ⟨_, same⟩
  refine spec_bind goes fun ⟨d1, p1⟩ g1 => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind g1 fun ⟨d2, p2⟩ g2 => ?_
  simp only [Std.uncurry_apply_pair, Std.lift, bind_tc_ok]
  refine spec_bind g2 fun ⟨d3, p3⟩ g3 => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind g3.1 fun m hm => spec_bind (wide_spec w a.coins) fun o ho => ?_
  rcases ho.split with ⟨z, rfl, e2⟩ | ⟨v, f, rfl, e2, hv⟩ <;> simp only [asks, bind_tc_ok, secret_deref]
  · exact (spec_ok _).2 (.inl ⟨z, rfl, .inr ⟨_, e1, .inl e2⟩⟩)
  refine spec_bind (deal_spec w hc p a.coins a.com .Signers a.size.2.1 (by simpa using hm) (by simpa using hv.1) hv.2) fun o ho => ?_
  rcases ho.split with ⟨z, rfl, e3⟩ | ⟨⟨y, own⟩, ⟨y', own'⟩, rfl, e3, h⟩ <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 (.inl ⟨z, rfl, .inr ⟨_, e1, .inr ⟨_, e2, e3⟩⟩⟩)
  · exact (spec_ok _).2 (.inr ⟨key, f, y, y', own, own', c, _, e', v, p3, e1, e2, e3, by rw [← a.placement], hc, h.1, h.2.1, h.2.2, hv, g3.2⟩)
omit ready in
theorem gen_deal {mine} (hp : PrepIs B ch 1 s.prep st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep))
    (hs : ch.party → SealedIs ch s.encapsulated mine ∧ Seeds s.kem_seed st.kem) (hl : Heard ch (keyFields En true σ.signers.length 1) L l) :
    keygen.Keygen.deal I s L ⦃ x => Ends (fun Rd z => ∃ y, z.1 = .round y ∧ ChannelIs x.2.channel z.2.1 ∧ z.2.1.party = ch.party ∧
      RoundIs Rd z.2.1 y ∧ KeygenIs expand pl B k R x.2 z.2.1 z.2.2 y.fields) x.1 (st.keys calls K En R ch l mine) ⦄ := by
  have old := a.seated.old; have big := usize_big
  unfold keygen.Keygen.deal Making.keys Making.opening Making.dst Making.gen
  simp only [a.chan.party, a.old, Option.isNone_none, if_true]
  obtain ⟨h1, h2, h3, h4, h5, -, h6, h7⟩ := hp
  refine spec_bind (tosses_keep w h2 hl (i := 0#usize) (by rw [hrun.2.1]; rfl) fun _ => .inl old.1) fun t ht => ?_
  have hp' : PrepIs B ch 1 { s.prep with tosses := t } { st.prep with listed := some (l, 0) } := ⟨h1, ht, h3, h4, h5, by omega, h6, h7⟩
  have ours : Ours { st.prep with listed := some (l, 0) } := by rintro _ ⟨⟩ f hf; rw [hl.2.2] at hf; cases hf; rfl
  have goes := hrun.2.2 s.params _ _ a.params hb fun x hx => by
    by_cases p : ch.party
    · rw [begun, if_pos p] at hx; rw [if_pos p] at h7; cases hx; exact h7.1.2
    · rw [begun, if_neg p] at hx; cases hx
  split
  swap
  · rename_i p
    rw [begun, if_neg p] at goes
    exact spec_bind (gen_open w a B (by exact ⟨h1, rfl⟩) rfl _ (x := []) rfl (by simp) fun h => absurd h p) fun Rd hR =>
      (spec_ok _).2 ⟨_, rfl, a.chan, rfl, hR, a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, h1, a.params, a.coins, a.points,
        a.task, rfl, fun h => absurd h p, ⟨h1, ht, h3, h4, h5, fun _ => nofun, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, ours, rfl,
        by rw [begun, if_neg p]; exact goes, by rw [old.2.2.1]; rfl⟩
  rename_i p
  rw [begun, if_pos p] at goes
  refine spec_bind (gen_dealt w hK (s := { s with prep := { s.prep with tosses := t } }) { a with } p (hs p) goes hl) fun o ho => ?_
  rcases ho with ⟨z, e, h⟩ | ⟨key, f, y, y', own, own', c, b, e', v, p3, e1, e2, e3, rfl, hc, hy, hown, ly, hv, go⟩
  · obtain ⟨o, s'⟩ := o
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    rcases h with e1 | ⟨c, e1, e2 | ⟨g, e2, e3⟩⟩
    · simp only [e1]; exact (spec_ok _).2 rfl
    · simp only [e1, e2, ok_bind]; exact (spec_ok _).2 rfl
    · simp only [e1, e2, e3, ok_bind]; exact (spec_ok _).2 rfl
  simp only [e1, e2, e3, asks, bind_tc_ok, ok_bind, Std.uncurry_apply_pair]
  refine spec_bind (prep_key w B hc a.seated a.coins hl (i := 1#usize) (p := { s.prep with tosses := t, program := p3 }) p hp' nofun
    (by rw [hrun.2.1]; decide) (List.prefix_append _ _)) fun ⟨o, p'⟩ ho => ?_
  rw [show (1#usize).val = 1 from rfl] at ho
  rcases ho.split with ⟨z, e, e4⟩ | ⟨d, ⟨p'', d'⟩, e, e4, g⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e4, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  have ld := g.2.2.2.2.2.length; have few := (B.shape .jointKey).1
  refine spec_bind (alloc.vec.Vec.push_spec d y (by
    rw [← List.length_map (f := fun x : alloc.vec.Vec U8 => bytes x.val), show d.val.map _ = d' from g.1, ld]; simp; omega)) fun d2 hd2 => ?_
  refine spec_bind (gen_open w a B (by exact ⟨g.2.1.1, rfl⟩) (ch' := { ch with key := key }) rfl _ (x := d' ++ [y'])
    (by rw [hd2, ← show owned d.val = d' from g.1, ← hy]; simp [owned]) (by simp [keyFields, ld]) fun _ => ?_)
    fun Rd hR => (spec_ok _).2 ⟨_, rfl, hc, rfl, hR, a.seated, a.parties, a.crs, rfl, a.com, a.ctx, a.placement, g.2.1.1, a.params, a.coins,
      hown, a.task, rfl, fun _ => hv, g.2.1, ?_, g.2.2.2.2.1.symm, ?_, by rw [old.2.2.1]; rfl⟩
  · exact sized_append (fs := tossing' 1 .signers .signers :: En.fields .jointKey _) (sized_of old.1 g.2.2.2.2.2
      (plain_cons nofun (plain_fields B _))) ld (.cons (sized_handed fun _ => ly.trans (by
        simp [len, Form.len, Form.mod, bitsOf_P, bitsOf_q])) .nil)
  · show ∀ x ∈ p''.listed, _; rw [g.2.2.2.2.1]; exact ours
  · show KeygenGoes pl B R s.params (begun _ p'') p'.program
    rw [begun, if_pos p, g.2.2.1, g.2.2.2.1]; exact go
omit hK in
theorem gen_multiply (wide : ch.party → IntsAre s.wide.val st.wide ∧ size st.wide ≤ 2 ^ 61) (hp : PrepIs B ch 2 s.prep st.prep)
    (ours : Ours st.prep) (four : st.fourth = st.prep.listed) (goes : KeygenGoes pl B R s.params (begun ch st.prep) s.prep.program)
    (ph : st.phase = .key) (hl : Heard ch (keyFields En true σ.signers.length 2) L l) :
    keygen.Keygen.multiply I s r L ⦃ x => Made expand B k R s ch x (st.next calls expand K En ch l) ⦄ := by
  have old := a.seated.old; have big := usize_big
  unfold keygen.Keygen.multiply Making.next Making.opening
  simp only [ph, a.chan.party, a.gen.1, if_true]
  split
  swap
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
    exact spec_bind (gen_open w a B (by exact ⟨h1, rfl⟩) rfl _ (x := []) rfl (by simp) fun h => absurd h p) fun Rd hR =>
      (spec_ok _).2 ⟨hR, ⟨a.seated, a.parties, a.crs, a.old, a.com, a.ctx, a.placement, h1, a.params, a.coins, a.points, a.task, rfl, wide,
        ⟨h1, h2, h3, h4, h5, fun _ => h6 le_rfl, fun _ => h7 (.inr p), by rw [if_neg p]; trivial⟩, ours, four, goes,
        by rw [old.2.2.1]; rfl⟩, rfl⟩
  rename_i p
  refine spec_bind (prep_multiply w B a.chan a.seated a.coins hl (ready p) p hp (by rw [hrun.2.1]; decide) ours rfl
    ⟨trivial, nofun, rfl⟩ (List.prefix_append _ _)) fun ⟨o, p'⟩ ho => ?_
  rcases ho.split with ⟨z, e, e1⟩ | ⟨d, ⟨p'', d'⟩, e, e1, g⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e1, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  have count : l.fields.length = (En.fields .jointKey σ.signers.length).length + 2 := by rw [hl.2.2]; simp [keyFields]
  refine spec_bind (field_count hl.1) fun i hi => spec_bind (Usize.sub_spec (by simp; omega)) fun j hj => ?_
  have hj : j.val = (En.fields .jointKey σ.signers.length).length + 1 := by scalar_tac
  refine spec_bind (add_dealt_spec w a.chan p a.points hl (s := .signers) (by simp [hj, keyFields]) (by simp [hj, keyFields])
    (by simpa [Parties.places] using old.2.1)) fun ⟨o, x⟩ ho => ?_
  rcases ho.split with ⟨z, e, e2⟩ | ⟨_, x', e, e2, hx⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e2, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  have four' : p''.rnds.length = 4 := by have := g.2.1.2.2.2.2.2.2.2; rw [if_pos p, hrun.2.1] at this; exact this.1.1
  have ld := g.2.2.2.2.2.2.length; have few := (B.shape .multiply).1
  have ld' : d.val.length = d'.length := by rw [← show owned d.val = d' from g.1]; simp [owned]
  refine spec_bind (tosses_opening g.2.1.2.1 (i := 4#u8) (by simp [four'])) fun v hv =>
    spec_bind (alloc.vec.Vec.push_spec _ v (by simp; omega)) fun d1 h1 => ?_
  refine spec_bind (vec_append d1 d (by simp [h1, ld', ld]; omega)) fun ⟨d2, _⟩ h2 => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (gen_open w a B (by exact ⟨g.2.1.1, rfl⟩) rfl _ (x := p''.rnds.getD 3 [] :: d')
    (by rw [show d2.val = _ from h2, h1, ← show owned d.val = d' from g.1, ← show bytes v.val = p''.rnds.getD 3 [] from hv]; simp [owned]) (by simp [keyFields, ld]) fun _ =>
      sized_of old.1 ?_ (plain_cons nofun (plain_fields B _))) fun Rd hR => (spec_ok _).2 ⟨hR, ⟨a.seated, a.parties, a.crs, a.old,
        a.com, a.ctx, a.placement, g.2.1.1, a.params, a.coins, hx, a.task, rfl, wide, g.2.1, ?_, four.trans g.2.2.2.2.1.symm, ?_,
        by rw [old.2.2.1]; rfl⟩, rfl⟩
  · refine congrArg₂ List.cons ?_ g.2.2.2.2.2.2
    rw [List.getD_eq_getElem _ _ (by omega), g.2.1.2.1.2.2.2.1 _ (List.getElem_mem _)]; simp [tossing', plain, len, Form.len, Form.bytes]
  · show ∀ x ∈ p''.listed, _; rw [g.2.2.2.2.1]; exact ours
  · show KeygenGoes pl B R s.params (begun _ p'') p'.program
    rwa [begun, g.2.2.1, g.2.2.2.1]
end
variable (wide : ch.party → IntsAre s.wide.val st.wide ∧ size st.wide ≤ 2 ^ 61)
include wide
theorem gen_convert {x} (hy : ∃ y ∈ s.kept, MadeKeeps (roleOf ch).2 y x) (seed : bytes s.prep.next_seed.val = st.prep.seed) :
    keygen.Keygen.convert I s ⦃ o => Made expand B k R s ch o (pure (st.convert calls ch x)) ⦄ := by
  obtain ⟨y, e, hy⟩ := hy
  have big := usize_big
  have lv (v : _root_.MoulinUnaided.Wide Fp) : (List.ofFn (wideValues v)).length = 1301 := List.length_ofFn
  have field {β} {f : wire.Field → Result β} {Q} (h : ∀ g, FieldsAre [g] ch.parties [toAll 1301] → f g ⦃ Q ⦄) :
      (do let i ← convert.WIDE; let g ← rounds.opened_to_all i; f g) ⦃ Q ⦄ :=
    spec_bind Refine.MoulinUnaided.wide_spec fun i hi => spec_bind (to_all_spec w a.chan.fine (by omega)) fun g hg => h g (hi ▸ hg)
  unfold keygen.Keygen.convert Making.convert
  simp only [a.chan.party, a.gen.1, if_true, List.nil_append, lv, show s.kept = some y from e, Std.lift, bind_tc_ok, keyEnd.1, secret_deref]
  split
  · rename_i p
    refine spec_bind (converts.1 _ _ x.1 true (ch.parties.weight Fp ch.place • (st.old.map (·.2.2)).getD 0) _ (wideOf st.wide) hy.1.conversion
      (by rw [wide_of]; simpa using (wide p).1) (by rw [wide_of]; exact (wide p).2)) fun v hv => ?_
    simp only [secret_new, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, bind_tc_ok,
      Std.uncurry_apply_pair]
    refine spec_bind (pad_conversion_spec w a.chan (Holding.of hv) (by rw [lv]; norm_num)) fun z hz =>
      spec_bind (write_padded w hz (by rw [lv]; norm_num)).1 fun u hu => spec_bind (alloc.vec.Vec.push_spec _ u (by simp; omega)) fun d hd =>
      field fun g hg => spec_bind (first_round w (x := [bytes u.val]) (by simpa [alloc.slice.Slice.into_vec] using hg) (by simp [hd, owned])
        (by simp) fun _ => .cons ?_ .nil) fun Rd hR => (spec_ok _).2 ⟨hu ▸ hR, ⟨a.seated, a.parties, a.crs, a.old, a.com, a.ctx, a.placement,
          a.layout, a.params, a.coins, a.points, a.task, seed, rfl, ⟨y, rfl, hy⟩, rfl⟩, rfl⟩
    rw [hu]; exact lv _ ▸ sized_all a.seated.old.1 _ _ _ _
  · rename_i p
    exact field fun g hg => spec_bind (first_round w (x := []) (by simpa [alloc.slice.Slice.into_vec] using hg) rfl (by simp)
      fun h => absurd h p) fun Rd hR => (spec_ok _).2 ⟨hR, ⟨a.seated, a.parties, a.crs, a.old, a.com, a.ctx, a.placement, a.layout,
        a.params, a.coins, a.points, a.task, seed, rfl, ⟨y, rfl, hy⟩, rfl⟩, rfl⟩
include hrun ready
theorem gen_final {x v} {i : Usize} (hy : ∃ y ∈ s.kept, MadeKeeps (roleOf ch).2 y x) (hl : Heard ch fs L l) (ours : Ours st.prep)
    (h : i.val = 0 ∧ PrepIs B ch 4 s.prep st.prep ∧ B.Weighed s.prep.program v ∨ ∃ j, i.val = j + 1 ∧ FinalIs B ch j v s.prep st.prep fs) :
    keygen.Keygen.final_check I s i r L ⦃ y => Made expand B k R s ch y (st.final calls En ch l i.val x v) ⦄ := by
  have five : prep.CHECK_ROUNDS.val = 5 := by unfold prep.CHECK_ROUNDS; rfl
  unfold keygen.Keygen.final_check Making.final
  split
  · rw [if_pos (by scalar_tac)]
    exact gen_convert w a wide hy (h.elim (·.2.1.2.2.1) fun ⟨_, _, h⟩ => h.2.1.2.2.1)
  rw [if_neg (by scalar_tac)]
  refine spec_bind (prep_final w B a.chan a.seated a.coins hl ready (by rw [hrun.2.1]; decide) ours (h.imp_right fun ⟨j, e, h⟩ =>
    ⟨j, e, by have := h.1; scalar_tac, h⟩)) fun ⟨o, p, c⟩ ho => (spec_ok _).2 ?_
  rcases ho.split with ⟨z, e, e'⟩ | ⟨Rd, ⟨p', c', R'⟩, e, e', ho⟩ <;> obtain rfl : o = _ := e <;> rw [e']
  · rfl
  · exact ⟨ho.1, ⟨a.seated, a.parties, a.crs, a.old, a.com, a.ctx, a.placement, ho.2.2.1.2.1.1, a.params, ho.2.1, a.points, a.task,
      ⟨i, rfl, rfl⟩, wide, ho.2.2.1, hy⟩, rfl⟩
theorem gen_run {t c T} (ht : s.stages = some t) (hc : s.fourth = some c) (hl : Heard ch fs L l) (ours : Ours st.prep)
    (hp : PrepIs B ch 4 s.prep st.prep) (h : Walks (keygen.program.KeygenProgram.stage · · c) (fun s p x => B.Weighed p x.2 ∧
      keygen.program.KeygenProgram.keep s p ⦃ y => MadeKeeps (roleOf ch).2 y x.1 ⦄) T t s.prep.program) :
    keygen.Keygen.run_program I s r L ⦃ y => Made expand B k R s ch y (st.proceed calls En ch l T) ⦄ := by
  unfold keygen.Keygen.run_program
  simp only [ht, hc, asks, bind_tc_ok, Std.uncurry_apply_pair]
  rcases T with (e | ⟨x, v⟩) | ⟨x, next⟩ <;> refine spec_bind h fun ⟨o, t', p⟩ ho => ?_
  · obtain rfl : o = _ := ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · obtain ⟨e, h1, h2⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_false]
    exact spec_bind h2 fun y hy => gen_final w hrun ready
      (s := { s with prep := { s.prep with program := p }, stages := none, fourth := some c, kept := some y }) { a with } wide ⟨y, rfl, hy⟩ hl ours (.inl ⟨rfl, hp, h1⟩)
  · obtain ⟨e, h1, h2, h3⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    exact spec_bind (prep_opening w a.chan a.seated (p := { s.prep with program := p }) h2 h1).2 fun Rd hR => (spec_ok _).2
      ⟨hR, ⟨a.seated, a.parties, a.crs, a.old, a.com, a.ctx, a.placement, a.layout, a.params, a.coins, a.points, a.task, rfl, wide,
        hp, ours, c, rfl, _, rfl, h1, t', rfl, h3⟩, rfl⟩
theorem gen_test {c n next} (hc : s.fourth = some c) (hl : Heard ch (dealFields .signers n) L l) (ours : Ours st.prep)
    (hp : PrepIs B ch 4 s.prep st.prep) (ph : st.phase = .dealTest next) (h : Pends (keygen.program.KeygenProgram.stage · · c)
      (fun s p x => B.Weighed p x.2 ∧ keygen.program.KeygenProgram.keep s p ⦃ y => MadeKeeps (roleOf ch).2 y x.1 ⦄) next (6 + n)
      s.stages s.prep.program) : keygen.Keygen.test_dealt I s r L ⦃ y => Made expand B k R s ch y (st.next calls expand K En ch l) ⦄ := by
  obtain ⟨few, t, ht, h⟩ := h
  have := a.com.2
  unfold keygen.Keygen.test_dealt Making.next
  simp only [ph]
  refine spec_bind (com_numbers w a.com).1 fun i hi => spec_bind (test_degree_spec w hl (by rw [hi, a.size.2.1]; exact this.2.2.1)
    (a.size.2.1 ▸ this.2.2.2.1)) fun o ho => ?_
  rcases (hi ▸ ho).split with ⟨z, rfl, e⟩ | ⟨_, _, rfl, e, -⟩ <;> simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  exact spec_bind (receive_test_spec w hl (fun _ => a.seated.old.1) h) fun p hp' =>
    gen_run w hrun ready (s := { s with prep := { s.prep with program := p } }) { a with } wide ht hc hl ours hp hp'
omit ready in
theorem gen_start (hp : PrepIs B ch 3 s.prep st.prep) (ours : Ours st.prep) (four : st.fourth = st.prep.listed)
    (goes : KeygenGoes pl B R s.params (begun ch st.prep) s.prep.program) (ph : st.phase = .products)
    (hl : Heard ch (keyFields En true σ.signers.length 3) L l) :
    keygen.Keygen.start_program I s L ⦃ o => Ends (fun Rd z => ∃ y, z.1 = .round y ∧ ChannelIs o.2.channel z.2.1 ∧ z.2.1.party = ch.party ∧
      RoundIs Rd z.2.1 y ∧ KeygenIs expand pl B k R o.2 z.2.1 z.2.2 y.fields) o.1 (st.step calls expand K En R ch l) ⦄ := by
  have old := a.seated.old
  obtain ⟨⟨l₀, i₀⟩, e₀⟩ := Option.ne_none_iff_exists'.1 (hp.2.2.2.2.2.1 (by norm_num))
  unfold keygen.Keygen.start_program Making.step
  simp only [ph, four, e₀, due, ok_bind, a.gen.1, a.gen.2, if_true, and_true]
  refine spec_bind (tosses_open w a.chan (e₀ ▸ hp.2.1) hl rfl trivial (fun _ => .inl old.1) (fun f hf j hj => ?_) (i := 4#u8)
    (by simp [hrun.2.1])) fun o ho => ?_
  · rw [ours _ e₀ f hf] at hj; exact ⟨hj, by simp [tossing', plain, Field.entryOf]⟩
  rcases ho.split with ⟨z, rfl, e⟩ | ⟨c, _, rfl, e, rfl⟩ <;> simp only [show (4#u8).val = 4 from rfl, Nat.add_one_sub_one] at e <;>
    simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  refine spec_bind (prep_products w B a.chan a.seated (i := 1#usize) hp hl List.prefix_rfl (Q := fun s' p =>
    let mine := if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none
    keygen.program.KeygenProgram.new p pl s.params ⦃ r => match r.1 with
      | .Err a => R.run mine (l.values P 1) (coinOf c) = .error a
      | .Ok s => WalksFirst (keygen.program.KeygenProgram.stage · · c) (fun s p x => B.Weighed p x.2 ∧
          keygen.program.KeygenProgram.keep s p ⦃ y => MadeKeeps (role mine).2 y x.1 ⦄) (R.run mine (l.values P 1) (coinOf c)) s r.2 ⦄)
    fun s' y z e h => goes _ y z _ c (started_eq e) h) fun ⟨o, p⟩ ho => ?_
  rw [show (1#usize).val = 1 from rfl] at ho
  rcases ho.split with ⟨z, e, e'⟩ | ⟨_, s', e, e', ho⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e', asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, err_bind, a.placement]
  · exact (spec_ok _).2 rfl
  refine spec_bind ho.2.1 fun ⟨o', p'⟩ h => ?_
  rcases o' with t | b <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair] <;> dsimp only at h
  swap
  · rw [h]; exact (spec_ok _).2 rfl
  rw [role_eq] at h
  generalize R.run _ _ _ = T at h ⊢
  rcases T with z | ⟨x, next⟩
  · refine spec_bind h fun ⟨o, _, _⟩ e => ?_
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  refine spec_bind h.2 fun ⟨o, t', p2⟩ ⟨e, g1, g2, g3⟩ => ?_
  obtain rfl : o = _ := e
  have three := h.1
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind]
  refine spec_bind (dealing_weights_spec w c) fun o hd => ?_
  rcases hd.split with ⟨z, rfl, e⟩ | ⟨vs, g, rfl, e, hg, six⟩ <;> simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  refine spec_bind (bind_vectors_spec w a.chan (by rw [deref_val]; exact hg) six) fun n hn => ?_
  have fin (y : alloc.vec.Vec U8) (hy : ch.party → y.val.length = 33) : (do
      let v ← prep.Prep.pending I { p with program := p2 } n
      let r ← deal.test_round (alloc.vec.Vec.deref v) .Signers y
      ok (core.result.Result.Ok r, { s with channel := n, phase := .DealTest, placement := pl, prep := { p with program := p2 }, stages := some t', fourth := some c })) ⦃
        o => Ends (fun Rd (z : Next × Chan × Making ε ω) => ∃ y, z.1 = .round y ∧ ChannelIs o.2.channel z.2.1 ∧ z.2.1.party = ch.party ∧
          RoundIs Rd z.2.1 y ∧ KeygenIs expand pl B k R o.2 z.2.1 z.2.2 y.fields) o.1
          (pure (.round (testRound (Prep.pending calls (ch.tossed calls g) x) .signers (bytes y.val)), ch.tossed calls g,
            { st with prep := { s' with products := [] }, fourth := some (l₀, i₀), phase := .dealTest next })) ⦄ :=
    have lp : (Prep.pending calls (ch.tossed calls g) x).length = x.length := by simp [Prep.pending, Chan.pad]
    spec_bind (prep_opening w hn a.seated (p := { p with program := p2 }) g2 g1).1 fun v hv => spec_bind (test_round_spec w hn.fine
      (v := Prep.pending calls (ch.tossed calls g) x) (by simpa using hv) (by omega) .Signers fun p _ => hy p) fun Rd hR => (spec_ok _).2 ⟨_, rfl, hn, rfl, hR, a.seated, a.parties, a.crs, a.old, a.com,
        a.ctx, rfl, ho.1.1, a.params, a.coins, a.points, a.task, rfl, wide, ho.1, by unfold Ours at ours ⊢; rw [← ho.2.2.2] at ours; exact ours,
        c, rfl, _, rfl, by omega, t', rfl, fun y v hy hv => g3 y v hy (by omega)⟩
  simp only [secret_deref, bind_tc_ok, hn.party, show (ch.tossed calls g).party = ch.party from rfl]
  split
  · refine spec_bind (test_values_spec w a.points c) fun o ho => ?_
    rcases ho.split with ⟨z, rfl, e⟩ | ⟨y, _, rfl, e, rfl, ly⟩ <;> simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
    · exact (spec_ok _).2 rfl
    · exact fin y fun _ => ly
  · exact fin _ fun p => absurd p ‹_›
end Refine.MoulinUnaided.Wire
