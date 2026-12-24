import Refine.MoulinUnaided.Proof.KeySteps
import Refine.MoulinUnaided.Proof.JoinCode
/-! # src/reshare.rs: rounds 1 to 3 -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
  {B : Box I pl.layout En σ} {R : KeyRun ω} {K : Kem} {expand : Rho → Mat} {s : reshare.Reshare E} {ch : Chan} {st : Making ε ω}
  {old : Com} {G : Group} {sh : Auth} {L : channel.Landed} {l : Landed} {fs : List Field} {r : crs.Crs}

/-- What holds in each phase. -/
structure On (σ : Seat) (pl : placement.Placement) (s : reshare.Reshare E) (ch : Chan) (st : Making ε ω) (old : Com) (G : Group)
    (sh : Auth) : Prop where
  (was : st.old = some (old, G, sh)) (seated : Seated ch σ) (parties : ch.parties = ⟨true, σ.signers, st.new.N⟩) (oldIs : ComIs s.old old)
  (quorum : old.Quorum σ.signers) (newIs : ComIs s.new st.new) (ctx : bytes s.task_hash.val = st.ctx) (placement : s.placement = pl)
  (layout : s.prep.layout = pl.layout) (coins : CoinsIs s.coins st.coins) (group : GroupIs s.public G) (chan : ChannelIs s.channel ch)
  (task : ch.task = none)
namespace On
variable (a : On σ pl s ch st old G sh)
include a
theorem pre {p : Prop} {ly c C} (hl : ly = pl.layout) (hc : CoinsIs c C) (h : p) : Seated ch σ ∧
    ch.parties = ⟨true, σ.signers, st.new.N⟩ ∧ ComIs s.old old ∧ old.Quorum σ.signers ∧ ComIs s.new st.new ∧
    bytes s.task_hash.val = st.ctx ∧ s.placement = pl ∧ ly = pl.layout ∧ CoinsIs c C ∧ p :=
  ⟨a.seated, a.parties, a.oldIs, a.quorum, a.newIs, a.ctx, a.placement, hl, hc, h⟩
theorem parts : (st.old.map (·.1)).getD st.new = old ∧ (st.old.map (·.2.2)).getD 0 = sh ∧ st.dst = .new := by
  simp [a.was, Making.dst, Making.gen]
theorem gen : st.gen = false := by simp [Making.gen, a.was]
theorem count : ch.parties.signers.length = σ.signers.length := by rw [a.parties]
theorem len : (alloc.vec.Vec.len s.channel.parties.signers).val = σ.signers.length ∧
    ch.parties.signers.length = (alloc.vec.Vec.len s.channel.parties.signers).val := by
  have := (PartiesAre.mk a.chan.parties a.chan.fine).signers
  rw [← a.count]; simp [this]
theorem kind : s.channel.parties.kind ≠ .Batch := by
  have : s.channel.parties.kind = .Reshare := by simpa [partiesOf, a.parties] using congrArg (·.reshare) a.chan.parties
  rw [this]; nofun
theorem notNew : ch.place ∉ ch.parties.places .new := fun h => a.seated.old.1 (List.mem_range'_1.1 h).1
theorem news : ch.parties.others .new ch.place = ch.parties.places .new := List.erase_of_not_mem a.notNew
theorem here : ch.place ∈ ch.parties.places .signers := List.mem_range.2 a.seated.old.2.1
theorem keyed : ch.parties.keyed ch.place = ch.parties.places .new := by
  have split : ch.parties.places .all = ch.parties.places .signers ++ ch.parties.places .new := by
    simp only [Parties.places, List.range_eq_range']; rw [← List.range'_append_1, zero_add]
  have hr : ch.parties.reshare = true := by rw [a.parties]
  rw [Parties.keyed, Parties.others, split, List.erase_append_left _ a.here, List.filter_append, List.filter_eq_nil_iff.2 fun k hk => by
      have : ¬ ch.parties.IsNew k := fun h => places_new h (List.mem_of_mem_erase hk)
      simp [hr, a.seated.old.1, this],
    List.filter_eq_self.2 fun k hk => by
      have : ch.parties.IsNew k := (List.mem_range'_1.1 hk).1
      simp [this], List.nil_append]
theorem skips {f : Field} (h : f.src = .new) (x) : Sized ch f x := fun _ c => absurd (h ▸ c) a.notNew
theorem hands {f : List Form} (x : Bytes) (h : x.length = Wire.len f * (ch.parties.places .new).length) :
    Sized ch (plain .handed f .signers .new) x := sized_handed fun _ => by rw [h, a.news]
theorem lengths {d} (h : Lengths d fs) (plain : ∀ f ∈ fs, f.route ≠ .handed) : List.Forall₂ (Sized ch) fs d := by
  have n : d.length = fs.length := by simpa using congrArg List.length h
  simpa [withFirst, n] using sized_of a.seated.old.1 h plain
end On
omit X in
theorem withFirst_gap {f : Field} : withFirst (f :: fs) [[]] = withFirst (f :: fs) [] := by simp [withFirst, List.replicate_succ]
omit X in
theorem withFirst_data {d : List Bytes} {k} (h : fs.length = d.length + k) : (withFirst fs d).data = d ++ List.replicate k [] := by
  simp [withFirst, h]
variable (w : Wide) (a : On σ pl s ch st old G sh)
include w a
theorem move_open (B : Box I pl.layout En σ) {s' : reshare.Reshare E}
    (hs : s'.prep.layout = pl.layout ∧ s'.channel.parties = s.channel.parties) (i : Usize) {d : alloc.vec.Vec _} {x} (hd : owned d.val = x)
    (few : x.length ≤ (keyFields En false σ.signers.length i).length) (hx : ch.party → List.Forall₂ (Sized ch)
      (keyFields En false σ.signers.length i) (withFirst (keyFields En false σ.signers.length i) x).data) :
    reshare.Reshare.opening I s' i d ⦃ R => RoundIs R ch (withFirst (keyFields En false σ.signers.length i) x) ⦄ := by
  unfold reshare.Reshare.opening prep.Prep.impl.layout
  simp only [bind_tc_ok, hs.1, hs.2]
  exact spec_bind (reshare_opening_spec w a.chan.fine B a.len) fun v hv => first_round w (a.len.1 ▸ hv) hd few hx
abbrev Moved (B : Box I pl.layout En σ) (R : KeyRun ω) (s : reshare.Reshare E) (ch : Chan) := Went (·.channel) (ReshareIs pl B R) ch s.channel
variable (hrun : ReshareRuns pl B R) (hK : Encapsulates K) (ready : ch.party → B.Ready r)
include hrun ready
section
include hK
theorem move_upload (own : ch.party → Below P s.mod_p.val (authValues sh)) (hp : PrepIs B ch 0 s.prep st.prep) (new : st.prep.listed = none)
    (hb : Began pl.layout s.prep.program none) (ht : TossesIs ch s.tosses 4 1 [] none)
    (hs : ch.party → st.coins.st ≠ none ∧ Seeds s.kem_seed st.kem) (ph : st.phase = .nonces) :
    reshare.Reshare.upload I s r ⦃ x => Moved B R s ch x (st.next calls expand K En ch l) ⦄ := by
  have big := usize_big
  have few := (B.shape .upload).1
  unfold reshare.Reshare.upload Making.next
  simp only [ph, a.chan.party, Std.lift, bind_tc_ok, Making.opening, Making.gap, a.gen, a.count, a.parts.1, Bool.false_eq_true, if_false]
  split
  · rename_i p
    refine spec_bind (derive_spec a.coins (hs p).1 _) fun c ⟨C, e, hC, _⟩ => spec_bind (erase_spec hC _) fun c' hC' => ?_
    rw [a.chan.sid] at e
    refine spec_bind (encapsulate_spec w hK a.chan p hC' a.oldIs a.newIs a.kind (by rw [a.parties]; exact ⟨a.quorum.2.2, le_rfl⟩)) fun x hx => ?_
    rcases hx.cases with ⟨x, mine, rfl, e1, hx⟩ | ⟨b, rfl, e1⟩ <;> replace e1 : encapsulate calls K ch (C.erase .dither) old st.new = _ := e1 <;>
      simp only [asks, bind_tc_ok, e, e1, ok_bind, err_bind]
    swap; · exact (spec_ok _).2 rfl
    refine spec_bind (prep_upload w B a.chan a.seated hC' (ready p) p hrun.1 (by rw [hrun.2.1]; decide) hp new) fun ⟨y, p'⟩ hy => ?_
    rw [hrun.2.1] at hy
    rcases Ends.cases hy with ⟨y, ⟨z, d⟩, e', e2, h1, h2, h3, h4⟩ | ⟨b, e', e2⟩ <;> dsimp only at e' <;> subst e' <;>
      replace e2 : st.prep.upload calls En ch (C.erase .dither) 3 = _ := e2 <;>
      simp only [asks, bind_tc_ok, e2, ok_bind, err_bind, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    have n : d.length = (En.fields .upload σ.signers.length).length + 1 := by simpa using congrArg List.length h4
    have ny : y.val.length = d.length := by rw [← show owned y.val = d from h1, owned, List.length_map]
    refine spec_bind (vec_append _ y (by simp [alloc.slice.Slice.into_vec]; omega)) fun ⟨u, _⟩ hu => ?_
    replace hu : u.val = [alloc.vec.Vec.new U8] ++ y.val := hu
    refine spec_bind (to_vec_spec' _ (fun _ => rfl) _) fun v hv => spec_bind (alloc.vec.Vec.push_spec u v (by simp [hu]; omega)) fun t ht' => ?_
    refine spec_bind (move_open w a B (by exact ⟨h2.1, rfl⟩) _ (x := [[]] ++ d ++ [mine.flatMap (·.1)]) ?_ (by simp [keyFields]; omega)
      fun _ => ?_) fun R hR => (spec_ok _).2 ⟨hR, ⟨old, G, sh, a.was, a.pre h2.1 hC'
        ⟨a.group, a.task, rfl, own, h2, h3, ht, fun _ => ⟨hx, (hs p).2⟩, rfl⟩⟩, rfl⟩
    · rw [ht', hu, ← show owned y.val = d from h1, ← hx.1]; simp [owned, hv]
    · rw [withFirst_data (k := 1) (by simp [keyFields]; omega), List.append_assoc]
      refine .cons (a.skips rfl _) (List.rel_append (a.lengths h4 fun f hf => ?_) (.cons (a.hands _ ?_) (.cons (a.skips rfl _) .nil)))
      · rcases List.mem_cons.1 hf with rfl | hf
        exacts [nofun, plain_fields B _ f hf]
      · rw [List.length_flatMap, List.map_congr_left (g := fun _ => 1568) fun x hx' => (hx.2.2.2 x hx').1, ← a.keyed, ← hx.2.2.1]
        simp [len, Form.len, Form.bytes, mul_comm]
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, -, h6, -⟩ := hp
    refine spec_bind (move_open w a B (by exact ⟨a.layout, rfl⟩) _ (x := [[]]) rfl (by simp [keyFields]) fun c => absurd c p) fun R hR =>
      (spec_ok _).2 ⟨withFirst_gap ▸ hR, ⟨old, G, sh, a.was, a.pre a.layout a.coins ⟨a.group, a.task, rfl, own,
        ⟨h1, h2, h3, h4, h5, by omega, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, by rwa [begun, if_neg p], ht,
        fun c => absurd c p, rfl⟩⟩, rfl⟩
end
omit hK in
theorem move_multiply (wide : ch.party → Below P s.mod_p.val (authValues sh) ∧ IntsAre s.wide.val st.wide ∧ size st.wide ≤ 2 ^ 61)
    (hp : PrepIs B ch 2 s.prep st.prep) (ours : Ours st.prep) (ht : TossesIs ch s.tosses 4 1 [] st.fourth)
    (h4 : ∃ l, st.fourth = some (l, 0) ∧ l.fields[0]? = some (commitments 1 .new .all))
    (hb : ∃ t ∈ s.stages, ReshareGoes pl B R (begun ch st.prep) t s.prep.program) (ph : st.phase = .key)
    (hl : Heard ch (keyFields En false σ.signers.length 2) L l) :
    reshare.Reshare.multiply I s r L ⦃ x => Moved B R s ch x (st.next calls expand K En ch l) ⦄ := by
  have big := usize_big
  have few := (B.shape .multiply).1
  unfold reshare.Reshare.multiply Making.next
  simp only [ph, a.chan.party, Std.lift, bind_tc_ok, Making.opening, a.gen, a.count, Bool.false_eq_true, if_false]
  split
  · rename_i p
    refine spec_bind (prep_multiply w B a.chan a.seated a.coins hl (ready p) p hp (by rw [hrun.2.1]; decide) ours rfl
      ⟨trivial, nofun, rfl⟩ (List.prefix_append ..)) fun ⟨y, p'⟩ hy => ?_
    rcases Ends.cases hy with ⟨y, ⟨z, d⟩, e', e2, h1, h2, h3, h5, h6, -, h7⟩ | ⟨b, e', e2⟩ <;> dsimp only at e' <;> subst e' <;>
      simp only [asks, bind_tc_ok, e2, ok_bind, err_bind, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    have n : d.length = (En.fields .multiply σ.signers.length).length := by simpa using congrArg List.length h7
    have ny : y.val.length = d.length := by rw [← show owned y.val = d from h1, owned, List.length_map]
    refine spec_bind (vec_append _ y (by simp [alloc.slice.Slice.into_vec]; omega)) fun ⟨u, _⟩ hu => ?_
    replace hu : u.val = [alloc.vec.Vec.new U8] ++ y.val := hu
    refine spec_bind (move_open w a B (by exact ⟨h2.1, rfl⟩) _ (x := [] :: d) ?_ (by simp [keyFields]; omega)
      fun _ => ?_) fun R hR => (spec_ok _).2 ⟨hR, ⟨old, G, sh, a.was, a.pre h2.1 a.coins
        ⟨a.group, a.task, rfl, wide, h2, ?_, ht, h4, ?_, rfl⟩⟩, rfl⟩
    · rw [hu, ← show owned y.val = d from h1]; simp [owned]
    · rw [withFirst_data (k := 0) (by simp [keyFields]; omega), List.replicate_zero, List.append_nil]
      exact .cons (a.skips rfl _) (a.lengths h7 (plain_fields B _))
    · unfold Ours; rwa [show z.listed = _ from h6]
    · simpa only [show p'.program = _ from h3, begun, show z.fresh = _ from h5] using hb
  · rename_i p
    obtain ⟨h1, h2, h3, h5, h6, h7, h8, -⟩ := hp
    exact spec_bind (move_open w a B (by exact ⟨a.layout, rfl⟩) _ (x := [[]]) rfl (by simp [keyFields]) fun c => absurd c p) fun R hR =>
      (spec_ok _).2 ⟨withFirst_gap ▸ hR, ⟨old, G, sh, a.was, a.pre a.layout a.coins ⟨a.group, a.task, rfl, wide,
        ⟨h1, h2, h3, h5, h6, fun _ => h7 le_rfl, fun _ => h8 (.inr p), by rw [if_neg p]; trivial⟩, ours, ht, h4, hb, rfl⟩⟩, rfl⟩
omit hrun ready
include hK
theorem move_dealt {mine x least Q t} (p : ch.party) (hs : SealedIs ch s.encapsulated mine ∧ Seeds s.kem_seed st.kem)
    (goes : Deals' R (reshare.program.ReshareProgram.dealt t) pl (some (x, least)) s.prep.program Q)
    (hl : Heard ch (keyFields En false σ.signers.length 1) L l) :
    reshare.Reshare.dealt I s t L ⦃ o => let keys := setKeys calls K ch st.kem st.ctx mine (l.tail 2)
      let f := st.coins.stream calls .early "wide" 0 []
      let out ch f := dealOut calls ch st.coins .new st.new (R.masks x least) (wideMasks calls f)
      (∃ z, o.1 = .Err z ∧ (keys = .error z ∨ ∃ key, keys = .ok { ch with key := key } ∧
        (f = .error z ∨ ∃ g, f = .ok g ∧ out { ch with key := key } g = .error z))) ∨
      ∃ key g y y' own' c b e v p', keys = .ok { ch with key := key } ∧ f = .ok g ∧ out { ch with key := key } g = .ok (y', own') ∧
        o = (.Ok y, { s with channel := c, kem_seed := b, encapsulated := e, wide := v, prep := { s.prep with program := p' } }) ∧
        ChannelIs c { ch with key := key } ∧ c.parties = s.channel.parties ∧ bytes y.val = y' ∧
        y'.length = 36197 * (ch.parties.places .new).length ∧
        (IntsAre v.val (wideMasks calls g) ∧ size (wideMasks calls g) ≤ 2 ^ 61) ∧ Q p' ⦄ := by
  unfold reshare.Reshare.dealt
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (ciphertexts_spec w hl p (a := commitments 1 .new .all :: commitments 3 .signers .signers ::
    En.fields .upload σ.signers.length) (by simp [keyFields]) (by rw [a.parties]) (a.chan.keys p).1) fun got ⟨hgot, lg⟩ => ?_
  refine spec_bind (set_keys_spec w hK a.chan p hs.1 a.kind _ _ (by simpa [← hs.2.1] using hs.2.2) (y := got.deref)
    (by rw [deref_val, lg, hs.1.2.2.1])) fun ⟨o, e', c⟩ ho => ?_
  rw [deref_val, deref_val, hs.2.1, a.ctx, hgot] at ho
  rcases ho.split with ⟨z, e, e1⟩ | ⟨_, ch', e, e1, hc, same, par⟩ <;> obtain rfl : o = _ := e <;>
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
  refine spec_bind (deal_spec w hc p a.coins a.newIs .New (by simp [sideOf, Parties.places, a.parties]) (by simpa using hm)
    (by simpa using hv.1) hv.2) fun o ho => ?_
  rcases ho.split with ⟨z, rfl, e3⟩ | ⟨⟨y, own⟩, ⟨y', own'⟩, rfl, e3, h⟩ <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 (.inl ⟨z, rfl, .inr ⟨_, e1, .inr ⟨_, e2, e3⟩⟩⟩)
  · exact (spec_ok _).2 (.inr ⟨key, f, y, y', own', c, _, e', v, p3, e1, e2, e3, by rw [← a.placement], hc, par, h.1,
      a.news ▸ h.2.2, hv, g3.2⟩)
include hrun
theorem move_deal {mine} (own : ch.party → Below P s.mod_p.val (authValues sh)) (hp : PrepIs B ch 1 s.prep st.prep)
    (hb : Began pl.layout s.prep.program (begun ch st.prep)) (ht : TossesIs ch s.tosses 4 1 [] none)
    (hs : ch.party → SealedIs ch s.encapsulated mine ∧ Seeds s.kem_seed st.kem) (hl : Heard ch (keyFields En false σ.signers.length 1) L l) :
    reshare.Reshare.deal I s L ⦃ x => Ends (fun Rd z => ∃ y, z.1 = .round y ∧ ChannelIs x.2.channel z.2.1 ∧ z.2.1.party = ch.party ∧
      RoundIs Rd z.2.1 y ∧ ReshareIs pl B R x.2 z.2.1 z.2.2 y.fields) x.1 (st.keys calls K En R ch l mine) ⦄ := by
  have old' := a.seated.old; have big := usize_big
  have dst := a.parts.2.2
  unfold Making.dst Making.gen at dst
  have gen : st.old.isNone = false := a.gen
  unfold reshare.Reshare.deal Making.keys Making.opening Making.dst Making.gen
  simp only [a.chan.party, gen, Bool.false_eq_true, if_false, a.placement]
  obtain ⟨h1, h2, h3, h4, h5, -, h6, h7⟩ := hp
  refine spec_bind (hrun.2.2 _ _ hb fun x hx => by
    by_cases p : ch.party
    · rw [begun, if_pos p] at hx; rw [if_pos p] at h7; cases hx; exact h7.1.2
    · rw [begun, if_neg p] at hx; cases hx) fun ⟨u, p0⟩ goes => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (tosses_keep w ht hl (i := 0#usize) rfl fun _ => .inl old'.1) fun t4 ht4 => ?_
  refine spec_bind (tosses_keep w h2 hl (i := 1#usize) (by rw [hrun.2.1]; rfl) fun _ => .inl old'.1) fun t ht' => ?_
  have hp' : PrepIs B ch 1 { s.prep with tosses := t } { st.prep with listed := some (l, 1) } := ⟨h1, ht', h3, h4, h5, by omega, h6, h7⟩
  have ours : Ours { st.prep with listed := some (l, 1) } := by rintro _ ⟨⟩ f hf; rw [hl.2.2] at hf; cases hf; rfl
  have four : ∃ l', some (l, 0) = some (l', 0) ∧ l'.fields[0]? = some (commitments 1 .new .all) := ⟨l, rfl, by rw [hl.2.2]; rfl⟩
  split
  swap
  · rename_i p
    rw [begun, if_neg p] at goes
    exact spec_bind (move_open w a B (by exact ⟨h1, rfl⟩) _ (x := []) rfl (by simp) fun h => absurd h p) fun Rd hR =>
      (spec_ok _).2 ⟨_, rfl, a.chan, rfl, a.count ▸ hR, old, G, sh, a.was, a.seated, a.parties, a.oldIs, a.quorum, a.newIs, a.ctx, rfl, h1, a.coins,
        a.group, a.task, rfl, fun h => absurd h p, ⟨h1, ht', h3, h4, h5, fun _ => nofun, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩,
        ours, ht4, four, ⟨u, rfl, by rw [begun, if_neg p]; exact goes⟩, by rw [a.count]; rfl⟩
  rename_i p
  rw [begun, if_pos p] at goes
  refine spec_bind (move_dealt w (s := { s with placement := pl, prep := { s.prep with program := p0, tosses := t }, tosses := t4 })
    { a with placement := rfl } hK p (hs p) goes hl) fun o ho => ?_
  rcases ho with ⟨z, e, h⟩ | ⟨key, f, y, y', own', c, b, e', v, p3, e1, e2, e3, rfl, hc, par, hy, ly, hv, go⟩
  · obtain ⟨o, s'⟩ := o
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    rcases h with e1 | ⟨c, e1, e2 | ⟨g, e2, e3⟩⟩
    · simp only [e1]; exact (spec_ok _).2 rfl
    · simp only [e1, e2, ok_bind]; exact (spec_ok _).2 rfl
    · simp only [e1, e2, e3, ok_bind]; exact (spec_ok _).2 rfl
  simp only [e1, e2, e3, asks, bind_tc_ok, ok_bind, Std.uncurry_apply_pair]
  refine spec_bind (prep_key w B hc a.seated a.coins hl (i := 2#usize) (p := { s.prep with tosses := t, program := p3 }) p hp' nofun
    (by rw [hrun.2.1]; decide) (List.prefix_append _ _)) fun ⟨o, p'⟩ ho => ?_
  rw [show (2#usize).val = 2 from rfl] at ho
  rcases ho.split with ⟨z, e, e4⟩ | ⟨d, ⟨p'', d'⟩, e, e4, g⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e4, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  have ld := g.2.2.2.2.2.length; have few := (B.shape .jointKey).1
  refine spec_bind (alloc.vec.Vec.push_spec d y (by
    rw [← List.length_map (f := fun x : alloc.vec.Vec U8 => bytes x.val), show d.val.map _ = d' from g.1, ld]; simp; omega)) fun d2 hd2 => ?_
  have a' : On σ pl { s with channel := c } { ch with key := key } st old G sh := { a with chan := hc }
  refine spec_bind (move_open w a' B (by exact ⟨g.2.1.1, rfl⟩) _ (x := d' ++ [y'])
    (by rw [hd2, ← show owned d.val = d' from g.1, ← hy]; simp [owned]) (by simp [keyFields, ld]) fun _ => ?_)
    fun Rd hR => (spec_ok _).2 ⟨_, rfl, hc, rfl, a.count ▸ hR, old, G, sh, a.was, a.seated, a.parties, a.oldIs, a.quorum, a.newIs, a.ctx, rfl,
      g.2.1.1, a.coins, a.group, a.task, rfl, fun _ => ⟨own p, hv⟩, g.2.1, ?_, ht4, four, ⟨u, rfl, ?_⟩, by rw [a.count]; rfl⟩
  · rw [withFirst_data (k := 0) (by simp [keyFields, ld]), List.replicate_zero, List.append_nil]
    refine List.rel_append (a'.lengths (fs := { tossing' 1 .all .all with newEntry := [] } :: En.fields .jointKey _) g.2.2.2.2.2
      fun f hf => ?_) (.cons (a'.hands _ (ly.trans (by simp [len, Form.len, Form.mod, bitsOf_P, bitsOf_q]))) .nil)
    rcases List.mem_cons.1 hf with rfl | hf
    exacts [nofun, plain_fields B _ f hf]
  · show ∀ x ∈ p''.listed, _; rw [g.2.2.2.2.1]; exact ours
  · show ReshareGoes pl B R (begun _ p'') u p'.program
    rw [begun, if_pos p, g.2.2.1, g.2.2.2.1]; exact go
end Refine.MoulinUnaided.Wire
