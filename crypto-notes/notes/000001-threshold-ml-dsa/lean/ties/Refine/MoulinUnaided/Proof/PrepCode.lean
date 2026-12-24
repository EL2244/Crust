import Refine.MoulinUnaided.Proof.PrepHand
/-! # src/prep.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {Ly} (B : Box I Ly En σ)
  {n : channel.Channel} {ch : Chan} (hn : ChannelIs n ch) (hs : Seated ch σ) {c C} (hc : CoinsIs c C) {p : prep.Prep E} {s : Prep ε}
  {L : channel.Landed} {l : Landed} {fs : List Field} (hl : Heard ch fs L l)
include w
theorem prep_new (hb : Begins Ly B.nf) : prep.Prep.new I Ly ⦃ p => PrepIs B ch 0 p .start ∧ Began Ly p.program none ⦄ := by
  obtain ⟨q, e⟩ := hb.1
  simp only [prep.Prep.new, e, toss.Tosses.new, Prog.layout_clone, secret_new, bind_tc_ok]
  exact spec.ret ⟨⟨rfl, ⟨rfl, rfl, rfl, nofun, nofun⟩, by simp [bytes, Prep.start]; rfl, rfl, .none, by simp, fun _ => rfl,
    by simp [Prep.start]⟩, e⟩
include hn hs
theorem prep_opening {x} (hx : program.Program.pending p.program ⦃ v => Holding v.val x ⦄) (few : x.length ≤ 2 ^ 24) :
    prep.Prep.pending I p n ⦃ v => Holding v.val (Prep.pending calls ch x) ⦄ ∧
      prep.Prep.opening I p n ⦃ r => RoundIs r ch (Prep.opening calls ch x) ⦄ := by
  have one : prep.Prep.pending I p n ⦃ v => Holding v.val (Prep.pending calls ch x) ⦄ := by
    unfold prep.Prep.pending
    refine spec_bind hx fun v hv => ?_
    simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
      Std.uncurry_apply_pair]
    exact spec_bind (pad_openings_spec w hn (x := v.slice) hv (by omega)) fun z hz => spec.ret hz
  refine ⟨one, ?_⟩
  unfold prep.Prep.opening channel.Round.new
  refine spec_bind one fun v hv => ?_
  have len : (Prep.pending calls ch x).length = x.length := by simp [Prep.pending, Chan.pad]
  have lv : v.len.val = x.length := by simp [hv.length, len]
  simp only [secret_deref, Std.lift, bind_tc_ok]
  refine spec_bind (values_spec _) fun f hf => spec_bind (write_values_p (x := v.deref) (by simpa using hv) (by rw [w]; omega))
    fun y hy => spec.ret ⟨⟨by simp [alloc.slice.Slice.into_vec, hf.1, hv.length, len, Prep.opening], by simp [Prep.opening], ?_,
      by simp [alloc.slice.Slice.into_vec, hf.2]⟩, by simp [owned, alloc.slice.Slice.into_vec, hy, Prep.opening], .cons (fun _ c => ?_) .nil⟩
  · simp only [Prep.opening, List.mem_singleton, forall_eq]
    exact ⟨by simp [Field.values], by simp [Field.values], by simpa [Field.values] using (sane_small (by omega)).2, fun _ => rfl,
      fun _ _ e => by cases e⟩
  · simp only [Field.values] at c
    simp [Field.values, Field.sent, c, Field.entryOf, packMod, Form.len, Form.mod, len]
theorem prep_products {i : Usize} (h : PrepIs B ch 3 p s) (hl : Heard ch fs L l) (hf : En.fields .multiply σ.signers.length <+: fs.drop i)
    {Q : Prep ε → program.Program → Prop} (go : ∀ s' y z, s.takeProducts En ch l i = .ok s' → Holds B.nf B.np En.shown.length
      (if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none) y z (l.values P i) →
      program.Program.take_products p.program y z ⦃ Q s' ⦄) :
    prep.Prep.take_products I p n L i ⦃ r => Ends (fun _ s' => PrepIs B ch 4 r.2 { s' with products := [] } ∧ Q s' r.2.program ∧
      s'.fresh = s.fresh ∧ s'.listed = s.listed) r.1 (s.takeProducts En ch l i) ⦄ := by
  obtain ⟨lay, tos, seed, prod, fst, lis, non, rest⟩ := h
  obtain ⟨f, b, f0, src, dst, route, -⟩ := B.first
  have came := came_of hs hl hf
  obtain ⟨at', fits⟩ := came.fits 0 f f0
  have lt : i.val < l.fields.length := (List.getElem?_eq_some_iff.1 at').1
  have fine := (hl.1.fields.fine f (List.mem_of_getElem? at')).2.2.2.2 _ _ route
  simp only [Field.common, route, Nat.add_zero] at fits
  have vals := values_p w hl.1 lt (by
    have := fine.2.2.1 _ (.head _); rw [fits.1]; simp [Form.len, Form.mod, bitsOf_P]; omega)
  have shown : (l.values P i).length = En.shown.length := (pack_read count_P fits).1
  unfold prep.Prep.take_products Prep.takeProducts at *
  rw [hn.party]
  by_cases hp : ch.party
  swap
  · simp only [hp, Bool.false_eq_true, if_false, secret_deref, secret_new, bind_tc_ok] at go ⊢
    have none : p.products.val = [] := by simpa [non (.inr hp), Holding, nats] using prod
    refine spec_bind vals fun v hv => spec_bind (go s _ v.deref rfl ⟨by simpa using hv, shown, by simpa using none⟩) fun q hq =>
      spec.ret ⟨⟨lay, tos, seed, rfl, fst, fun _ => lis (by decide), fun _ => rfl, by simp [hp]⟩, hq, rfl, rfl⟩
  simp only [hp, if_true] at go rest ⊢
  obtain ⟨⟨rn, fr⟩, np, eng⟩ := rest
  obtain ⟨e, x, e1, e2, is⟩ := eng (by decide)
  simp only [e1, e2, asks, due, ok_bind, secret_new, bind_tc_ok, Std.uncurry_apply_pair] at go ⊢
  refine spec_bind (B.projected e x L l i is came) fun ⟨r, e'⟩ hr => ?_
  rcases hr.either with ⟨_, x', rfl, em, is'⟩ | ⟨a, rfl, em⟩ <;> simp only [em, asks, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair] at go ⊢
  swap
  · exact spec.ret rfl
  obtain ⟨old, place, signers, -⟩ := hs.old
  have own := (hl.2.1.2 i f at').2 hp
  simp only [Field.own, route, dst, Parties.places, List.mem_range, place, if_true] at own
  rw [List.getD_eq_getElem _ _ (by simpa [← signers] using place), List.getElem_map, List.getElem_range] at own
  have most : (En.held ch.place σ.signers.length).length ≤ 2 ^ 28 := fine.2.2.1 _ (.tail _ (List.mem_map.2 ⟨_, by simpa [← signers] using place, rfl⟩))
  refine spec_bind (private_spec w hl.1 lt) fun y hy => ?_
  have ly : y.val.length ≤ 2 ^ 31 := by rw [← bytes_length, hy, own.1]; simp [Form.len, Form.mod, bitsOf_P]; omega
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (read_into_p y (v := []) rfl (by rw [w]; omega) (by rw [w]; simp; omega)) fun u hu => ?_
  rw [hy, List.nil_append] at hu
  refine spec_bind (senders_count hl.1 at') fun m hm => ?_
  rw [src, hl.2.1.1, Parties.places, List.length_range, signers] at hm
  rw [show p.layout.held n.place m = Ly.held n.place m by rw [lay]]
  refine spec_bind (B.held n.place m (by rw [hm, ← signers]; omega)) fun held ⟨cov, _⟩ => ?_
  rw [hn.place, hm] at cov
  refine spec_bind (handed_in B (p := { p with engine := some e' }) lay cov hu (pack_read count_P own).1 most prod (np trivial)) ?_
  rintro ⟨_, _, _, _, _, v, _⟩ ⟨⟨⟩, hv, lv⟩
  simp only [secret_deref, bind_tc_ok]
  rw [← signers] at hv lv
  refine spec_bind vals fun z hz => spec_bind (go _ v.deref z.deref rfl ⟨by simpa using hz, shown, fr, lv, by simpa using hv⟩) fun q hq =>
    spec.ret ⟨⟨lay, tos, seed, rfl, fst, fun _ => lis (by decide), fun _ => rfl, ?_⟩, hq, rfl, rfl⟩
  simp only [hp, if_true]
  exact ⟨⟨rn, fr⟩, nofun, fun _ => ⟨_, _, rfl, rfl, is'⟩⟩
include hc
theorem prep_upload {r} (ready : B.Ready r) (hp : ch.party) (hb : Begins Ly B.nf) (few : Ly.tosses.val ≤ 4) (h : PrepIs B ch 0 p s)
    (new : s.listed = none) : prep.Prep.upload I p r n c ⦃ x => Ends (fun y z => owned y.val = z.2 ∧ PrepIs B ch 1 x.2 z.1 ∧
      Began Ly x.2.program (begun ch z.1) ∧ Lengths z.2 (commitments Ly.tosses.val .signers .signers :: En.fields .upload σ.signers.length))
      x.1 (s.upload calls En ch C Ly.tosses.val) ⦄ := by
  obtain ⟨lay, tos, seed, prod, fst, -, non, rest⟩ := h
  simp only [hp, if_true] at rest
  rw [rest.1, new] at tos
  unfold prep.Prep.upload Prep.upload Prep.draws
  refine spec_bind (tosses_draw w hn hp hc tos (by omega)) fun ⟨r1, t⟩ h1 => ?_
  rcases h1.either with ⟨y, ⟨y', rnds⟩, rfl, e1, hy, ly, lr, tos'⟩ | ⟨a, rfl, e1⟩ <;>
    simp only [e1, asks, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, vec_clone, Prog.layout_clone, channel.Channel.round]
  swap
  · exact spec.ret rfl
  refine spec_bind (engine_spec hc _) fun r2 h2 => ?_
  rw [hn.next] at h2
  rcases h2.either with ⟨d, f, rfl, e2, hd⟩ | ⟨a, rfl, e2⟩ <;> simp only [e2, asks, ok_bind, err_bind, bind_tc_ok]
  swap
  · exact spec.ret rfl
  have seat : σ = ⟨ch.parties.signers, ch.place, ch.crs⟩ := hs.1.symm
  refine spec_bind (B.upload r _ d f ready lay (by rw [seat, ← hn.parties, ← hn.place, ← hn.crs]; rfl) hd) fun ⟨e, u, v⟩ ⟨is, hu, hv⟩ => ?_
  obtain ⟨sized, nf⟩ := B.sizes.1 f
  have most := (B.shape .upload).1
  have count := Lengths.count sized
  rw [← hu, owned, List.length_map] at count
  refine spec_bind (entries_spec y u (by simp only at count most; omega)) fun ⟨z, _⟩ hz => ?_
  obtain ⟨q, eq⟩ := hb.2 v _ (decide (n.place = 0#usize)) hv nf
  have zero : decide (n.place = 0#usize) = decide (ch.place = 0) := by rw [← hn.place]; simp [UScalar.eq_equiv]
  simp only [lay, eq, bind_tc_ok, Std.uncurry_apply_pair]
  subst seat
  refine spec.ret ⟨by rw [hz, hy, hu], ⟨rfl, new ▸ tos', seed, prod, fst, nofun, fun _ => non (.inl nofun), ?_⟩, ?_, ?_⟩
  · simp only [hp, if_true]
    exact ⟨⟨lr, nf⟩, nofun, fun _ => ⟨_, _, rfl, rfl, is⟩⟩
  · simp only [begun, hp, if_true]
    exact ⟨v, hv, zero ▸ eq⟩
  · refine List.cons_eq_cons.2 ⟨?_, sized⟩
    simp only at hy
    rw [← hy, bytes_length, ly]
    simp [commitments, plain, len, Form.len, Form.bytes, Nat.mul_comm]
include hl
theorem prep_key {i : Usize} (hp : ch.party) (h : PrepIs B ch 1 p s) (kept : s.listed ≠ none) (some' : 1 ≤ Ly.tosses.val)
    (hf : En.fields .upload σ.signers.length <+: fs.drop i) : prep.Prep.key I p n c L i ⦃ x => Ends (fun y z =>
      owned y.val = z.2 ∧ PrepIs B ch 2 x.2 z.1 ∧ x.2.program = p.program ∧ z.1.fresh = s.fresh ∧ z.1.listed = s.listed ∧
      Lengths z.2 (tossing' 1 .signers .signers :: En.fields .jointKey σ.signers.length)) x.1 (s.key calls En ch C l i) ⦄ := by
  obtain ⟨lay, tos, seed, prod, fst, -, non, rest⟩ := h
  simp only [hp, if_true] at rest
  obtain ⟨⟨rn, fr⟩, -, eng⟩ := rest
  obtain ⟨e, x, e1, e2, is⟩ := eng (by decide)
  unfold prep.Prep.key Prep.key Prep.draws
  simp only [e1, e2, asks, due, ok_bind, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, channel.Channel.round]
  refine spec_bind (tosses_opening tos (i := 1#u8) ⟨le_rfl, by simp; omega⟩) fun y hy => spec_bind (engine_spec hc _) fun r2 h2 => ?_
  rw [hn.next] at h2
  rcases h2.either with ⟨d, f, rfl, e3, hd⟩ | ⟨a, rfl, e3⟩ <;> simp only [e3, asks, ok_bind, err_bind, bind_tc_ok]
  swap
  · exact spec.ret rfl
  refine spec_bind (key_pad_spec w hn B hp hs.old.2.1) fun kp hkp =>
    spec_bind (B.jointKey e x L l i d f kp _ is (came_of hs hl hf) hd hkp) fun ⟨u, e'⟩ ⟨is', hu⟩ => ?_
  have sized := B.sizes.2.1 x l i f ((ch.parties.others .signers ch.place).map fun j =>
    (ch.shared calls "prep" [le 2 ch.next, ch.dg] j, decide (j < ch.place)))
  have most := (B.shape .jointKey).1
  have count := Lengths.count sized
  rw [← hu, owned, List.length_map] at count
  refine spec_bind (entries_spec y u (by simp only at count most; omega)) fun ⟨z, _⟩ hz => spec.ret ⟨by rw [hz, hy, hu]; rfl,
    ⟨lay, tos, seed, prod, fst, fun _ => kept, fun _ => non (.inl nofun), ?_⟩, rfl, rfl, rfl, List.cons_eq_cons.2 ⟨?_, sized⟩⟩
  · simp only [hp, if_true]
    exact ⟨⟨rn, fr⟩, nofun, fun _ => ⟨_, _, rfl, rfl, is'⟩⟩
  · exact opening_length tos (by omega)
theorem prep_multiply {r f} (ready : B.Ready r) (hp : ch.party) (h : PrepIs B ch 2 p s) (some' : 1 ≤ Ly.tosses.val)
    (ours : Ours s) (h0 : fs[0]? = some f)
    (toss1 : f.Lists ∧ f.src ≠ .new ∧ f.entry = [.bytes 64]) (hf : En.fields .jointKey σ.signers.length <+: fs.drop 1) :
    prep.Prep.multiply I p r n c L ⦃ x => Ends (fun y z => owned y.val = z.2 ∧ PrepIs B ch 3 x.2 z.1 ∧ x.2.program = p.program ∧
      z.1.fresh = s.fresh ∧ z.1.listed = s.listed ∧ z.1.rnds = s.rnds ∧ Lengths z.2 (En.fields .multiply σ.signers.length)) x.1
      (s.multiply calls En ch C l) ⦄ := by
  have toss := coin_spec w hn hs hl h.2.1 (h.2.2.2.2.2.1 le_rfl) ours h0 toss1 (i := 1#u8) ⟨le_rfl, by simp; omega, by decide⟩
  obtain ⟨lay, tos, seed, prod, fst, lis, non, rest⟩ := h
  simp only [hp, if_true] at rest
  obtain ⟨⟨rn, fr⟩, -, eng⟩ := rest
  obtain ⟨e, x, e1, e2, is⟩ := eng (by decide)
  unfold prep.Prep.multiply Prep.multiply Prep.draws
  refine spec_bind toss fun r1 h1 => ?_
  rcases h1.either with ⟨t, _, rfl, e0, rfl⟩ | ⟨a, rfl, e0⟩ <;> simp only [UScalar.ofNatCore_val_eq] at e0 <;>
    simp only [e0, e1, e2, asks, due, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair, channel.Channel.round]
  swap
  · exact spec.ret rfl
  refine spec_bind (engine_spec hc _) fun r2 h2 => ?_
  rw [hn.next] at h2
  rcases h2.either with ⟨d, f, rfl, e3, hd⟩ | ⟨a, rfl, e3⟩ <;> simp only [e3, asks, ok_bind, err_bind, bind_tc_ok]
  swap
  · exact spec.ret rfl
  refine spec_bind (B.multiply e x r L l 1#usize t d f is ready (came_of hs hl hf) hd) fun ⟨r3, e'⟩ h3 => ?_
  rcases h3.either with ⟨⟨u, v⟩, ⟨x', d', v'⟩, rfl, e4, is', hu, hv⟩ | ⟨a, rfl, e4⟩ <;> simp only [UScalar.ofNatCore_val_eq] at e4 <;>
    simp only [e4, asks, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair]
  swap
  · exact spec.ret rfl
  obtain ⟨sized, np⟩ := B.sizes.2.2.1 e _ _ _ _ _ _ is e4
  refine spec.ret ⟨hu, ⟨lay, tos, seed, hv, fst, fun _ => lis le_rfl, by simp [hp], ?_⟩, rfl, rfl, rfl, rfl, sized⟩
  simp only [hp, if_true]
  exact ⟨⟨rn, fr⟩, fun _ => np, fun _ => ⟨_, _, rfl, rfl, is'⟩⟩
/-- Round i of the final check. Round 0 follows the program, and each later round follows the one before. -/
theorem prep_final {r v} (ready : ch.party → B.Ready r) (three : 3 ≤ Ly.tosses.val) {i : Usize}
    (ours : Ours s)
    (h : i.val = 0 ∧ PrepIs B ch 4 p s ∧ B.Weighed p.program v ∨ ∃ k, i.val = k + 1 ∧ k < 4 ∧ FinalIs B ch k v p s fs) :
    prep.Prep.final_check I p i r n c L ⦃ x => Ends (fun y z => RoundIs y ch z.2.2 ∧ CoinsIs x.2.2 z.2.1 ∧
      FinalIs B ch i.val v x.2.1 z.1 z.2.2.fields ∧ z.1.listed = s.listed) x.1 (s.finalCheck calls En ch C l v i.val) ⦄ := by
  obtain ⟨old, -, signers, -⟩ := hs.old
  have count : n.parties.signers.len.val = ch.parties.signers.length := by simpa using (PartiesAre.mk hn.parties hn.fine).signers
  have close {Lq : layout.Layout} (lay : Lq = Ly) {d : alloc.vec.Vec (alloc.vec.Vec U8)} {x} (hd : owned d.val = x)
      (few : x.length ≤ (Prep.checkFields En σ.signers.length i).length) (sized : ch.party → List.Forall₂ (Sized ch)
        (Prep.checkFields En σ.signers.length i) (withFirst (Prep.checkFields En σ.signers.length i) x).data) {β} {k : _ → Result β} {Q}
      (go : ∀ R, RoundIs R ch (withFirst (Prep.checkFields En σ.signers.length i) x) → k R ⦃ Q ⦄) :
      (do let v ← rounds.final_check I i Lq n.parties.signers.len; let R ← channel.Round.with_first v d; k R) ⦃ Q ⦄ := by
    rw [lay]
    refine spec_bind (final_check_fields w hn.fine B ⟨count.trans (signers ▸ rfl), count.symm⟩) fun v hv => ?_
    rw [count, signers] at hv
    exact spec_bind (first_round w hv hd few sized) go
  have opened (k : U8) (hk : k.val = 2 ∨ k.val = 3) {q : prep.Prep E} {j} (h : PrepIs B ch j q s) (two : 2 ≤ j)
      (e : fs = [tossing' k.val .signers .signers]) := coin_spec w hn hs hl h.2.1 (h.2.2.2.2.2.1 two) ours (f := tossing' k.val .signers .signers)
    (by rw [e]; rfl) ⟨trivial, nofun, rfl⟩ (i := k) (by omega)
  have opening (k : U8) (hk : k.val = 2 ∨ k.val = 3) {q : prep.Prep E} {j} (h : PrepIs B ch (j + 1) q s) (hp : ch.party) :
      toss.Tosses.opening q.tosses k ⦃ y => owned (alloc.slice.Slice.into_vec (Array.make 1#usize [y]).to_slice).val = [s.rnds.getD (k.val - 1) []] ∧
        Lengths [s.rnds.getD (k.val - 1) []] [tossing' k.val .signers .signers] ⦄ := by
    have rn := h.2.2.2.2.2.2.2
    simp only [hp, if_true, Nat.add_one_ne_zero, if_false] at rn
    have := rn.1.1
    refine spec_mono (tosses_opening h.2.1 ⟨by omega, by omega⟩) fun y hy => ⟨by simp [owned, alloc.slice.Slice.into_vec, hy],
      List.cons_eq_cons.2 ⟨opening_length h.2.1 (by omega), rfl⟩⟩
  unfold prep.Prep.final_check Prep.finalCheck
  refine spec_bind (B.shed p.program) fun q hq => ?_
  rw [hn.party, signers]
  obtain ⟨k, hk, h, weighed, kept, ef⟩ : ∃ k, k = [4, 4, 5, 5, 6].getD i.val 0 ∧ PrepIs B ch k { p with program := q } s ∧
      (i.val ≤ 1 → B.Weighed q v) ∧ (ch.party ∧ i.val = 3 → s.first ≠ none) ∧
      (i.val = 0 ∨ i.val ≤ 4 ∧ fs = Prep.checkFields En σ.signers.length (i.val - 1)) := by
    rcases h with ⟨e, h, u⟩ | ⟨k, e, lt, -, h, -, u, f, g⟩
    · exact ⟨4, by rw [e]; rfl, h, fun _ => hq _ u, by omega, .inl e⟩
    · refine ⟨_, ?_, h, fun c => hq _ (u (by omega)), fun c => f ⟨c.1, by omega⟩, .inr ⟨by omega, by rw [g, e]; rfl⟩⟩
      rw [e]; interval_cases k <;> rfl
  have h' := h
  obtain ⟨lay, tos, seed, prod, fst, lis, non, rest⟩ := h'
  have two : 4 ≤ k := by 
    have : i.val ≤ 4 := by omega
    rw [hk]; interval_cases i.val <;> decide
  have listed := lis (by omega)
  have none := non (.inl (by omega))
  by_cases one : i.val = 1
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq one
    obtain rfl : k = 4 := hk
    have ef : fs = [tossing' 2 .signers .signers] := (ef.resolve_left nofun).2
    simp only [if_true, prep.Prep.commit, LawfulMonad.bind_assoc, one]
    refine spec_bind (opened 2#u8 (.inl rfl) h (by decide) ef) fun r1 h1 => ?_
    obtain ⟨pub, ep⟩ := B.public
    rcases h1.either with ⟨t, _, rfl, e0, rfl⟩ | ⟨a, rfl, e0⟩ <;> simp only [UScalar.ofNatCore_val_eq] at e0 <;>
      simp only [e0, asks, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair, toss.Coin.impl.sum, hn.party]
    swap
    · exact spec.ret rfl
    by_cases hp : ch.party
    swap
    · simp only [hp, Bool.false_eq_true, if_false, show p.layout = Ly from lay, ep, bind_tc_ok, asks, Std.uncurry_apply_pair]
      refine spec_bind (erase_spec hc _) fun c' hc' => close rfl (x := []) rfl (Nat.zero_le _) (fun c => absurd c hp) fun R hR =>
        spec.ret ⟨hR, hc', ⟨by decide, ⟨rfl, tos, rfl, prod, fst, fun _ => listed, fun _ => none, by simp [hp]⟩, ours, nofun, by simp, rfl⟩, rfl⟩
    simp only [hp, if_true] at rest
    obtain ⟨rn, -, eng⟩ := rest
    obtain ⟨e, x, e1, e2, is⟩ := eng (by decide)
    simp only [hp, if_true, show p.engine = some e from e1, e2, asks, due, ok_bind, bind_tc_ok, Std.uncurry_apply_pair,
      channel.Channel.round, Prep.draws, LawfulMonad.bind_assoc]
    refine spec_bind (engine_spec hc _) fun r2 h2 => ?_
    rw [hn.next] at h2
    rcases h2.either with ⟨d, f, rfl, e3, hd⟩ | ⟨a, rfl, e3⟩ <;>
      simp only [e3, asks, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair, LawfulMonad.bind_assoc]
    swap
    · exact spec.ret rfl
    refine spec_bind (B.commit e x r t q v d f is (ready hp) (weighed le_rfl) hd) fun ⟨r3, e'⟩ h3 => ?_
    rcases h3.either with ⟨u, ⟨x', d'⟩, rfl, e4, is', hu⟩ | ⟨a, rfl, e4⟩ <;>
      simp only [e4, asks, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair, show p.layout = Ly from lay, ep]
    swap
    · exact spec.ret rfl
    have sized := B.sizes.2.2.2.1 _ _ _ _ _ e4
    refine spec_bind (erase_spec hc _) fun c' hc' => close rfl hu (Lengths.count sized).le
      (fun _ => sized_of old sized (B.plain _)) fun R hR =>
      spec.ret ⟨hR, hc', ⟨by decide, ⟨rfl, tos, rfl, prod, fst, fun _ => listed, fun _ => none, ?_⟩, ours, nofun, by simp, rfl⟩, rfl⟩
    simp only [hp, if_true]
    exact ⟨rn, nofun, fun _ => ⟨_, _, rfl, rfl, is'⟩⟩
  rw [if_neg (fun e => one (by rw [e]; rfl)), if_neg one]
  have most : i.val ≤ 4 := by omega
  by_cases hp : ch.party
  swap
  · simp only [hp, Bool.false_eq_true, if_false, not_false_eq_true, if_true]
    exact close lay (x := []) rfl (Nat.zero_le _) (fun c => absurd c hp) fun R hR => spec.ret ⟨hR, hc,
      ⟨most, ⟨lay, tos, seed, prod, fst, fun _ => listed, fun _ => none, by simp [hp]⟩, ours, fun e => weighed (by omega),
        fun c => absurd c.1 hp, rfl⟩, rfl⟩
  simp only [hp, if_true, not_true_eq_false, if_false, prep.Prep.check_at_signer] at rest ⊢
  obtain ⟨rn, -, eng⟩ := rest
  obtain e | e | e | e : i.val = 0 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq e
    obtain rfl : k = 4 := hk
    simp only [if_true, e, LawfulMonad.bind_assoc, Std.lift, bind_tc_ok]
    refine spec_bind (opening 2#u8 (.inl rfl) h hp) fun y ⟨hy, ly⟩ => ?_
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    exact close lay hy le_rfl (fun _ => sized_of old ly (by simp [Prep.checkFields, tossing', plain])) fun R hR =>
      spec.ret ⟨hR, hc, ⟨by decide, h, ours, fun _ => weighed (by decide), by simp, rfl⟩, rfl⟩
  · obtain rfl : i = 2#usize := UScalar.eq_of_val_eq e
    obtain rfl : k = 5 := hk
    have ef : fs = En.fields .commit σ.signers.length := (ef.resolve_left nofun).2
    simp only [show (2#usize = 0#usize) = False by decide, if_false, if_true, e, LawfulMonad.bind_assoc, Std.lift, bind_tc_ok, reduceCtorEq]
    refine spec_bind (opening 3#u8 (.inr rfl) h hp) fun y ⟨hy, ly⟩ => ?_
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    refine close lay hy le_rfl (fun _ => sized_of old ly (by simp [Prep.checkFields, tossing', plain])) fun R hR =>
      spec.ret ⟨hR, hc, ⟨by decide, ⟨lay, tos, seed, prod, .some (ef ▸ hl), fun _ => listed, fun _ => none, ?_⟩, ours, nofun, by simp, rfl⟩, rfl⟩
    simp only [hp, if_true]
    exact ⟨rn, nofun, fun _ => eng (by decide)⟩
  · obtain rfl : i = 3#usize := UScalar.eq_of_val_eq e
    obtain rfl : k = 5 := hk
    have ef : fs = [tossing' 3 .signers .signers] := (ef.resolve_left nofun).2
    obtain ⟨en, x, e1, e2, is⟩ := eng (by decide)
    obtain ⟨l₀, e5⟩ := Option.ne_none_iff_exists'.1 (kept ⟨hp, rfl⟩)
    obtain ⟨L₀, e6, heard⟩ : ∃ L₀, p.first = some L₀ ∧ Heard ch (En.fields .commit σ.signers.length) L₀ l₀ := by
      rw [e5] at fst
      generalize e : p.first = o at fst
      cases fst
      exact ⟨_, rfl, ‹_›⟩
    simp only [show (3#usize = 0#usize) = False by decide, show (3#usize = 2#usize) = False by decide, if_false, if_true, e,
      prep.Prep.respond, LawfulMonad.bind_assoc, show (3 = 0) = False by decide, show (3 = 2) = False by decide]
    refine spec_bind (opened 3#u8 (.inr rfl) h (by decide) ef) fun r1 h1 => ?_
    rcases h1.either with ⟨t, _, rfl, e0, rfl⟩ | ⟨a, rfl, e0⟩ <;> simp only [UScalar.ofNatCore_val_eq] at e0 <;>
      simp only [e0, show p.engine = some en from e1, e2, e5, e6, asks, due, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair,
        LawfulMonad.bind_assoc]
    swap
    · exact spec.ret rfl
    refine spec_bind (B.respond en x L₀ l₀ 0#usize t is (came_of hs heard List.prefix_rfl)) fun ⟨r3, e'⟩ h3 => ?_
    rcases h3.either with ⟨u, ⟨x', d'⟩, rfl, e4, is', hu⟩ | ⟨a, rfl, e4⟩ <;> simp only [UScalar.ofNatCore_val_eq] at e4 <;>
      simp only [e4, asks, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair]
    swap
    · exact spec.ret rfl
    have sized := B.sizes.2.2.2.2 _ _ _ _ _ e4
    refine close lay hu (Lengths.count sized).le (fun _ => sized_of old sized (B.plain _)) fun R hR =>
      spec.ret ⟨hR, hc, ⟨by decide, ⟨lay, tos, seed, prod, .none, fun _ => listed, fun _ => none, ?_⟩, ours, nofun, by simp, rfl⟩, rfl⟩
    simp only [hp, if_true]
    exact ⟨rn, nofun, fun _ => ⟨_, _, rfl, rfl, is'⟩⟩
  · obtain rfl : i = 4#usize := UScalar.eq_of_val_eq e
    obtain rfl : k = 6 := hk
    have ef : fs = En.fields .respond σ.signers.length := (ef.resolve_left nofun).2
    obtain ⟨en, x, e1, e2, is⟩ := eng (by decide)
    simp only [show (4#usize = 0#usize) = False by decide, show (4#usize = 2#usize) = False by decide,
      show (4#usize = 3#usize) = False by decide, if_false, e, show (4 = 0) = False by decide, show (4 = 2) = False by decide,
      show (4 = 3) = False by decide, show p.engine = some en from e1, e2, asks, due, ok_bind, bind_tc_ok, Std.uncurry_apply_pair,
      LawfulMonad.bind_assoc]
    refine spec_bind (B.check en x r L l 0#usize is (ready hp) (came_of hs hl (by rw [ef]; exact List.prefix_rfl))) fun r3 h3 => ?_
    rcases h3.either with ⟨_, _, rfl, e4, -⟩ | ⟨a, rfl, e4⟩ <;> simp only [UScalar.ofNatCore_val_eq] at e4 <;>
      simp only [e4, asks, ok_bind, err_bind, bind_tc_ok, Std.uncurry_apply_pair]
    swap
    · exact spec.ret rfl
    refine close lay (x := []) rfl (Nat.zero_le _) (fun _ => .cons (fun _ _ => by simp [echo, Field.entryOf]) .nil) fun R hR =>
      spec.ret ⟨hR, hc, ⟨by decide, ⟨lay, tos, seed, prod, fst, fun _ => listed, fun _ => none, ?_⟩, ours, nofun, by simp, rfl⟩, rfl⟩
    simp only [hp, if_true]
    exact ⟨rn, nofun, nofun⟩
omit hn hs hc hl
include B in
/-- What the coordinator hands out, for a round whose fields are those of the engine among others that hold no products. -/
theorem prep_hand_out {g : Gather} {m : Usize} {x : Slice U64} (hp : p.layout = Ly) (hm : m.val = σ.signers.length) (pos : 0 < m.val)
    (few : m.val ≤ 128) (hx : nats x.val = g.products) (hg : g.parties.signers.length = m.val) (sole : ∀ f ∈ g.fields, ∀ a b, f.route = .products a b →
      (En.fields .multiply m)[0]? = some f) : Hands g (En.handOut m g.products) ∧
      prep.Prep.hand_out I p m x ⦃ v => List.Forall₂ (fun x y => Holding x.val y) v.val (En.handOut m g.products) ⦄ := hand_out_spec B hp hm pos few hx sole
end Refine.MoulinUnaided.Wire
