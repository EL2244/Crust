import Refine.MoulinUnaided.Proof.ReshareOpen
/-! # src/reshare.rs: the program, the final check and the load -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
  {B : Box I pl.layout En σ} {R : KeyRun ω} {K : Kem} {expand : Rho → Mat} {s : reshare.Reshare E} {ch : Chan} {st : Making ε ω}
  {old : Com} {G : Group} {sh : Auth} {L : channel.Landed} {l : Landed} {fs : List Field} {r : crs.Crs}
variable (w : Wide) (a : On σ pl s ch st old G sh)
  (wide : ch.party → Below P s.mod_p.val (authValues sh) ∧ IntsAre s.wide.val st.wide ∧ size st.wide ≤ 2 ^ 61)
/-- The values of the load: the weighted share less its masks, and the masks of s₁ less the wide integers. -/
def loadValues (ch : Chan) (st : Making ε ω) (sh : Auth) (x : KeyKept) : List Fp :=
  let v := x.1.first false (wideOf st.wide) (ch.parties.weight Fp ch.place • sh)
  List.ofFn (authValues (v .load)) ++ List.ofFn (wideValues (v .conv))
omit X in
theorem loadValues_length (x) : (loadValues ch st sh x).length = 7196 := by
  rw [loadValues, List.length_append, List.length_ofFn, List.length_ofFn]
include w a wide
theorem move_loading (p : ch.party) {y x} (hy : MovedKeeps (roleOf ch).2 y x) : reshare.Reshare.loading I s y ⦃ o =>
    bytes o.1.val = packMod (ch.pad calls "load" [ch.dg, ch.parties.lw calls] (loadValues ch st sh x)) ∧
      ∃ b c, o.2 = { s with mod_p := b, wide := c } ⦄ := by
  have big := usize_big
  have old' := a.seated.old
  unfold reshare.Reshare.loading
  refine spec_bind key_macs fun i hi => spec_bind Refine.MoulinUnaided.wide_spec fun j hj => spec_bind (Usize.add_spec (by omega)) fun _ _ => ?_
  simp only [secret_new, secret_deref, bind_tc_ok]
  refine spec_bind (lagrange_p w a.chan old'.2.2.2 (a.chan.place ▸ old'.2.1)) fun f hf => ?_
  refine spec_bind (loads.1 _ _ _ _ _ _ _ _ hf (by simpa using (wide p).1) hy.2.2) fun v hv => ?_
  have lv := hv.length
  refine spec_bind (secret_extend _ fclone _ _ (by simp)) fun v1 hv1 => ?_
  refine spec_bind (converts.1 _ _ x.1 false (ch.parties.weight Fp ch.place • sh) _ (wideOf st.wide) hy.1
    (by rw [wide_of]; simpa using (wide p).2.1) (by rw [wide_of]; exact (wide p).2.2)) fun u hu => ?_
  have lu := hu.length
  rw [with_capacity_val, List.nil_append, deref_val] at hv1
  refine spec_bind (secret_extend _ fclone _ _ (by rw [hv1, deref_val]; omega)) fun v2 hv2 => ?_
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
    Std.uncurry_apply_pair]
  have all : Holding v2.val (loadValues ch st sh x) := by
    rw [hv2, hv1, deref_val, loadValues, show x.1.first false (wideOf st.wide) (ch.parties.weight Fp ch.place • sh) .load =
      ch.parties.weight Fp ch.place • sh - x.1.1 by simp [KeyingShare.first, Field.of], ← a.chan.place]
    exact (Holding.of hv).append (a.chan.place ▸ Holding.of hu)
  refine spec_bind (pad_loading_spec w a.chan all (by rw [loadValues_length]; norm_num) old'.2.2.2) fun z hz => ?_
  exact spec_bind (write_padded w hz (by rw [loadValues_length]; norm_num)).1 fun t ht => (spec_ok _).2 ⟨ht, _, _, rfl⟩
theorem move_load {x} (hy : ∃ y ∈ s.kept, MovedKeeps (roleOf ch).2 y x) (seed : bytes s.prep.next_seed.val = st.prep.seed) :
    reshare.Reshare.load I s ⦃ o => Moved B R s ch o (pure (st.convert calls ch x)) ⦄ := by
  obtain ⟨y, e, hy⟩ := hy
  have big := usize_big
  have spec : st.convert calls ch x = (withFirst [toAll 7196] (if ch.party then
      [packMod (ch.pad calls "load" [ch.dg, ch.parties.lw calls] (loadValues ch st sh x))] else []), { st with phase := .convert x }) := by
    rw [← loadValues_length (ch := ch) (st := st) (sh := sh) x]
    simp only [Making.convert, a.gen, a.parts.2.1, Bool.false_eq_true, if_false, loadValues]
  have rest {b c} {d : alloc.vec.Vec _} (hd : owned d.val = if ch.party then
      [packMod (ch.pad calls "load" [ch.dg, ch.parties.lw calls] (loadValues ch st sh x))] else []) : (do
      let o ← mac.Rows.elements y.seed (Array.repeat 4#usize moulin_core.field.F3.ZERO).to_slice
      let f ← rounds.loading
      let r ← channel.Round.with_first (alloc.slice.Slice.into_vec (Array.make 1#usize [f]).to_slice) d
      ok (core.result.Result.Ok r, { s with
        phase := .Load, mod_p := b, wide := c, kept := none, loaded := some y.loaded, conversion := some y.conversion, claim := some o })) ⦃ o => Moved B R s ch o (pure (st.convert calls ch x)) ⦄ := by
    obtain ⟨S, hS, es⟩ := hy.2.1
    refine spec_bind ((combine 4 3 _ _ S 0 _ hS (KeyEnd.zero_elts 4#usize)).2 le_rfl) fun o ho => spec_bind (fixed_fields w a.chan.fine).1 fun f hf => ?_
    rw [spec]
    refine spec_bind (first_round w (fs := [toAll 7196]) hf hd (by split_ifs <;> simp) fun p => ?_) fun Rd hR => (spec_ok _).2
      ⟨hR, ⟨old, G, sh, a.was, a.pre a.layout a.coins ⟨a.group, a.task, seed, rfl, ⟨_, rfl, hy.1⟩,
        ⟨o, rfl, 3, S, _, ho, fun i y => by rw [es i]; exact ⟨rfl, rfl⟩⟩, ⟨_, rfl, hy.2.2⟩, rfl⟩⟩, rfl⟩
    rw [if_pos p]
    exact .cons (loadValues_length (ch := ch) (st := st) (sh := sh) x ▸ sized_all a.seated.old.1 _ _ _ _) .nil
  unfold reshare.Reshare.load
  simp only [show s.kept = some y from e, asks, bind_tc_ok, Std.uncurry_apply_pair, a.chan.party, Std.lift]
  split
  · rename_i p
    simp only [LawfulMonad.bind_assoc]
    refine spec_bind (move_loading w (s := { s with kept := none }) { a with } wide p hy) fun ⟨v, s'⟩ ⟨hv, b, c, e'⟩ => ?_
    obtain rfl : s' = _ := e'
    simp only [Std.uncurry_apply_pair, LawfulMonad.bind_assoc]
    refine spec_bind (alloc.vec.Vec.push_spec _ v (by simp; omega)) fun d hd => ?_
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    exact rest (by rw [if_pos p, hd, ← show bytes v.val = _ from hv]; rfl)
  · rename_i p
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    exact rest (by rw [if_neg p]; rfl)
variable (hrun : ReshareRuns pl B R) (ready : ch.party → B.Ready r)
include hrun ready
theorem move_final {x v} {i : Usize} (hy : ∃ y ∈ s.kept, MovedKeeps (roleOf ch).2 y x) (hl : Heard ch fs L l) (ours : Ours st.prep)
    (h : i.val = 0 ∧ PrepIs B ch 4 s.prep st.prep ∧ B.Weighed s.prep.program v ∨ ∃ j, i.val = j + 1 ∧ FinalIs B ch j v s.prep st.prep fs) :
    reshare.Reshare.final_check I s i r L ⦃ y => Moved B R s ch y (st.final calls En ch l i.val x v) ⦄ := by
  have five : prep.CHECK_ROUNDS.val = 5 := by unfold prep.CHECK_ROUNDS; rfl
  unfold reshare.Reshare.final_check Making.final
  split
  · rw [if_pos (by scalar_tac)]
    exact move_load w a wide hy (h.elim (·.2.1.2.2.1) fun ⟨_, _, h⟩ => h.2.1.2.2.1)
  rw [if_neg (by scalar_tac)]
  refine spec_bind (prep_final w B a.chan a.seated a.coins hl ready (by rw [hrun.2.1]) ours (h.imp_right fun ⟨j, e, h⟩ =>
    ⟨j, e, by have := h.1; scalar_tac, h⟩)) fun ⟨o, p, c⟩ ho => (spec_ok _).2 ?_
  rcases ho.split with ⟨z, e, e'⟩ | ⟨Rd, ⟨p', c', R'⟩, e, e', ho⟩ <;> obtain rfl : o = _ := e <;> rw [e']
  · rfl
  · exact ⟨ho.1, ⟨old, G, sh, a.was, a.pre ho.2.2.1.2.1.1 ho.2.1 ⟨a.group, a.task, ⟨i, rfl, rfl⟩, wide, ho.2.2.1, hy⟩⟩, rfl⟩
theorem move_run {t c T} (ht : s.stages = some t) (hc : s.fourth = some c) (hl : Heard ch fs L l) (ours : Ours st.prep)
    (hp : PrepIs B ch 4 s.prep st.prep) (h : Walks (reshare.program.ReshareProgram.stage · · c) (fun s p x => B.Weighed p x.2 ∧
      reshare.program.ReshareProgram.keep s p ⦃ y => MovedKeeps (roleOf ch).2 y x.1 ⦄) T t s.prep.program) :
    reshare.Reshare.run_program I s r L ⦃ y => Moved B R s ch y (st.proceed calls En ch l T) ⦄ := by
  unfold reshare.Reshare.run_program
  simp only [ht, hc, asks, bind_tc_ok, Std.uncurry_apply_pair]
  rcases T with (e | ⟨x, v⟩) | ⟨x, next⟩ <;> refine spec_bind h fun ⟨o, t', p⟩ ho => ?_
  · obtain rfl : o = _ := ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · obtain ⟨e, h1, h2⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_false]
    exact spec_bind h2 fun y hy => move_final w
      (s := { s with prep := { s.prep with program := p }, fourth := some c, stages := none, kept := some y }) { a with } wide hrun ready
      ⟨y, rfl, hy⟩ hl ours (.inl ⟨rfl, hp, h1⟩)
  · obtain ⟨e, h1, h2, h3⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    exact spec_bind (prep_opening w a.chan a.seated (p := { s.prep with program := p }) h2 h1).2 fun Rd hR => (spec_ok _).2
      ⟨hR, ⟨old, G, sh, a.was, a.pre a.layout a.coins ⟨a.group, a.task, rfl, wide, hp, ours, c, rfl, _, rfl, h1, t', rfl, h3⟩⟩, rfl⟩
theorem move_test {c n next} (hc : s.fourth = some c) (hl : Heard ch (dealFields .new n) L l) (ours : Ours st.prep)
    (hp : PrepIs B ch 4 s.prep st.prep) (ph : st.phase = .dealTest next) (h : Pends (reshare.program.ReshareProgram.stage · · c)
      (fun s p x => B.Weighed p x.2 ∧ reshare.program.ReshareProgram.keep s p ⦃ y => MovedKeeps (roleOf ch).2 y x.1 ⦄) next (6 + n)
      s.stages s.prep.program) : reshare.Reshare.test_dealt I s r L ⦃ y => Moved B R s ch y (st.next calls expand K En ch l) ⦄ := by
  obtain ⟨few, t, ht, h⟩ := h
  have := a.newIs.2
  have news : (ch.parties.places .new).length = st.new.N := by simp [Parties.places, a.parties]
  unfold reshare.Reshare.test_dealt Making.next
  simp only [ph]
  refine spec_bind (com_numbers w a.newIs).1 fun i hi => spec_bind (test_degree_spec w hl (by rw [hi, news]; exact this.2.2.1)
    (news ▸ this.2.2.2.1)) fun o ho => ?_
  rcases (hi ▸ ho).split with ⟨z, rfl, e⟩ | ⟨_, _, rfl, e, -⟩ <;> simp only [e, asks, bind_tc_ok, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  exact spec_bind (receive_test_spec w hl (fun _ => a.seated.old.1) h) fun p hp' =>
    move_run w (s := { s with prep := { s.prep with program := p } }) { a with } wide hrun ready ht hc hl ours hp hp'
omit hrun ready in
theorem move_start (hp : PrepIs B ch 3 s.prep st.prep) (ours : Ours st.prep) (ht : TossesIs ch s.tosses 4 1 [] st.fourth)
    (h4 : ∃ l, st.fourth = some (l, 0) ∧ l.fields[0]? = some (commitments 1 .new .all))
    (goes : ∃ t ∈ s.stages, ReshareGoes pl B R (begun ch st.prep) t s.prep.program) (ph : st.phase = .products)
    (hl : Heard ch (keyFields En false σ.signers.length 3) L l) :
    reshare.Reshare.start_program I s L ⦃ o => Ends (fun Rd z => ∃ y, z.1 = .round y ∧ ChannelIs o.2.channel z.2.1 ∧ z.2.1.party = ch.party ∧
      RoundIs Rd z.2.1 y ∧ ReshareIs pl B R o.2 z.2.1 z.2.2 y.fields) o.1 (st.step calls expand K En R ch l) ⦄ := by
  obtain ⟨l₀, e₀, f₀⟩ := h4
  obtain ⟨t, et, goes⟩ := goes
  unfold reshare.Reshare.start_program Making.step
  simp only [ph, e₀, due, ok_bind, a.gen, a.parts.2.2, Bool.false_eq_true, if_false, and_false, show s.stages = some t from et]
  refine spec_bind (tosses_open w a.chan (e₀ ▸ ht) hl rfl trivial (fun _ => .inl a.seated.old.1) (fun f hf j hj => ?_) (i := 4#u8)
    (by simp)) fun o ho => ?_
  · obtain rfl : f = _ := Option.some.inj (hf.symm.trans f₀)
    exact ⟨hj, ite_self _⟩
  rcases ho.split with ⟨z, rfl, e⟩ | ⟨c, _, rfl, e, rfl⟩ <;> replace e : toss calls ch.sid l₀ 0 0 l 0 4 = _ := e <;>
    simp only [e, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  refine spec_bind (prep_products w B a.chan a.seated (i := 1#usize) hp hl List.prefix_rfl (Q := fun s' p =>
    let mine := if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none
    WalksFirst (reshare.program.ReshareProgram.stage · · c) (fun s p x => B.Weighed p x.2 ∧
      reshare.program.ReshareProgram.keep s p ⦃ y => MovedKeeps (role mine).2 y x.1 ⦄) (R.run mine (l.values P 1) (coinOf c)) t p)
    fun s' y z e h => goes _ y z _ c (started_eq e) h) fun ⟨o, p⟩ ho => ?_
  rw [show (1#usize).val = 1 from rfl] at ho
  rcases ho.split with ⟨z, e, e'⟩ | ⟨_, s', e, e', h1, h, -, h3⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e', asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  dsimp only at h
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
  have lp : (Prep.pending calls (ch.tossed calls g) x).length = x.length := by simp [Prep.pending, Chan.pad]
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (prep_opening w hn a.seated (p := { p with program := p2 }) g2 g1).1 fun v hv => spec_bind (test_round_spec w hn.fine
    (v := Prep.pending calls (ch.tossed calls g) x) (by simpa using hv) (by omega) .New fun _ c => absurd c a.notNew) fun Rd hR => (spec_ok _).2
      ⟨_, rfl, hn, rfl, hR, old, G, sh, a.was,
      a.pre h1.1 a.coins ⟨a.group, a.task, rfl, wide, h1, by unfold Ours at ours ⊢; rw [← h3] at ours; exact ours, c, rfl, _, rfl, ?_⟩⟩
  rw [lp, Nat.add_sub_cancel' three]
  exact ⟨g1, t', rfl, g3⟩
end Refine.MoulinUnaided.Wire
