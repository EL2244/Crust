import Refine.GlazeSamples.Proof.Setup.Base
/-! # Rounds 1 to 9 of a party -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)
section
variable [X : glaze_lasting_samples.Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ} {c : setup.Run E} {r : Run ε ω}
/-- A round of the engine ends with the message of the next round, on the parts that it changed. -/
theorem went_send (w : Wide) (sg : σ.signers = r.ask.indices) (h : RunIs B c r) (hr : r.round < 9) {sid dg n} (hn : ChannelIs n { r.ch with sid := sid, dg := dg, task := none })
    (k : Usize) {j} (hj : j = r.round + 1) (hk : k.val = j) {d data} (hd : owned (alloc.vec.Vec.val d) = data)
    (sized : List.Forall₂ (Sized r.ch) (Shape.fields r.ask En j) data) {co C la la' dr key t rnds cm cm' p s m m' seen v v'}
    (coins : CoinsIs co C ∧ bytes (Std.Array.val la) = la' ∧ Option.Rel DrawsIs dr key)
    (tos : TossesIs r.ch t 4 2 rnds r.listed ∧ rnds.length = 2 ∧ text cm = cm' ∧ cm'.length = 256)
    (prep : p.layout = L ∧ (j ≤ 4 → PrepIs B r.ch j p s ∧ (2 ≤ j → Ours s)) ∧ (j ≤ 3 → Began L p.program (begun r.ch s)) ∧
      (j = 4 → ∃ x ∈ m, ∃ y ∈ m', Awaited B c.request.shape r.ask (r.ch.place = 0) p.program x y) ∧
      (5 ≤ j ∧ j ≤ 8 → ∃ w ∈ seen, FinalIs B r.ch (j - 5) w p s (Shape.fields r.ask En j)))
    (kept : Option.Rel (KeptIs r.ask (r.ch.place = 0)) v v') :
    setup.Run.send I { c with channel := n, coins := co, later := la, draws := dr, prep := p, tosses := t, commitments := cm, made := m, kept := v } k d ⦃ x =>
      Went B c.request r.round x (.ok ({ r with
        ch := { r.ch with sid := sid, dg := dg, task := none }, coins := C, later := la', key := key, prep := s, rnds := rnds, commitments := cm', made := m',
        seen := seen, kept := v' }.send calls En j data)) ⦄ := by
  subst hj
  obtain ⟨-, party, seat, ps, -⟩ := h.channel
  refine spec_mono (send_spec' w B sg (ch := { r.ch with sid := sid, dg := dg, task := none }) (by exact h.request.1) (by exact prep.1) hn party ps k d hd (hk ▸ sized)) ?_
  rintro _ ⟨y, n', rfl, hy, h1, h2⟩
  rw [hk] at hy h2
  refine ⟨⟨y, rfl, hy⟩, fun _ => message_length (ch := { r.ch with sid := sid, dg := dg, task := none }) party sized, rfl, h.round.1, fun i hi => ?_⟩
  have t3 := h.tosses.2.2.1; have e := h.ends; have cl := h.columns
  rw [if_pos (by omega)] at t3
  rw [if_pos (by omega), if_pos (by omega)] at cl
  exact {
    request := h.request, round := ⟨hi, by show r.round + 1 ≤ 23; omega⟩, channel := ⟨h1, party, seat, ps, fun c => (c rfl).elim⟩, waiting := fun _ => ⟨h2, rfl⟩
    pairs := h.pairs, coins := ⟨coins.1, nofun, coins.2⟩
    tosses := ⟨tos.1, by rw [if_neg (by simp)]; exact tos.2.1, by rw [if_pos (by show r.round + 1 < 11; omega)]; exact t3, tos.2.2.1, fun _ => tos.2.2.2⟩
    prep := ⟨prep.1, prep.2.1, nofun, fun c => prep.2.2.1 c.2, prep.2.2.2⟩
    kept := ⟨kept, h.kept.2⟩
    lifted := ⟨h.lifted.1, h.lifted.2.1, fun c => absurd (show r.round + 1 = 10 from c) (by omega)⟩
    share := ⟨h.share.1, fun c => absurd (show 11 ≤ r.round + 1 from c) (by omega), h.share.2.2.1, h.share.2.2.2.1, fun c => absurd (show 13 ≤ r.round + 1 from c.1) (by omega)⟩
    ends := ⟨e.1, fun _ => e.2.1 (by omega), fun c => absurd (show 11 ≤ r.round + 1 from c.1) (by omega), fun c => absurd (show 11 ≤ r.round + 1 from c.1) (by omega),
      fun c => absurd (show 11 ≤ r.round + 1 from c.1) (by omega)⟩
    columns := ⟨cl.1, cl.2.1, by rw [if_pos (by show r.round + 1 < 20; omega)]; exact cl.2.2.1, by rw [if_pos (by show r.round + 1 < 21; omega)]; exact cl.2.2.2⟩
    weights := ⟨h.weights.1, h.weights.2.1, h.weights.2.2.1, fun c => absurd (show 21 ≤ r.round + 1 from c) (by omega)⟩
    mac := fun c => absurd (show 22 ≤ r.round + 1 from c) (by omega) }
end
variable [X : glaze_lasting_samples.Ext] [Arith.Laws] [Streams.Laws] [Links.Laws] {G : Trees.Grown} {K : Keys.Fns} [Transfers.Laws G] [Wide.Laws] [Packed.Laws] [Tags.Joins] [Share.Laws] [Keys.Laws K] [Tie.Weights] [Tie.Ties] [Tie.Tests]
  {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ} {c : setup.Run E} {r : Run ε ω}
  (w : Wide) (sg : σ.signers = r.ask.indices) (h : RunIs B c r) {n : moulin_mpc.channel.Channel} {M : moulin_mpc.channel.Landed} {l : Landed}
  (hn : ChannelIs n (r.ch.absorb calls l)) (hl : Heard r.ch (Shape.fields r.ask En r.round) M l)
include w sg h hn hl
set_option maxHeartbeats 1000000 in
theorem engine_runs {plan} (st : Stages B c.request.shape r.ask plan) (crs) (ready : Stocks crs L σ.crs σ.signers → B.Ready crs) (hr : r.round < 9) :
    Runs (setup.Run.engine I { c with channel := n } crs c.request.shape M)
      ({ r with ch := r.ch.absorb calls l }.engine calls En plan (Stocks crs L σ.crs σ.signers) l).run (Went B c.request r.round) := by
  obtain ⟨sid, dg, ech⟩ := absorb_eq calls r.ch l
  rw [ech] at hn ⊢
  obtain ⟨-, party, seat, ps, -⟩ := h.channel
  have N : σ.signers.length = r.ask.N := by simp [sg, Ask.indices]
  have hs : Seated { r.ch with sid := sid, dg := dg, task := none } σ := seat
  obtain ⟨begins, three, goes⟩ := st
  obtain ⟨lay, p4, p0, p3, pm, pf⟩ := h.prep
  obtain ⟨tos, rn, ls, cm, cl⟩ := h.tosses
  obtain ⟨co, cs, la, dr⟩ := h.coins
  have add (a b : Usize) (hab : a.val + b.val ≤ 100) := spec_imp_exists (Usize.add_spec (x := a) (y := b) (by have := big32; omega))
  unfold setup.Run.engine Run.engine moulin_mpc.prep.Prep.impl.layout
  simp only [bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (holds_spec' w crs n.crs_seed _ c.prep.layout ⟨0, 0, [], σ.signers, [], []⟩
    (by simpa [partiesOf, ← seat.old.2.2.1] using congrArg (·.signers) hn.parties)) fun b hb => ?_)
  rw [lay, hn.crs, show ({ r.ch with sid := sid, dg := dg, task := none } : Chan).crs = σ.crs from congrArg (·.crs) seat.1] at hb
  rw [GlazeLasting.check_eq]
  cases b
  · rw [need_no fun s => by simpa using hb.2 s]
    simp only [asks, bind_tc_ok, if_false]; exact Glaze.Runs.ok rfl
  have rd := ready (hb.1 rfl)
  rw [need_ok (p := Stocks crs L σ.crs σ.signers) (hb.1 rfl)]
  simp only [asks, bind_tc_ok, if_true]
  obtain e | e | e | e | e : r.round = 0 ∨ r.round = 1 ∨ r.round = 2 ∨ r.round = 3 ∨ 4 ≤ r.round := by omega
  · rw [if_pos e]; simp only [h.round.1.trans e]
    rw [e] at p4; rw [if_pos e] at rn; rw [if_pos (by omega)] at ls
    refine Glaze.Runs.step (spec_mono (derive_spec co (cs e) _) fun c1 ⟨C, e1, hC, _⟩ => ?_)
    rw [hn.sid] at e1
    simp only [secret_deref, secret_new, bind_tc_ok, e1, engined_ok]
    refine Glaze.Runs.step (spec_mono (Streams.Laws.draws_new _ _) fun d hd => ?_)
    rw [la, hn.sid] at hd
    refine Glaze.Runs.step (spec_mono (tosses_drawn hn party hC (a := 4) (k := 2) (by rw [rn, ls] at tos; exact tos) (by omega)) fun ⟨y, t⟩ hy => ?_)
    rw [show List.range' 4 2 = [4, 5] from rfl] at hy
    rcases y with y | y <;> rcases e2 : tossing calls _ C [4, 5] with z | ⟨z, rnds⟩ <;> simp only [e2, Wire.Ends] at hy <;>
      simp only [asks, from_engine, bind_tc_ok, Std.uncurry_apply_pair, engined_ok, engined_error]
    swap
    · exact Glaze.Runs.ok (congrArg _ (congrArg _ hy))
    refine Glaze.Runs.step (spec_mono (prep_upload w B hn hs hC rd party begins (by omega) (p4 (by omega)).1 (p0 e)) fun ⟨u, p⟩ hu => ?_)
    rw [three] at hu
    rcases u with u | u <;> rcases e3 : Prep.upload calls En _ C r.prep 3 with z' | ⟨s, dd⟩ <;> simp only [e3, Wire.Ends] at hu <;>
      simp only [asks, from_engine, bind_tc_ok, Std.uncurry_apply_pair, engined_ok, engined_error]
    swap
    · exact Glaze.Runs.ok (congrArg _ (congrArg _ hu))
    obtain ⟨i, ei, hi⟩ := add 0#usize 1#usize (by simp)
    simp only [ei, bind_tc_ok]
    refine Glaze.Runs.some (went_send w sg h hr hn i (j := 1) (by omega) (by simpa using hi) hu.1 (sized_lengths seat (by rw [N] at hu; exact hu.2.2.2) ?_)
      ⟨hC, by simp [bytes]; rfl, .some hd⟩ ⟨ls ▸ hy.2.2.2, hy.2.2.1, hy.1, by rw [← hy.1, bytes_length, hy.2.1]⟩
      ⟨hu.2.1.1, fun _ => ⟨hu.2.1, nofun⟩, fun _ => hu.2.2.1, nofun, by omega⟩ h.kept.1)
    intro f hf
    exact (List.mem_cons.1 hf).elim (· ▸ nofun) fun m => B.plain .upload f (N ▸ m)
  · rw [if_neg (show ¬ r.round = 0 by omega), if_pos e]; simp only [h.round.1.trans e]
    rw [e] at p4 hl; rw [if_neg (by omega)] at rn
    obtain ⟨h1, h2, h3, h4, h5, -, h6, h7⟩ := (p4 (by omega)).1
    have hl' : Heard { r.ch with sid := sid, dg := dg, task := none } (commitments 3 .signers .signers :: En.fields .upload σ.signers.length) M l := N ▸ hl
    refine Glaze.Runs.step (spec_mono (tosses_keep w h2 hl (i := 0#usize) (by rw [three]; rfl) fun _ => .inl seat.old.1) fun t ht => ?_)
    have hp' : PrepIs B r.ch 1 { c.prep with tosses := t } { r.prep with listed := some (l, 0) } := ⟨h1, ht, h3, h4, h5, by omega, h6, h7⟩
    refine Glaze.Runs.step (spec_mono (prep_key w B hn hs co hl' (i := 1#usize) party hp' nofun (by omega) List.prefix_rfl) fun ⟨u, p⟩ hu => ?_)
    rw [show (1#usize).val = 1 from rfl] at hu
    rcases u with u | u <;> rcases e3 : Prep.key calls En _ r.coins { r.prep with listed := some (l, 0) } l 1 with z' | ⟨s, dd⟩ <;> simp only [e3, Wire.Ends] at hu <;>
      simp only [asks, from_engine, bind_tc_ok, Std.uncurry_apply_pair, engined_ok, engined_error]
    swap
    · exact Glaze.Runs.ok (congrArg _ (congrArg _ hu))
    obtain ⟨i, ei, hi⟩ := add 1#usize 1#usize (by simp)
    simp only [ei, bind_tc_ok]
    refine Glaze.Runs.some (went_send w sg h hr hn i (j := 2) (by omega) (by simpa using hi) hu.1 (sized_lengths seat (by rw [N] at hu; exact hu.2.2.2.2.2) ?_)
      ⟨co, la, dr⟩ ⟨tos, rn, cm, cl (by omega)⟩ ⟨hu.2.1.1, fun _ => ⟨hu.2.1, fun _ => ?_⟩, fun _ => ?_, nofun, by omega⟩ h.kept.1)
    · intro f hf
      exact (List.mem_cons.1 hf).elim (· ▸ nofun) fun m => B.plain .jointKey f (N ▸ m)
    · show ∀ x ∈ s.listed, _
      rw [hu.2.2.2.2.1]; rintro _ ⟨⟩ f hf; rw [hl'.2.2] at hf; cases hf; rfl
    · simpa only [hu.2.2.1, begun, hu.2.2.2.1] using p3 (by omega)
  · rw [if_neg (show ¬ r.round = 0 by omega), if_neg (show ¬ r.round = 1 by omega), if_pos e]; simp only [h.round.1.trans e]
    rw [e] at p4 hl; rw [if_neg (by omega)] at rn
    obtain ⟨hp, ours⟩ := p4 (by omega)
    have hl' : Heard { r.ch with sid := sid, dg := dg, task := none } (tossing' 1 .signers .signers :: En.fields .jointKey σ.signers.length) M l := N ▸ hl
    refine Glaze.Runs.step (spec_mono (prep_multiply w B hn hs co hl' rd party hp (by omega) (ours le_rfl) rfl ⟨trivial, nofun, rfl⟩ List.prefix_rfl) fun ⟨u, p⟩ hu => ?_)
    rcases u with u | u <;> rcases e3 : Prep.multiply calls En _ r.coins r.prep l with z' | ⟨s, dd⟩ <;> simp only [e3, Wire.Ends] at hu <;>
      simp only [asks, from_engine, bind_tc_ok, Std.uncurry_apply_pair, engined_ok, engined_error]
    swap
    · exact Glaze.Runs.ok (congrArg _ (congrArg _ hu))
    obtain ⟨i, ei, hi⟩ := add 2#usize 1#usize (by simp)
    simp only [ei, bind_tc_ok]
    refine Glaze.Runs.some (went_send w sg h hr hn i (j := 3) (by omega) (by simpa using hi) hu.1 (sized_lengths seat (by rw [N] at hu; exact hu.2.2.2.2.2.2) ?_)
      ⟨co, la, dr⟩ ⟨tos, rn, cm, cl (by omega)⟩ ⟨hu.2.1.1, fun _ => ⟨hu.2.1, fun _ => ?_⟩, fun _ => ?_, nofun, by omega⟩ h.kept.1)
    · exact fun f m => B.plain .multiply f (N ▸ m)
    · unfold Ours at ours ⊢; rw [hu.2.2.2.2.1]; exact ours le_rfl
    · simpa only [hu.2.2.1, begun, hu.2.2.2.1] using p3 (by omega)
  · rw [if_neg (show ¬ r.round = 0 by omega), if_neg (show ¬ r.round = 1 by omega), if_neg (show ¬ r.round = 2 by omega), if_pos e]; simp only [h.round.1.trans e]
    rw [e] at p4 hl; rw [if_neg (by omega)] at rn
    obtain ⟨hp, ours⟩ := p4 (by omega)
    have hb := p3 (by omega)
    have hl' : Heard { r.ch with sid := sid, dg := dg, task := none } (En.fields .multiply σ.signers.length) M l := N ▸ hl
    refine Glaze.Runs.step (spec_mono (prep_products w B hn hs (i := 0#usize) hp hl' List.prefix_rfl (Q := fun s' p =>
      setup.program.«open» c.request.shape p ⦃ x => Alike (fun m y => y.1.length = 143360 + 3 * 8203 ∧ x.2.pending ⦃ v => Holding v.val y.1 ⦄ ∧
        Awaited B c.request.shape r.ask (r.ch.place = 0) x.2 m y.2) x.1 (plan s'.fresh s'.products (r.ch.place = 0) (l.values P 0)) ⦄)
      fun s' y z e1 hh => goes _ _ _ _ y z _ ?_ (by rw [if_pos party] at hh; exact hh)) fun ⟨o, p⟩ ho => ?_)
    · have : s'.fresh = r.prep.fresh := by
        unfold Prep.takeProducts at e1
        rw [if_pos party] at e1
        rcases e2 : Wire.due r.prep.engine with _ | x <;> simp only [e2, Wire.ok_bind, err_bind, reduceCtorEq] at e1
        rcases e3 : En.projected x l (0#usize).val with _ | x <;> simp only [e3, Wire.ok_bind, err_bind, reduceCtorEq] at e1
        cases e1; rfl
      rw [begun, if_pos party] at hb; rwa [this]
    rw [show (0#usize).val = 0 from rfl] at ho
    rcases o with o | o <;> rcases e3 : r.prep.takeProducts En _ l 0 with z | s' <;> simp only [e3, Wire.Ends] at ho <;>
      simp only [asks, from_engine, bind_tc_ok, Std.uncurry_apply_pair, engined_ok, engined_error]
    swap
    · exact Glaze.Runs.ok (congrArg _ (congrArg _ ho))
    refine Glaze.Runs.step (spec_mono ho.2.1 fun ⟨o', p'⟩ h' => ?_)
    rcases o' with m | m <;> rcases e4 : plan s'.fresh s'.products (r.ch.place = 0) (l.values P 0) with z | ⟨x, next⟩ <;> simp only [e4, Alike] at h' <;>
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, tested_ok, tested_error]
    swap
    · exact Glaze.Runs.ok (congrArg _ h')
    refine Glaze.Runs.step (spec_mono (prep_opening w hn hs (p := { p with program := p' }) h'.2.1 (by rw [h'.1]; norm_num)).2 fun R hR => ?_)
    obtain ⟨i, ei, hi⟩ := add 3#usize 1#usize (by simp)
    simp only [ei, bind_tc_ok]
    refine Glaze.Runs.some (went_send w sg h hr hn i (j := 4) (p := { p with program := p' }) (by omega) (by simpa using hi) hR.data ?_
      ⟨co, la, dr⟩ ⟨tos, rn, cm, cl (by omega)⟩ ⟨ho.1.1, fun _ => ⟨ho.1, fun _ => ?_⟩, nofun, fun _ => ⟨_, rfl, _, rfl, h'.2.2⟩, by omega⟩ h.kept.1)
    · have := hR.sized; rw [Prep.opening, h'.1] at this; exact this
    · unfold Ours at ours ⊢; show ∀ x ∈ s'.listed, _; rw [ho.2.2.2]; exact ours (by omega)
  · obtain ⟨q, eq⟩ : ∃ q, c.round.val = q + 4 := ⟨r.round - 4, by have := h.round.1; omega⟩
    rw [if_neg (show ¬ r.round = 0 by omega), if_neg (show ¬ r.round = 1 by omega), if_neg (show ¬ r.round = 2 by omega), if_neg (show ¬ r.round = 3 by omega)]; simp only [eq]
    rw [if_neg (by omega)] at rn
    have fs : Shape.fields r.ask En (r.round + 1) = Prep.checkFields En σ.signers.length (r.round - 4) := by
      rw [Shape.fields, if_neg (by omega), if_neg (by omega), if_neg (by omega), Ask.fields, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), N]; rfl
    obtain ⟨i, ei, hi, -⟩ := spec_imp_exists (Usize.sub_spec (x := c.round) (y := 4#usize) (by have := h.round.1; scalar_tac))
    obtain ⟨j, ej, hj⟩ := add c.round 1#usize (by have := h.round.1; scalar_tac)
    replace hi : i.val = r.round - 4 := by have := h.round.1; scalar_tac
    replace hj : j.val = r.round + 1 := by have := h.round.1; scalar_tac
    have hl' : Heard { r.ch with sid := sid, dg := dg, task := none } (Shape.fields r.ask En r.round) M l := hl
    have close {p : moulin_mpc.prep.Prep E} {v m m' k k'} (ours : Ours r.prep)
        (kept : Option.Rel (KeptIs r.ask (r.ch.place = 0)) k k')
        (was : i.val = 0 ∧ PrepIs B r.ch 4 p r.prep ∧ B.Weighed p.program v ∨ ∃ q, i.val = q + 1 ∧ q < 4 ∧ FinalIs B r.ch q v p r.prep (Shape.fields r.ask En r.round)) :
        Runs (do
          let (r2, p1, c1) ← moulin_mpc.prep.Prep.final_check I p i crs n c.coins M
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf with
          | .Continue val => setup.Run.send I { c with channel := n, coins := c1, prep := p1, made := m, kept := k } j val.data
          | .Break residual => do
            let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec U8) glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
            ok (r3, { c with channel := n, coins := c1, prep := p1, made := m, kept := k }))
        (do let (prep, coins, R) ← engined (r.prep.finalCheck calls En { r.ch with sid := sid, dg := dg, task := none } r.coins l v (r.round - 4))
            pure (Run.send calls En { r with ch := { r.ch with sid := sid, dg := dg, task := none }, made := m', kept := k', seen := some v, prep, coins } (r.round + 1) R.data) : Go _).run
        (Went B c.request r.round) := by
      refine Glaze.Runs.step (spec_mono (prep_final w B hn hs co hl' (fun _ => rd) three.ge ours was) fun ⟨o, p1, c1⟩ ho => ?_)
      rw [hi] at ho
      rcases o with R | R <;> rcases e3 : Prep.finalCheck calls En _ r.coins r.prep l v (r.round - 4) with z | ⟨s, C, R'⟩ <;> simp only [e3, Wire.Ends] at ho <;>
        simp only [asks, from_engine, bind_tc_ok, Std.uncurry_apply_pair, engined_ok, engined_error]
      swap
      · exact Glaze.Runs.ok (congrArg _ (congrArg _ ho))
      have fR : R'.fields = Shape.fields r.ask En (r.round + 1) := ho.2.2.1.2.2.2.2.2.trans fs.symm
      exact Glaze.Runs.some (went_send w sg h hr hn j rfl hj ho.1.data (fR ▸ ho.1.sized) ⟨ho.2.1, la, dr⟩ ⟨tos, rn, cm, cl (by omega)⟩
        ⟨ho.2.2.1.2.1.1, by omega, by omega, by omega, fun _ => ⟨v, rfl, fR ▸ ho.2.2.1⟩⟩ kept)
    simp only [ei, ej, bind_tc_ok]
    by_cases e4 : r.round = 4
    · rw [if_pos (show c.round = 4#usize from UScalar.eq_of_val_eq (h.round.1.trans e4)), if_pos e4]
      obtain ⟨hp, ours⟩ := p4 (by omega)
      refine Glaze.Runs.step (spec_mono (values_of w hl (i := 0#usize) (n := 143360 + 3 * 8203) (dst := .signers) (by rw [e4]; rfl) (fun _ => .inl seat.old.1)
        (by norm_num)) fun y hy => ?_)
      obtain ⟨m, em, m', em', aw⟩ := pm e4
      rw [show c.made = some m from em, show r.made = some m' from em']
      refine Glaze.Runs.step (spec_mono (aw _ _ (by simpa using hy.1) hy.2) fun p' hp' => ?_)
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
      refine Glaze.Runs.step (spec_mono hp'.2 fun k hk => ?_)
      exact close (p := { c.prep with program := p' }) (ours (by omega)) (.some hk) (.inl ⟨by omega, e4 ▸ hp, hp'.1⟩)
    · rw [if_neg fun x => e4 (h.round.1.symm.trans (congrArg UScalar.val x)), if_neg e4]
      obtain ⟨v, hv, fin⟩ := pf (by omega)
      have := close (p := c.prep) (v := v) (m := c.made) (m' := r.made) fin.2.2.1 h.kept.1
        (.inr ⟨r.round - 5, by omega, by omega, (h.waiting (by omega)).2 ▸ fin⟩)
      rw [← show r.seen = some v from hv] at this
      simp only [pure_bind, show r.seen = some v from hv, owed_some] at this ⊢
      exact this
end Refine.GlazeSamples.Setup
