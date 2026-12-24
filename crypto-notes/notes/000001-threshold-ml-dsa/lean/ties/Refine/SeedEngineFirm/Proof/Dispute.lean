import Refine.SeedEngineFirm.Proof.Dispute.Take
import Refine.SeedEngineFirm.Proof.Dispute.Failed
import Refine.SeedEngineFirm.Proof.Dispute.Rings
import Refine.SeedEngineFirm.Proof.Dispute.Facts
/-! # The calls of firm/dispute.rs and of the files under it -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem Rules.valid {len} (h : Rules b len) : Valid b.P.terms := h.plan.1.terms
theorem Rules.bits {len} (h : Rules b len) (k : firmBits b.P ≠ 0) : firmBits b.P = 22 := by
  have B : BatchOk b.P := by simpa [h.plan.2.1] using h.plan.1.mode
  exact B.alone.2.2.2.resolve_left k
/-- A wire or a test over 2^n makes the ring of the search the one over 2^22. -/
theorem Rules.wire {len} (h : Rules b len) {w} (hw : w < b.P.nodes.val.length) (c : classOf (node b.P w).ring = 3) : firmBits b.P = 22 := h.bits fun z => by
  rcases h.plan.1.rings.2 _ (node_mem hw) with (r | r | r | r) | (r | r) | ⟨n, p, ⟨-, k⟩ | ⟨-, k⟩⟩
  iterate 6 rw [r] at c; cases c
  all_goals omega
theorem Rules.test {v : View (Lam 22)} {len} (h : Rules v.toSeen len) (t : Tested (deadL (deg v.P)) v) : firmBits v.P = 22 := h.bits fun z => by
  obtain ⟨c, e, -⟩ := (show BatchOk v.P by simpa [h.plan.2.1] using h.plan.1.mode).tally
  have := (h.plan.1.tallies.2 c (by simp [e])).rings.2.subset (List.mem_map_of_mem (f := (·.ring)) (show v.t ∈ c.tests.val by
    have : v.test < c.tests.val.length := by simpa [e] using t.1
    rw [View.t, e, List.getElem!_cons_zero, getElem!_pos c.tests.val _ this]; exact List.getElem_mem _))
  rw [t.2.1, z] at this
  simp only [deadL, fieldL, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or, program.Ring.L.injEq] at this
  have := Two.word22.symm.trans (congrArg UScalar.val this)
  exact absurd (this.trans (show (BitVec.ofNat _ 0).toNat = 0 by simp)) (by omega)

theorem line_names {P : Plan} {L : Line} (h : Slots.LineOk P L) :
    (∀ a ∈ L.wire, a.val < P.nodes.val.length) ∧ ∀ u ∈ L.public, u.val < P.publics.val.length := by
  have := h.2.2.2
  split at this
  · exact ⟨fun a m => (this.2.2.2.1 a m).1, fun a m => (this.2.2.2.2 a m).1⟩
  · simp [this.2.2.2.1, this.2.2.2.2.1]
theorem answers_on [X : Ext] {aes} (A : Aes X aes) (W : Words64) {D : ℕ → Dead R T}
    (L1 : ∀ b len w, Rules b len → w < b.P.nodes.val.length → classOf (node b.P w).ring = (D (deg b.P)).cls → Laws (D (deg b.P)) b.P I)
    (L2 : ∀ (v : View R) len, Rules v.toSeen len → Tested (D (deg v.P)) v → Laws (D (deg v.P)) v.P I) : AnswersOn D I := by
  refine ⟨fun u b cache w i hu hr sh hs hc hw hi c => ?_, fun u v hu hr sh ht => ?_⟩
  · have h : On (D (deg b.P)) I u b := ⟨W, L1 b _ _ hr hw c, hu, hr.facts sh⟩
    exact spec_bind (h.plan ▸ h.base) fun base hb => spec_bind (point_spec h hs hc w i hw hi c) fun y hy => value_data h.laws h.valid hb (h.ring hw c) hy
  · have h : OnTest (D (deg v.P)) I u v := ⟨⟨W, L2 v _ hr ht, hu, hr.facts sh⟩, ht.facts (L2 v _ hr ht) hr⟩
    exact ⟨public_new h, fun H J held a o cache known q hs hk ho hh ha hc hp e hq => answer_spec A ⟨h, hs, hk, ha⟩ hc hp ho hh q hq e⟩
theorem _root_.Refine.SeedEngineFirm.Proof.responds_holds : Responds := fun _ _ A W =>
  ⟨⟨answers_on A W (fun _ _ _ h _ _ => lawsK W h.valid) fun _ _ h _ => lawsK W h.valid,
    answers_on A W (fun _ _ _ h _ _ => lawsF W h.valid) fun _ _ h _ => lawsF W h.valid,
    answers_on A W (fun _ _ _ h _ _ => lawsP W h.valid) fun _ _ h _ => lawsP W h.valid,
    answers_on A W (fun _ _ _ h hw c => lawsL W h.valid (h.wire hw c)) fun _ _ h t => lawsL W h.valid (h.test t)⟩, decode_spec, fun u b hu h sh =>
    ⟨spec_mono (cache_new W h.plan.1.toFramed fun L m => line_names (h.plan.1.lines L m).1) fun _ k => k.2 b rfl,
      basic_spec h.plan.1.toFramed, quarrel_spec W hu (h.facts sh)⟩⟩

theorem deref_slice {α : Type} (l : alloc.vec.Vec α) : l.deref = l.slice := by rw [Slice.eq_iff]; exact deref_val l
theorem searches_on [X : Ext] {aes} (A : Aes X aes) (W : Words64) {D : ℕ → Dead R T} {mk : walk.Walk T → Branch}
    (L : ∀ (v : View R) len, Rules v.toSeen len → Tested (D (deg v.P)) v → Laws (D (deg v.P)) v.P I)
    (e1 : ∀ m u i, Branch.new u (D m).whole i = do let (a, n) ← walk.Walk.new I u i; ok (mk a, n))
    (e2 : ∀ (O : Type) (J : Outer O) a on cache o U x, Branch.take J (mk a) on cache o U x = do
      let (n, a', c) ← walk.take.Walk.take I J a on cache o U x; ok (n, mk a', c)) : SearchesOn D mk := by
  intro v len C hr shown ht
  have F := hr.facts shown
  have rv := F.plan.2.2.2.1
  have r1 : 1 ≤ rounds v.P := by by_contra k; simp [revealIn, show rounds v.P = 0 by omega] at rv
  have rl := hr.plan.2.2.1
  refine ⟨fun y setup hp e lv hl hv er sh hf => ?_, fun O J o s w n roster board U x => ?_⟩
  · have ll : y.desk.log.val.length = rounds v.P + 1 := hl.1
    obtain ⟨c, ec, -⟩ := tallies_one F
    unfold Search.new Search.begin relay.firm.Relay.passed relay.firm.Relay.into_parts
    simp only [hp, e, bind_tc_ok, uncurry_apply_pair, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqBool.eq]
    refine spec_bind (cache_new W F.plan.1.toFramed fun L m => line_names (hr.plan.1.lines L m).1) fun cache ⟨_, hc⟩ => ?_
    rw [if_pos (by simp [hr.plan.2.1])]
    unfold Search.first
    dsimp only
    rw [if_neg (by scalar_tac)]
    simp only [bind_assoc]
    refine spec_bind (all_there_spec _) fun there hthere => ?_
    rw [if_pos (hthere.2 fun k => by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem (show store.Data.None ∈ y.publics.val by simpa using k)
      exact (sh.2 j hj).there.2 (shown j (sh.1 ▸ hj)) ej)]
    simp only [bind_assoc]
    step as ⟨rid, eid⟩
    refine spec_bind ((loads_holds W _ F.plan.1).1 0#usize (by simp [ec])) fun rings eg => ?_
    step as ⟨r, er'⟩
    step as ⟨m, em⟩
    step as ⟨r', er''⟩
    refine spec_bind ((loads_holds W _ F.plan.1).2.1 r') ?_
    rintro ⟨t, _⟩ et
    simp only [uncurry_apply_pair, bind_assoc]
    refine spec_bind (failed_spec W F (log := y.desk.log.slice) hl rings.deref (by simpa using eg) m.deref (by
      rw [deref_slice, em, ← er']; exact List.getElem?_eq_getElem _) t (by rw [← er'', ← show (t.val, _) = _ from et])) fun o ho => ?_
    obtain ⟨i, rfl, ei⟩ := Option.map_eq_some_iff.1 (ho.trans hf)
    have hi : i.val < rings.val.length := by simpa [eg, ringsOf, ei] using ht.1
    simp only [bind_assoc]
    step as ⟨g, eg'⟩
    obtain rfl : g = C.whole := by rw [← ht.2.1, eg', View.t, getElem!_pos (tallies v.P)[0]!.tests.val v.test ht.1]; simp [eg, ringsOf, ei]
    have hu : Sees ⟨v.P, ⟨.new _, .new _, y.publics, .new _, .new _⟩, rid, y.desk.views.deref, 0#u64⟩ v.toSeen :=
      ⟨rfl, by rw [er, ← hv 0 (by omega), eid]; simp [Slots.view, List.getElem?_eq_getElem (show 0 < y.desk.views.val.length by omega)], by simpa [lv] using hv, sh⟩
    have hr' : Rules v.toSeen y.desk.views.deref.val.length := by simpa [lv] using hr
    rw [e1]
    simp only [bind_assoc]
    refine spec_bind (walk_new ⟨⟨W, L v _ hr ht, hu, hr'.facts shown⟩, ht.facts (L v _ hr ht) hr'⟩ (hc _ rfl) i ei) ?_
    rintro ⟨a, n⟩ ⟨k1, k2, k3, k4⟩
    simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨k1, ⟨by simpa [viewOf, eid, getElem!_pos y.desk.views.val 0 (by omega)] using hu, k4, rfl, by omega, k3, a, rfl, k2⟩, rfl, rfl, rfl⟩
  · rintro log z n' lv hl ho hb ⟨hu, hc, en, n32, ok, a, ea, ha⟩ hx
    have hr' : Rules v.toSeen (viewOf s).views.val.length := by simpa [viewOf, lv] using hr
    unfold Search.take
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, lift]
    rw [if_neg (by simp; intro k; simp [k] at lv; omega)]
    step as ⟨rid, eid⟩
    have ev : (⟨s.plan, s.store, rid, s.views.deref, s.without⟩ : sums.View) = viewOf s := by simp [viewOf, eid, getElem!_pos s.views.val 0 (by omega)]
    rw [ea, e2, ev, deref_slice s.log]
    simp only [bind_assoc]
    refine spec_bind (take_spec A (d := ⟨viewOf s, s.setup, s.log.slice⟩) ⟨⟨W, L v _ hr ht, hu, hr'.facts shown⟩, ht.facts (L v _ hr ht) hr'⟩ ha ok hc hl ho hb U hx) ?_
    rintro ⟨r, a', c⟩ ⟨k1, k2, k3, k4⟩
    change IsNext C _ r z.1 at k1
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun q => q = true ↔ ∃ V p, z.1 = .ask V p) (by
      generalize z.1 = y at k1
      rcases r with _ | _ | _ | _ | _ | _ <;> cases y <;> simp_all [IsNext]) fun q hq => ?_
    have := umax W
    refine spec_bind (Usize.add_spec (by cases q <;> simp <;> omega)) fun m em => ?_
    have em : m.val = n' := by rw [em, en]; cases q <;> simp_all [n']
    have most : MOST_QUESTIONS.val = 32 := by unfold MOST_QUESTIONS; rfl
    split
    · next k => exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, by rw [if_pos (by scalar_tac)]; exact ⟨rfl, rfl⟩⟩
    · next k => exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, by rw [if_neg (by scalar_tac)]; exact ⟨k1, hu, k4, em, by scalar_tac, k3, a', rfl, k2⟩⟩
theorem _root_.Refine.SeedEngineFirm.Proof.searches_holds : Searches := fun _ _ A W => by
  refine ⟨⟨searches_on A W (fun _ _ h _ => lawsK W h.valid) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl,
    searches_on A W (fun _ _ h _ => lawsF W h.valid) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl,
    searches_on A W (fun _ _ h _ => lawsP W h.valid) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl,
    searches_on A W (fun _ _ h t => lawsL W h.valid (h.test t)) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl⟩,
    fun y setup F hl => ⟨fun k => ?_, fun m hp run el hm => ?_⟩, fun s => ⟨(spec_ok _).2 ⟨rfl, by simp⟩, fun O J o roster U x e => ?_⟩, fun k r b q hk hr => ?_⟩
  · unfold Search.new Search.begin relay.firm.Relay.passed relay.firm.Relay.into_parts
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun f => f = true → y.desk.passed = some false) (by
      rcases y.desk.passed with _ | _ | _ <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqBool.eq]) fun f hf =>
      spec_bind (cache_new W F hl) fun c _ => ?_
    split
    swap; · exact (spec_ok _).2 ⟨rfl, rfl⟩
    next c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨k1, k2⟩ := (k.resolve_left (not_not.2 (hf c.1))).resolve_left c.2
    unfold Search.first
    dsimp only
    rw [if_neg (by scalar_tac)]
    simp only [bind_assoc]
    refine spec_bind (all_there_spec _) fun there hthere => ?_
    rw [if_neg fun e => hthere.1 e (by simpa using k2)]
    simp
  · unfold Search.new Search.begin relay.firm.Relay.passed relay.firm.Relay.into_parts
    simp only [hp, bind_tc_ok, uncurry_apply_pair, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqBool.eq]
    refine spec_bind (cache_new W F hl) fun c _ => ?_
    rw [if_pos (by simp [run])]
    unfold Search.first
    dsimp only
    rw [if_pos (by simp [UScalar.eq_equiv, el])]
    simp only [bind_assoc]
    step as ⟨z, ez⟩
    obtain rfl : z = m := by simp [ez, el]
    exact spec_bind (joins_spec z.deref (by simpa using hm)) fun d hd => by simpa [IsNext, rowOf] using hd
  · obtain ⟨plan, store, views, log, setup, cache, branch, asked, without⟩ := s
    obtain rfl : branch = .None := e
    unfold Search.take
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, lift, Branch.take, uncurry_apply_pair]
    split
    · rfl
    next k =>
    obtain ⟨a, ea, -⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec views 0#usize (by simpa using List.length_pos_iff.2 (by simpa using k)))
    obtain ⟨n, en, e⟩ := spec_imp_exists (Usize.add_spec (x := asked) (y := UScalar.cast_fromBool .Usize false) (by have := asked.hBounds; simp; scalar_tac))
    obtain rfl : n = asked := UScalar.eq_of_val_eq (by simpa using e)
    simp [ea, en]
  · unfold key_point
    refine spec_bind ((Proof.opensKeys_holds W).2 k r b q hk hr) fun o ho => ?_
    generalize pointFor k b (bytes q.val) = z at ho
    cases o <;> cases z <;> simp only [Matches] at ho
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; exact (spec_ok _).2 (congrArg Prod.snd ho)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
      exact (spec_ok _).2 ho

end Refine.SeedEngineFirm.Dispute
