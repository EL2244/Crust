import Refine.Freshet.Proof.Prepare.All
import Refine.Freshet.Proof.Holding
import Refine.Freshet.Proof.Finalization
/-! # The refusals of the tests on members, groups and results -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (branch_ok branch_err residual_eq)
open Judges (ordered_spec)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem strange_on [X : Ext] (U : At X O grp g) {x} (h : Strange O g x) : x.on grp = ok false := by
  rw [checking_on U x h.1 h.2.1, decide_eq_false h.2.2]
theorem refuses (O : Oracles) (g : Group) : Refuses O g := fun grp U => by
  refine ⟨fun x h => ⟨fun i l a b => ⟨?_, ?_, ?_⟩, fun salt => ?_⟩, fun x rs seed h => ?_, fun x h => ⟨fun j => ?_, fun es l D w => ?_,
    fun es seed => ?_⟩, fun x rs seed h => ?_, fun x h => ⟨fun v count => ?_, fun rs => ?_⟩⟩
  · unfold coordinator.Checking.take; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Checking.fits; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Checking.judge; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Checking.count; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Counted.spares; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Judging.examine; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Judging.settle; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Judging.plan; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Planned.open; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Tabling.entry; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
  · unfold coordinator.Tabling.close; simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
theorem unordered (O : Oracles) (g : Group) : Unordered O g := fun grp U x a b => by
  refine ⟨fun es n => ⟨?_, fun l D w => ?_⟩, fun es seed n => ?_⟩
  · unfold coordinator.Judging.named
    simp only [vec_clone, bind_tc_ok, ordered_spec U.runs, n, decide_false, Bool.false_eq_true, if_false]
  · unfold coordinator.Judging.settle
    simp only [checking_on U _ a b, bind_tc_ok, ordered_spec U.runs, n, decide_false, Bool.false_eq_true, if_false, ite_self]
  · unfold coordinator.Judging.plan
    simp only [checking_on U _ a b, bind_tc_ok, ordered_spec U.runs, deref_val, n, decide_false, Bool.false_eq_true, if_false, ite_self]

theorem unfit_on (h : GroupIs grp g) (n : ¬ g.m.Fit g.s) (x : party.Session) : x.on grp = ok (.Err .Session) := by
  obtain ⟨a, e, -⟩ := spec_imp_exists (mark_spec h)
  unfold party.Session.on
  simp only [e, array_eq, bind_tc_ok, fit_eq h.setting, h.members, n, decide_false, Bool.false_eq_true, if_false, ite_self]
theorem unfit_shape (hw : Refine.RangeKeys.Wide) (h : GroupIs grp g) (n : ¬ g.m.Fit g.s) (x : shape.Shape) : x.fits grp = ok (.Err .Malformed) := by
  rw [Refine.RangeKeys.eq_ok (shape_fits_spec hw h x), if_neg fun c => n c.1]
theorem misfits (O : Oracles) (g : Group) : Misfits O g := by
  refine ⟨fun x s U m => ⟨fit_spec U.setting m, fun n b => ⟨fun M => ?_, fun hb count => ?_⟩⟩, fun grp U n req pc seed lasting => ?_⟩
  · unfold notarization.Claim.check
    simp only [fit_eq U.setting, n, bind_tc_ok, decide_false, Bool.false_eq_true, if_false]
  · unfold card.Carded.check
    step with card_parse_spec U.wide U.setting b hb as ⟨r, hr⟩
    rcases r with ⟨k, a⟩ | k
    swap
    · rw [show readCard s (bytes b.val) = _ from hr]
      simp only [branch_err, bind_tc_ok, residual_eq]
      exact (spec_ok _).2 rfl
    obtain ⟨h1, h2, h3⟩ := hr
    rw [show readCard s (bytes b.val) = _ from h1]
    simp only [branch_ok, bind_tc_ok, uncurry_apply_pair] at h2 h3 ⊢
    obtain ⟨l1, l2⟩ := h2.short U.setting.ok
    step with vouch_body_spec U.wide m k.tab k.terms (by omega) as ⟨v, hv, lv⟩
    step as ⟨u, hu, lu⟩
    step with member_check_spec U m v.deref count u (by rw [deref_val]; omega) as ⟨c, hc⟩
    rw [if_neg fun d => n (hc.1 d).1]
    exact (spec_ok _).2 rfl
  have on := unfit_on U.group n
  have fits := unfit_shape U.wide U.group n
  have admit (x : party.Joined) : x.admit grp req = ok (.Err .Session) := by unfold party.Joined.admit; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  have draw (x : party.Joined) : x.draw grp req seed lasting = ok (.Err .Session) := by unfold party.Joined.draw; simp only [admit, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  refine ⟨fun sh => ⟨fun x => ?_, fun rs => ?_⟩, fun x => ⟨draw x, ?_⟩, fun x => ?_, fun x i => ?_, fun x => ?_, fun x => ?_, fun x => ⟨?_, ?_⟩,
    fun x => ?_, fun x columns => ?_⟩
  · unfold party.Greeted.join; simp only [fits, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold coordinator.Checking.new; simp only [fits, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.Joined.deal; simp only [draw, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.Drawn.«seal»; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.Dealt.take; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.Checked.echo; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.DealEchoed.spares; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.Spared.«show»; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.Spared.echo; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.PlanEchoed.open; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
  · unfold party.Opened.vouch; simp only [on, branch_err, bind_tc_ok, residual_eq, core.result.Result.is_err, if_true]
theorem untested (O : Oracles) (g : Group) : Untested O g := fun _ U req rs =>
  ⟨fun me seed lasting => Dealings.hello_spec U seed lasting me, Dealings.check_spec U, fun _ S h => plan_decode_spec U.wide U.group h S req,
    fun π _ sid sorted => plan_keys_spec U π sid sorted rs req, fun sh plan keys base h =>
      spec_mono (table_from_spec U sh plan keys base req h) fun r hr => by
        cases r
        exacts [⟨hr.1, hr.2.1⟩, hr],
    Check.lives_spec U.group rs, Check.relay_spec U.group rs, Tabulate.card_spec U rs⟩
theorem guardsMet : GuardsMet := by
  refine ⟨fun O x s x' s' frame keys m domain U U' ne made => ?_, fun O g₀ g x ok hx hb ne => ⟨?_, ?_, fun c => ?_⟩,
    fun O s₀ s y hy ne c => ne (c.symm.trans hy.length)⟩
  · obtain ⟨grp, e, h, -⟩ := spec_imp_exists ((groups O).1 x s m domain U)
    obtain ⟨r, er, hr⟩ := spec_imp_exists ((lists O s' x' U').1 frame keys)
    cases ok_injective (er.symm.trans made)
    have fit : (membersOf m).keys.length = 1952 * s'.n := fit_of hr.1
    exact ⟨grp, _, e, ⟨U.wide, U.runs, h⟩, rfl, fun c => by have : (membersOf m).keys.length = 1952 * s.n := c; omega⟩
  · have a : x.lives.val.length = 64 * g₀.s.n := (bytes_length _).symm.trans hx.2.1
    have := ok.2
    rw [Short]; omega
  · have b : x.shape.note.val.length ≤ 255 := (bytes_length _).ge.trans hx.1.2.2.1
    omega
  · exact ne.elim (fun n => n (c.1.symm.trans ((List.length_map _).symm.trans hx.2.2.1))) fun n => n (c.2.symm.trans hb)
theorem foreign : Foreign := fun o T ne => by
  have c : o.challenge T = ok (.Err .Table) := by
    unfold notarization.Opened.challenge
    simp only [arrays_ne, bind_tc_ok, bne_iff_ne, ne, ne_eq, not_false_eq_true, if_true, ite_self]
  refine ⟨c, fun h M => ?_, fun O s x y coins order U hy hT on h1 => ?_⟩
  swap
  · unfold finalization.Shares.assemble
    simp only [digests_ne, bind_tc_ok]
    split
    · exact (spec_ok _).2 ⟨rfl, hy⟩
    have c1 : ¬ bytes o.dig.val ≠ bytes y.dig.val := fun c => ‹¬ _ = true› (decide_eq_true c)
    split
    · exact (spec_ok _).2 ⟨rfl, hy⟩
    have c2 : ¬ bytes o.tab.val ≠ bytes T.tab.val := fun c => ‹¬ _ = true› (decide_eq_true c)
    have es := on (Std.Array.ext _ _ (bytes_inj.1 (not_not.1 c1))) (Std.Array.ext _ _ (bytes_inj.1 (not_not.1 c2)))
    apply spec_bind (tally_open_spec ⟨U.wide, U.runs, es ▸ hT.setting⟩ hy.tally order h1)
    rintro ⟨r, t⟩ ⟨t1, t2, t3, -⟩
    have good : SharesGood O s { y with tally := t } := ⟨t3 ▸ hy.lock, t2, hy.values,
      fun i v hv => ⟨(hy.shares i v hv).1, fun c => (hy.shares i v hv).2 ((has_congr (t1 ▸ open_ballots ..) _).1 c)⟩, hy.clear,
      fun i hi c => by have f := hy.fits i hi c; rwa [t1, open_keeps f.1], hy.failed, hy.count⟩
    rcases r with _ | keys
    · simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, good⟩
    simp only [uncurry_apply_pair, branch_some, copy_vec _ clone_elem, bind_tc_ok, c]
    exact (spec_ok _).2 ⟨rfl, good⟩
  unfold holding.Holding.finalize
  simp only [arrays_ne, bind_tc_ok, c, branch_err, residual_eq, alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index,
    ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq _ _)]
  split_ifs <;> exact ⟨_, rfl⟩
theorem unfit : Unfit := fun {X} => by
  have no {y : lock.Tally} {x : setting.Setting} (ne : y.ballots.val.length ≠ x.n.val) : y.serves x = ok false := by
    rw [serves_eq, decide_eq_false (Ne.symm ne)]
  have shut {y : lock.Tally} {x : setting.Setting} (ne : y.ballots.val.length ≠ x.n.val) order : lock.Tally.open y x order = ok (none, y) := by
    unfold lock.Tally.open
    rw [no ne, bind_tc_ok, if_neg Bool.false_ne_true]
  have add {y : lock.Tally} {x : setting.Setting} (ne : y.ballots.val.length ≠ x.n.val) i vote : y.add x i vote = ok (.Err .Malformed, y) := by
    unfold lock.Tally.add
    rw [no ne, bind_tc_ok, if_neg Bool.false_ne_true]
  refine ⟨fun O x s U i vote order => ?_, fun y T o coins order ne => ?_⟩
  swap
  · unfold finalization.Shares.assemble
    simp only [digests_ne, bind_tc_ok, shut ne, uncurry_apply_pair, branch_none, from_residual_eq, ite_self]
  have h := U.setting
  rw [← h.n]
  refine ⟨fun y ne => ⟨?_, shut ne order⟩, fun y ne => ⟨?_, ?_⟩, fun y ne => ?_⟩
  · unfold lock.Tally.false_rows
    rw [no ne, bind_tc_ok, if_neg Bool.false_ne_true]
  · obtain ⟨m, em, -⟩ := spec_imp_exists (first_len_spec h)
    unfold notarization.Rows.add
    simp only [em, add ne, bind_tc_ok, uncurry_apply_pair, ite_self]
  · unfold notarization.Rows.open
    simp only [shut ne, bind_tc_ok, uncurry_apply_pair, branch_none, from_residual_eq]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, g3, -⟩ := h.ok.sizes
    have hg := h.groups
    have big := usize_big
    suffices y.add x i vote ⦃ r z => r = .Err .Malformed ∧ z = y ⦄ by
      obtain ⟨⟨r, z⟩, e, rfl, rfl⟩ := spec_imp_exists this
      exact e
    unfold finalization.Shares.add
    apply spec_bind (second_len_spec h)
    intro n hn
    split
    · exact (spec_ok _).2 ⟨rfl, rfl⟩
    have ln : vote.val.length = 40 + s.rowLen + 10 * s.n + s.shareLen := show _ = s.secondLen by scalar_tac
    apply spec_bind (share_len_spec h)
    intro m hm
    step as ⟨a, ha⟩
    apply spec_bind (Refine.RangeKeys.sfrom vote a (by scalar_tac))
    rintro b -
    obtain ⟨w, ew, hw⟩ := Refine.RangeKeys.times 256#usize 256 x.groups (by omega)
    rw [ew, bind_tc_ok]
    apply spec_bind (Refine.RangeKeys.get_values_spec b w (by omega))
    rintro (v | k) -
    · simp only [add ne, bind_tc_ok, uncurry_apply_pair, branch_err, residual_eq]
      exact (spec_ok _).2 ⟨rfl, rfl⟩
    · exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem outside (O : Oracles) (g : Group) : Outside O g := fun grp U => by
  have back {x : coordinator.Checking} (hx : (checkingOf x).Ok g) : ∃ b, x.on grp = ok b := by
    have a := (Check.lens hx).1
    have n := U.group.setting.ok.2
    have b : x.shape.note.val.length ≤ 255 := (bytes_length _).ge.trans hx.1.2.2.1
    exact ⟨_, checking_on U x (by rw [Short]; omega) (by omega)⟩
  refine ⟨fun x i hx hi => ?_, fun x j hx => ⟨fun hj es => ?_, fun hj => ?_⟩, fun x v count hx h => ?_⟩
  · obtain ⟨-, k, f, -⟩ := Check.lens hx
    have out : i.val = 0 ∨ g.s.n < i.val := by have := mt mem_parties.2 hi; omega
    refine ⟨?_, ?_, ?_⟩
    · unfold coordinator.Checking.joined
      dsimp only
      split_ifs
      exacts [by scalar_tac, rfl, rfl]
    · unfold coordinator.Checking.front
      dsimp only
      split_ifs
      · scalar_tac
      all_goals step as ⟨r, hr⟩; simpa using hr
    · unfold coordinator.Checking.leave_out
      dsimp only
      split_ifs
      exacts [by scalar_tac, rfl, rfl]
  · have k := (Check.lens hx.1.1.1).2.1
    have out : j.val = 0 ∨ g.s.n < j.val := by have := mt mem_parties.2 hj; omega
    unfold coordinator.Judging.disputes
    dsimp only
    split_ifs
    exacts [rfl, rfl, by scalar_tac]
  · obtain ⟨b, e⟩ := back hx.1.1.1
    unfold coordinator.Judging.examine
    rw [e, bind_tc_ok, if_pos (show j ≥ x.counted.dealers.len by scalar_tac), ite_self]
  · obtain ⟨b, e⟩ := back hx.1.1.1
    obtain ⟨m, em, hm⟩ := spec_imp_exists (Tabulate.tabling_nonces_spec U.wide U.group x hx)
    unfold coordinator.Tabling.entry
    rw [e, bind_tc_ok, em, bind_tc_ok]
    split_ifs
    exacts [rfl, rfl, by scalar_tac, rfl]
theorem unheard (O : Oracles) (g : Group) : Unheard O g := by
  refine ⟨fun _ _ _ h => h, fun grp U x => ?_⟩
  have back (hx : JudgingGood g x) : ∃ b, x.counted.dealt.on grp = ok b := by
    have a := (Check.lens hx.1.1.1).1
    have n := U.group.setting.ok.2
    have b : x.counted.dealt.shape.note.val.length ≤ 255 := (bytes_length _).ge.trans hx.1.1.1.1.2.2.1
    exact ⟨_, checking_on U _ (by rw [Short]; omega) (by omega)⟩
  refine ⟨fun j rs h => ?_, fun es h => ?_⟩
  · unfold coordinator.Judging.expose
    rcases h with h | ⟨hx, hj⟩
    · simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false]
    · obtain ⟨b, e⟩ := back hx
      rw [e, bind_tc_ok, if_pos (show j ≥ x.counted.dealers.len by scalar_tac), ite_self]
  · unfold coordinator.Judging.short
    rcases h with h | ⟨hx, hm⟩
    · simp only [strange_on U h, bind_tc_ok, Bool.false_eq_true, if_false]
    · obtain ⟨b, e⟩ := back hx
      simp only [e, ordered_spec U.runs, bind_tc_ok, decide_eq_false hm, Bool.false_eq_true, if_false, ite_self]
theorem guards : Guards := ⟨⟨foreign, unfit⟩, fun O g => ⟨begins O g, refuses O g, unordered O g, misfits O g, untested O g, outside O g, unheard O g⟩⟩

end Refine.Freshet.Prepare
