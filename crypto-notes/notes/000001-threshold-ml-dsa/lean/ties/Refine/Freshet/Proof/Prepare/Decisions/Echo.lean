import Refine.Freshet.Proof.Prepare.Decisions.Base
/-! # The echoes of rounds 5 and 7 -/
noncomputable section
namespace Refine.Freshet.Prepare.Decide
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (Within modQ Words)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings vget sget vempty zref zmut znew vext aext dext
  vto vfrom vrange srange vpush vfill vmut flatMap_range_get nats_get fq_get fq_length fq_cut fq_drop fq_take q_val)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen lagrange points numbers blend addVals)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

theorem headers_spec (h : party.Held) {s : Session} (hh : (heldOf h).Ok g s) (hg : g.s.Ok) (S : alloc.vec.Vec U8)
    (hS : g.s.Rising (nats S.val)) : party.Checked.echo_loop ⟨0#usize, S.len⟩ h S (alloc.vec.Vec.new U8) true ⦃ h' d good =>
      h' = h ∧ bytes d.val = (nats S.val).flatMap (fun i => (heldOf h).headers[i - 1]!) ∧ d.val.length ≤ 64 * 128 ∧
        (good = true ↔ ∀ i ∈ nats S.val, (heldOf h).low[i - 1]! ≠ []) ⦄ := by
  have big := usize_big
  obtain ⟨l1, -, -, l3, -⟩ := held_lengths hh
  have l4 : S.val.length ≤ 128 := by simpa using (rising_length hS).trans hg.2
  unfold party.Checked.echo_loop
  refine index_loop _ (fun j (y : party.Held × alloc.vec.Vec U8 × Bool) => y.1 = h ∧ bytes y.2.1.val = ((List.range j).flatMap fun k =>
    (heldOf h).headers[(S.val[k]!).val - 1]!) ∧ y.2.1.val.length = 64 * j ∧
      (y.2.2 = true ↔ ∀ k < j, (heldOf h).low[(nats S.val)[k]! - 1]! ≠ [])) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨h', d, good⟩ hj e ⟨d0, d1, d2, d3⟩
    dsimp only at d0 d1 d2 d3
    subst d0
    have hj' : j.val < S.val.length := by simpa using hj
    obtain ⟨m1, m2⟩ := hS.2 _ (nats_mem S.val hj')
    obtain ⟨i, ei, hi⟩ := less8 _ m1
    unfold party.Checked.echo_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zref, vget S rfl hj', lift, ei, vget h'.low.val hi (by omega), vempty]
    have key : ∃ b, (if good = true then ok (h', (decide ¬ decide ((h'.low.val.val[(S.val[j.val]!).val - 1]!).val = []) = true))
        else ok (h', false) : Result (party.Held × Bool)) = ok (h', b) ∧
        (b = true ↔ good = true ∧ (heldOf h').low[(nats S.val)[j.val]! - 1]! ≠ []) := by
      rw [nats_get, show (heldOf h').low = rowsOf h'.low.val.val from rfl, rows_get]
      split
      · exact ⟨_, rfl, by simp [*, fq]⟩
      · exact ⟨_, rfl, by simp [*]⟩
    obtain ⟨b, eb, hb⟩ := key
    simp only [eb, bind_tc_ok, uncurry_apply_pair, vget h'.headers hi (by omega)]
    step with aext (n := 64#usize) 64 d _ (by omega) as ⟨d', e1, e2⟩
    refine ⟨_, rfl, rfl, ?_, by dsimp only; omega, ?_⟩
    · rw [flat_succ, ← d1, show (heldOf h').headers = arrays h'.headers.val from rfl, Refine.RangeKeys.arrays_get _ _ (by omega)]
      exact e1
    · rw [hb, d3, Nat.forall_lt_succ_right]
  · rintro it it' ⟨h', d, good⟩ e ⟨d0, d1, d2, d3⟩
    dsimp only at d0 d1 d2 d3
    subst d0
    unfold party.Checked.echo_loop.body
    simp only [e, bind_tc_ok]
    rw [vec_len_val] at d1 d2 d3
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, d2.trans_le (by omega), d3.trans ?_⟩
    · rw [d1]; exact flat_nats S.val fun i => (heldOf h').headers[i - 1]!
    · rw [← nats_length S.val]
      exact all_get (p := fun i => (heldOf h').low[i - 1]! ≠ [])

variable [X : Ext]
theorem echo_deal_spec (U : On X O grp g) (req : Slice U8) (hq : Short req.val) (x : party.Checked)
    (hx : Own g x.session.group (CheckedGood g x)) : x.echo grp req ⦃ r =>
      Moves id echoedOf (EchoedGood g) r ((checkedOf x).echo O g (bytes req.val)) ⦄ := by
  have ht := U.group.setting.t
  have a2 := U.group.setting.ok.2
  unfold party.Checked.echo Checked.echo
  step with session_on U.group U.fit as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (checkedOf x).session.on g = _ from hr]; rfl)
  obtain ⟨g1, g2, g3⟩ := hx hr.2
  rw [show (checkedOf x).session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok, bytes_length]
  split
  · exact (spec_ok _).2 (if_pos (by scalar_tac))
  rw [if_neg (by scalar_tac)]
  step as ⟨s, hs, hsl⟩
  step as ⟨S, hS⟩
  have eS : bytes S.val = (bytes req.val).drop 32 := by simp [hS, hs, bytes_drop]
  rw [← eS, numbers_bytes, nats_length]
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  step with rising_spec U.group as ⟨b, hb⟩
  rw [deref_val] at hb
  split
  swap
  · exact (spec_ok _).2 (if_pos (.inr (.inl fun c => ‹¬ b = true› (hb.2 c))))
  have hR := hb.1 ‹_›
  step with headers_spec x.held g2 U.group.setting.ok S hR as ⟨h, hd, good, e1, e2, e3, e4⟩
  split
  swap
  · exact (spec_ok _).2 (if_pos (.inr (.inr (by by_contra c; exact ‹¬ good = true› (e4.2 fun i hi e => c ⟨i, hi, e⟩)))))
  have e4 := e4.1 ‹_›
  have hT : g.s.t ≤ (nats S.val).length := by rw [nats_length]; scalar_tac
  rw [if_neg (by rintro (c | c | ⟨i, hi, e⟩); exacts [by scalar_tac, c hR, e4 i hi e])]
  subst e1
  step with label_deal_spec U.runs U.wide x.session.sid req hd.deref hq (by rw [Short, deref_val]; omega) as ⟨dl, hdl⟩
  step with links_echo_spec U.runs U.wide _ _ (by rw [(held_lengths g2).2.2.2.2.2]; exact a2) as ⟨reply, hrep⟩
  rw [deref_val, e2] at hdl
  exact ⟨by simp only [echoedOf, hrep, hdl]; rfl, ⟨g1, g2, hR, hT, e4⟩, g3⟩

theorem echo_plan_spec (U : On X O grp g) (req : Slice U8) (hq : Short req.val) (x : party.Spared)
    (hx : Own g x.earlier.session.group (SparedGood g x)) : x.echo grp req ⦃ r =>
      Moves id plannedOf (PlannedGood g) r ((sparedOf x).echo O g (bytes req.val)) ⦄ := by
  have a2 := U.group.setting.ok.2
  unfold party.Spared.echo Spared.echo
  step with session_on U.group U.fit as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (sparedOf x).earlier.session.on g = _ from hr]; rfl)
  have hg := hx hr.2
  obtain ⟨⟨⟨g1, g2, -⟩, -⟩, -⟩ := id hg
  rw [show (sparedOf x).earlier.session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with plan_decode_spec U.wide U.group (x := x.earlier.session.shape) g1.2 as ⟨r1, h1⟩
  rw [deref_val] at h1
  rcases r1 with π | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by
      rw [show readPlan g (sparedOf x).earlier.session.shape (sparedOf x).earlier.counted (bytes req.val) = _ from h1]; rfl)
  rw [show readPlan g (sparedOf x).earlier.session.shape (sparedOf x).earlier.counted (bytes req.val) = _ from h1.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with label_plan_spec U.runs U.wide x.earlier.deal req hq as ⟨d, hd⟩
  step with links_echo_spec U.runs U.wide _ _ (by rw [(held_lengths g2).2.2.2.2.2]; exact a2) as ⟨reply, hrep⟩
  exact ⟨by simp only [plannedOf, hrep, hd]; rfl, hg, h1.2⟩

end Refine.Freshet.Prepare.Decide
