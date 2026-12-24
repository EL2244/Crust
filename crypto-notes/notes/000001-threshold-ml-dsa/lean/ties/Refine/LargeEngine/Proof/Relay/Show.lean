import Refine.LargeEngine.Proof.Relay.Read
import Refine.LargeEngine.Proof.Run.Stages
import Refine.LargeEngine.Proof.Run.Draft
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem shown_form (P : Plan) : shown P .Form = (rowsIn P).map fun x => (x.1, P.terms.slots.val * coords x.1, degreeOf x.1) := by
  unfold shown rowsIn
  induction P.tests.val with
  | nil => rfl
  | cons T l ih => cases e : T.rows <;> simp_all [List.filterMap_cons]
theorem shown_le (P : Plan) (σ : Stage) : (shown P σ).length ≤ (rowsIn P).length := by
  unfold shown rowsIn
  induction P.tests.val with
  | nil => simp
  | cons T l ih =>
    cases e : T.rows
    · simpa [List.filterMap_cons, e] using ih
    · simp only [List.flatMap_cons, e, Option.toList_some, List.flatMap_nil, List.append_nil, List.length_append, List.filterMap_cons,
        Option.map_some, List.length_cons]
      refine (Nat.add_le_add ?_ ih).trans (Nat.add_comm 1 _).le
      split <;> (try split) <;> simp
theorem rowsIn_le {P : Plan} (h : Formed P) : (rowsIn P).length ≤ 5 := (List.length_filterMap_le ..).trans (tests_le h)
theorem shown_ok [W : Fact Words64] {P : Plan} (h : Formed P) {σ y} (m : y ∈ shown P σ) : y.1 ≠ .Huge ∧ y.2.1 ≤ 2 ^ 11 ∧ y.2.2 ≤ 2 ^ 12 := by
  obtain ⟨T, hT, m⟩ := List.mem_flatMap.1 m
  obtain ⟨R, hR, m⟩ := List.mem_flatMap.1 m
  have e : T.rows = some R := by simpa using hR
  have t := (h.tests T hT).2
  simp only [e] at t
  have := h.terms.small
  have c : coords T.ring ≤ 8 := by cases T.ring <;> simp [coords]
  have g : degreeOf T.ring ≤ 256 := by cases T.ring <;> simp [degreeOf]
  rcases σ with _ | _ | _ | l | _ | _ | _ | _ | _ <;> dsimp only at m
  iterate 3 cases m
  · split at m
    · rename_i hl
      obtain rfl := List.mem_singleton.1 m
      have b := ((Build.layouts_holds W.out P T.ring h.toShaped h.mass).2.2.1 ((nats R.blocks.val)[l.val]!)
        (by rw [← t.2.2.1, getElem!_pos _ _ (by simpa [nats] using hl)]; exact List.getElem_mem _)).2
      exact ⟨t.1, by simp, (Nat.mul_le_mul g (show _ ≤ 14 by omega)).trans (by norm_num)⟩
    · cases m
  · cases m
  · obtain rfl := List.mem_singleton.1 m
    exact ⟨t.1, (Nat.mul_le_mul (show _ ≤ 253 by omega) c).trans (by norm_num), by dsimp only; omega⟩
  · obtain rfl := List.mem_singleton.1 m
    exact ⟨t.1, by simp, by dsimp only; omega⟩
  all_goals cases m
theorem cover_ok {P : Plan} (h : Formed P) {held} (hz : HeldOk P held) {x} (m : x ∈ rowsIn P) : ∃ n,
    Sized ((held.getD x.2.cover.pool.val []).getD 0 none) x.1 (P.terms.slots.val * coords x.1) n ∧ x.2.cover.at.val + degreeOf x.1 ≤ n := by
  obtain ⟨T, hT, e1, e2, -⟩ := rowsIn_ok h m
  have t := (h.tests T hT).2
  simp only [e2, e1] at t
  obtain ⟨⟨l1, l2, l3⟩, l4⟩ := t.2.2.2.2.2.2.2.2
  have a := hz.2 _ (hz.1 ▸ l1)
  rw [l2] at a
  have g : 0 < degreeOf x.1 := by cases x.1 <;> simp [degreeOf]
  refine ⟨_, ?_, l3⟩
  generalize held.getD _ [] = V at a
  obtain _ | ⟨a, _⟩ := a
  simp only [Desk.Keeps] at a
  rwa [if_neg (by omega)] at a

/-- One turn of shownBy. -/
def showTurn (d : Desk) (σ : Stage) (held : List (List Vector)) (x : Bits × List Bits) (y : (Ring × ℕ × ℕ) × Ring × program.Rows) :
    Except Abort (Bits × List Bits) :=
  let (t, ρ, count) := (d.plan.terms, y.1.1, y.1.2.2)
  if σ = .Form then (fun a => (x.1 ++ ((expand ρ (allWeights t ρ) t.n.val).apply a.1 (wordsIn held y.2.2.cover 0 count)).text ρ (bitsOf ρ), a.2)) <$>
    addPoints ρ (bitsOf ρ) 0 count (.zero (t.n.val * coords ρ) count, x.2)
  else (fun a => (x.1 ++ a.1.text ρ (bitsOf ρ), a.2)) <$> addTerms ρ (bitsOf ρ) 0 count (.zero y.1.2.1 count, x.2)
/-- What a turn gives. -/
def Shows' (n cap : ℕ) (y : Except Abort (Bits × List Bits)) (o : core.result.Result Unit Abort) (T : Slice Text) (out : Text) : Prop :=
  match y with
  | .ok y => o = .Ok () ∧ Wrote out y.1 ∧ y.1.length ≤ cap ∧ List.Forall₂ Reads T.val y.2 ∧ y.2.length = n
  | .error e => o = .Err e
theorem width_bits (ρ : Ring) : Width ρ (bitsOf ρ) := by cases ρ <;> simp [Width, bitsOf]

theorem show_spec {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] (r : relay.Relay) (d : Desk) (σ)
    (held) (planes count : Usize) (R : Ring × program.Rows) (T : Slice Text) (out : Text) (x : Bits × List Bits) (cap : ℕ) (hP : Formed d.plan)
    (hρ : ρ ≠ .Huge) (hr : r.plan = d.plan) (hh : List.Forall₂ (fun a b => AreData a.val b) r.held.val held) (hp : planes.val ≤ 2 ^ 11)
    (hc : count.val ≤ 2 ^ 12) (hf : σ = .Form → ∃ n, Sized ((held.getD R.2.cover.pool.val []).getD 0 none) ρ (d.plan.terms.slots.val * coords ρ) n ∧
      R.2.cover.at.val + count.val ≤ n) (ho : Wrote out x.1) (hl : x.1.length ≤ cap) (hcap : cap < 2 ^ 40) (ht : List.Forall₂ Reads T.val x.2)
    (hn : x.2.length = d.plan.terms.n.val) : relay.Relay.show H r σ (planes, count) R.2.cover T out ⦃ o T' out' =>
      Shows' d.plan.terms.n.val (cap + 2 ^ 30) (showTurn d σ held x ((ρ, planes.val, count.val), R)) o T' out' ⦄ := by
  have : Fact Words64 := ⟨Laws.words64 H.BaseInst⟩
  have um := Calls.wide
  have sm := hP.terms.small
  have cw : coords ρ ≤ 8 := by cases ρ <;> simp [coords]
  have bw : bitsOf ρ ≤ 2 ^ 7 := by cases ρ <;> simp [bitsOf]
  have len : ∀ g : Grid, g.planes ≤ 2 ^ 11 → g.count = count.val → (g.text ρ (bitsOf ρ)).length ≤ 2 ^ 30 ∧ g.planes * g.count < 2 ^ 52 := fun g a b => by
    rw [Proof.text_length, b]
    exact ⟨(Nat.mul_le_mul a (Nat.mul_le_mul hc bw)).trans (by norm_num), (Nat.mul_le_mul a hc).trans_lt (by norm_num)⟩
  have nc : d.plan.terms.n.val * coords ρ ≤ 254 * 8 := Nat.mul_le_mul (by omega) cw
  have sc : d.plan.terms.slots.val * coords ρ ≤ 253 * 8 := Nat.mul_le_mul (by omega) cw
  unfold relay.Relay.show
  simp only [uncurry_apply_pair, stageEq, hr]
  step as ⟨q, eq⟩
  subst eq
  step as ⟨bits, eb⟩
  have wb : Width q bits.val := eb ▸ width_bits q
  simp only [showTurn, Shows', ← eb]
  by_cases c : σ = .Form <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  · obtain ⟨n, f1, f2⟩ := hf c
    step as ⟨q', eq⟩
    subst eq
    step as ⟨w, ew⟩
    rw [← ew] at nc
    step as ⟨m, em⟩
    rw [ew] at em nc
    step with Calls.Planes.new_spec H.BaseInst m count (by omega) (by omega) as ⟨s, hs⟩
    rw [em] at hs
    step with points_spec H.BaseInst T x.2 s _ 0#usize count bits ht hs (by simp [hn]) wb (by simp) as ⟨o, T', s', e⟩
    split at e <;> rename_i ev <;> erw [ev]
    · obtain ⟨rfl, e1, e2⟩ := e
      obtain ⟨s1, s2, s3⟩ := addPoints_shape ev
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      step with part_spec H r held R.2.cover 0#usize count _ n hh f1 f2 as ⟨u, hu⟩
      step with ((weighs_holds H.BaseInst q' _ hP.terms).2.2 hρ).2.1 as ⟨v, hv⟩
      have al : (allWeights d.plan.terms q').length = d.plan.terms.slots.val * d.plan.terms.n.val := by
        simp [allWeights, weightTable_length, pointsOf, slotsAt]
      have dv : (allWeights d.plan.terms q').length / d.plan.terms.n.val = d.plan.terms.slots.val := by rw [al, Nat.mul_div_cancel _ (by omega)]
      step with Calls.points.expand_spec H.BaseInst hρ v.deref _ _ (by simpa [alloc.vec.Vec.deref] using hv) (by omega) (by omega)
        (al ▸ Dvd.intro_left _ rfl) (by omega) as ⟨M, hM, hM'⟩
      have up := f1.wordsIn_planes count.val
      step with Calls.Matrix.apply_spec H.BaseInst M _ hM s' u _ _ e1 hu (by simpa using s1) (by simpa [dv] using up) (by simpa using s2.symm) as ⟨u', hu'⟩
      have l2 := fun g => len ((expand q' (allWeights d.plan.terms q') d.plan.terms.n.val).apply g (wordsIn held R.2.cover 0 count.val))
        (by rw [apply_planes, up]; omega) rfl
      step with Calls.Text.put_all_spec H.BaseInst out _ ho u' _ hu' bits (by omega) wb (l2 _).2 as ⟨out', h'⟩
      exact ⟨h', by rw [List.length_append, eb]; exact Nat.add_le_add hl (l2 _).1, e2, s3.trans hn⟩
    · subst e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      rfl
  · step with Calls.Planes.new_spec H.BaseInst planes count (by omega) (by omega) as ⟨s, hs⟩
    step with values_spec H.BaseInst T x.2 s _ 0#usize count bits ht hs (by omega) wb (by simp) as ⟨o, T', s', e⟩
    split at e <;> rename_i ev <;> erw [ev]
    · obtain ⟨rfl, e1, e2⟩ := e
      obtain ⟨s1, s2, s3⟩ := addTerms_shape ev
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      have l2 := len _ (s1.trans_le hp) s2
      step with Calls.Text.put_all_spec H.BaseInst out _ ho s' _ e1 bits (by omega) wb l2.2 as ⟨out', h'⟩
      exact ⟨h', by rw [List.length_append, eb]; exact Nat.add_le_add hl l2.1, e2, s3.trans hn⟩
    · subst e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      rfl

variable [W : Fact Words64]
theorem check_spec (r : relay.Relay) (d : Desk) (σ) (z : Table) (T : Slice Text) (out : Text) (hP : Formed d.plan) (hr : r.plan = d.plan)
    (hh : List.Forall₂ (fun a b => AreData a.val b) r.held.val z.held) (hz : σ = .Form → HeldOk d.plan z.held) (ho : Wrote out [])
    (ht : List.Forall₂ Reads T.val z.texts) (hn : z.texts.length = d.plan.terms.n.val) :
    relay.Relay.check r σ T out ⦃ o T' out' => Shows' d.plan.terms.n.val (2 ^ 33) (d.shownBy σ z) o T' out' ⦄ := by
  have um := Calls.wide
  have five := tests_le hP
  have l5 := rowsIn_le hP
  have ls := shown_le d.plan σ
  unfold relay.Relay.check
  rw [hr]
  step with ((ordered_holds W.out _ hP).2.2.2.2 σ).1 as ⟨sizes, hs⟩
  have covers : relay.Relay.check_loop ⟨0#usize, d.plan.tests.len⟩ d.plan.tests (alloc.vec.Vec.new _) ⦃ c => c.val = (rowsIn d.plan).map (·.2.cover) ⦄ := by
    unfold relay.Relay.check_loop
    refine index_loop _ (fun i (c : alloc.vec.Vec Words) => c.val = (d.plan.tests.val.take i).filterMap fun T => T.rows.map (·.cover))
      _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' c hi e h
      have hi' : i.val < d.plan.tests.val.length := by simpa using hi
      have : c.val.length ≤ 5 := by rw [h]; exact (List.length_filterMap_le ..).trans (by simp; omega)
      simp only [relay.Relay.check_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨t, et⟩
      rw [List.take_succ_eq_append_getElem hi', List.filterMap_append, ← h, ← et]
      split <;> rename_i er
      · simp [er]
      · step as ⟨c', ec⟩
        simp [er, ec]
    · intro it it' c e h
      simp only [relay.Relay.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [h, List.take_of_length_le (by simp), rowsIn, List.map_filterMap]
      simp [Function.comp_def]
  step with covers as ⟨c, hc⟩
  have l1 : sizes.val.length = (shown d.plan σ).length := by rw [← hs]; simp
  have l2 : c.val.length = (rowsIn d.plan).length := by rw [hc]; simp
  change _ ⦃ o T' out' => Shows' _ _ (((shown d.plan σ).zip (rowsIn d.plan)).foldlM (showTurn d σ z.held) ([], z.texts)) o T' out' ⦄
  set l := (shown d.plan σ).zip (rowsIn d.plan) with hl
  have l3 : l.length = sizes.val.length := by simp [hl, l1, ls]
  unfold relay.Relay.show_all relay.Relay.show_all_loop
  simp only [uncurry_apply_pair]
  refine exit_loop _ (fun i (s : Slice Text × Text) => ∃ x, (l.take i).foldlM (showTurn d σ z.held) ([], z.texts) = .ok x ∧
    Wrote s.2 x.1 ∧ x.1.length ≤ i * 2 ^ 30 ∧ List.Forall₂ Reads s.1.val x.2 ∧ x.2.length = d.plan.terms.n.val) _ _ _
    ⟨_, rfl, ho, by simp, ht, hn⟩ ?_ ?_
  · rintro i it it' ⟨S, u⟩ hi e ⟨x, h1, h2, h3, h4, h5⟩
    have hi' : i.val < sizes.val.length := by simpa [alloc.vec.Vec.deref] using hi
    simp only [relay.Relay.show_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Slice.index_usize_spec sizes.deref i (by simpa [alloc.vec.Vec.deref] using hi') as ⟨t, et⟩
    step with Slice.index_usize_spec c.deref i (by simp [alloc.vec.Vec.deref]; omega) as ⟨w, ew⟩
    obtain ⟨ρ, planes, count⟩ := t
    have e1 : (shown d.plan σ)[i.val] = (ρ, planes.val, count.val) := by
      simp only [← hs, List.getElem_map]
      have : sizes.val[i.val] = (ρ, planes, count) := by rw [et]; simp [alloc.vec.Vec.deref]
      rw [this]
    obtain rfl : w = ((rowsIn d.plan)[i.val]'(by omega)).2.cover := by rw [ew]; simp [alloc.vec.Vec.deref, hc]
    have el : l[i.val]'(by omega) = ((ρ, planes.val, count.val), (rowsIn d.plan)[i.val]'(by omega)) := by simp [hl, e1]
    obtain ⟨k1, k2, k3⟩ := shown_ok hP (e1 ▸ List.getElem_mem (show i.val < _ by omega))
    have key := fun {Self ty} (H : base.Held Self (UScalar ty)) [HeldLaws H ρ] =>
      show_spec H r d σ z.held planes count ((rowsIn d.plan)[i.val]'(by omega)) S u x _ hP k1 hr hh k2 k3 (fun c => by
        subst c
        simp only [shown_form, List.getElem_map, Prod.mk.injEq] at e1
        rw [← e1.1, ← e1.2.2]
        exact cover_ok hP (hz rfl) (List.getElem_mem _)) h2 h3 (by omega) h4 h5
    have any : relay.Relay.show_any r σ ((ρ, planes, count), ((rowsIn d.plan)[i.val]'(by omega)).2.cover) S u ⦃ o T' out' =>
        Shows' d.plan.terms.n.val (i.val * 2 ^ 30 + 2 ^ 30) (showTurn d σ z.held x l[i.val]) o T' out' ⦄ := by
      rw [el]
      cases ρ <;> first | exact absurd rfl k1 | exact key _
    step with any as ⟨o, S', u', e3⟩
    have nx := foldlM_next (i := i.val) (by omega) h1
    have er := fun e => foldlM_error (e := e) (i := i.val) (by omega) h1
    unfold Shows' at e3
    split at e3 <;> rename_i ev
    · obtain ⟨rfl, e4, e5, e6⟩ := e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      exact .inl ⟨_, rfl, _, nx.trans ev, e4, by omega, e6⟩
    · subst e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inr ⟨_, rfl, ?_⟩
      rw [er _ ev]; rfl
  · rintro it it' ⟨S, u⟩ e ⟨x, h1, h2, h3, h4⟩
    simp only [relay.Relay.show_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have : (Slice.len sizes.deref).val = sizes.val.length := by simp [alloc.vec.Vec.deref]
    rw [List.take_of_length_le (by omega)] at h1
    rw [h1]
    exact ⟨rfl, h2, by omega, h4⟩

end Refine.LargeEngine
