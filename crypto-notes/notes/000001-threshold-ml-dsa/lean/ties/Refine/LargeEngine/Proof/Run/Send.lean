import Refine.LargeEngine.Proof.Run.Send.Check
/-! The message of a round. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof
namespace Sends
variable {r : run.Run} {s : Party}

/-! ## Sizes -/
theorem macs_le {k : Keys} (hk : Fit k) (f : ℕ → Bytes) (h : ∀ i, (f i).length = 32) :
    ((others k.terms.n.val k.me.val).flatMap f).length ≤ 2 ^ 13 := by
  have := hk.terms.small
  rw [Pairs.flat_length (n := 32) fun i _ => h i, Pairs.others_length]
  split <;> omega
theorem listSent_le {k : Keys} (hk : Fit k) (ν : Bytes) {v : List Vector} (h : Light v) : (listSent k ν v).length < 2 ^ 60 := by
  have := macs_le hk (fun u => listMac k ν k.me.val u (v.flatMap Vector.bytes)) fun _ => Pairs.short_length ..
  have := Pairs.sum_le (f := fun a : Vector => a.bytes.length) fun a ha => Pairs.light_bytes h ha
  have := h.1
  rw [listSent, List.length_append, List.length_flatMap]
  omega
theorem small_of {ρ : Ring} {g : Grid} (p : g.planes ≤ 8) (c : g.count ≤ 2 ^ 12) : Small (some (ρ, g)) :=
  ⟨c.trans_lt (by norm_num), (Nat.mul_le_mul p c).trans_lt (by norm_num)⟩
theorem light_of {v : List Vector} (h : v.length ≤ 5) (hs : ∀ x ∈ v, Small x) : Light v :=
  ⟨by omega, fun x hx => ⟨(hs x hx).1, (hs x hx).2.trans (by norm_num)⟩⟩
theorem form_light {P : Plan} (h : Formed P) {pts me g v} (e : formPoints P pts me g = some v) : Light v := by
  have f := Pairs.mapM_some e
  refine light_of (by rw [← f.length_eq, List.length_range]; exact tests_le h) fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.1 ((List.forall₂_iff_get.1 f).2 j (f.length_eq ▸ hj) hj)
  rw [show v[j] = _ from e.symm]
  split at hg
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hg
    exact small_of (coords_le _) ((Nat.div_le_self ..).trans ((degree_le _).trans (by norm_num)))
  · obtain rfl := Option.some.inj hg
    exact small_of (coords_le _) (show 32 ≤ _ by norm_num)

def Both {α β : Type} (p : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => p a b
  | none, none => True
  | _, _ => False
/-- The state after the message. -/
theorem after (h : Primed r s) (note : Array U8 32#usize) (x : Option check.Prover) (c : Option Proving) (v : alloc.vec.Vec base.Data)
    {N : Bytes} {L : List Vector} (hn : bytes note.val = N) (hv : AreData v.val L) (hL : Light L) (e : c.isSome = s.prover.isSome)
    (hp : Both (Proves s.plan s.me · · (min (s.round - s.plan.last.val - 2) (levels s.plan)) (s.round + 3 < rounds s.plan)) x c) :
    IsParty { r with note, prover := x, listed := v } { s with note := N, prover := c, listed := L } ∧
      Party.Ready { s with note := N, prover := c, listed := L } :=
  ⟨⟨h.code.names, ⟨h.code.bytes.1, hn⟩, h.code.points, h.code.drafts, h.code.turns, by cases x <;> cases c <;> exact hp, hv, h.code.lists.2⟩,
    h.ready.plan, ⟨h.ready.bytes.1, by simp [← hn]⟩, h.ready.points, h.ready.drafts, e ▸ h.ready.prover, hL, h.ready.last⟩

variable [W : Fact Words64] {k : Keys} (σ : Stage)
theorem macs_spec (h : IsParty r s False) (hk : Fit k) : run.Run.send_macs r k σ (alloc.vec.Vec.new U8) ⦃ o => o.val.length < 2 ^ 59 ∧
    bytes o.val = if s.round = 2 then macsTo k 1 s.view else if σ = .Echo then macsTo k 2 s.view else [] ⦄ := by
  have one (u : U8) : macs.put_macs k u r.view (alloc.vec.Vec.new U8) r.without ⦃ o => o.val.length < 2 ^ 59 ∧ bytes o.val = macsTo k u.val s.view ⦄ :=
    spec_mono (Calls.macs.put_macs_spec k u r.view _ _ hk (by simp)) fun o e => by
      have := macs_le hk (macOn k u.val (bytes r.view.val) k.me.val) fun _ => Pairs.short_length ..
      have e : bytes o.val = macsTo k u.val (bytes r.view.val) := by simpa using e
      exact ⟨by rw [← bytes_length, e, macsTo]; omega, h.bytes.1 ▸ e⟩
  have c : r.round = 2#usize ↔ s.round = 2 := by rw [← h.names.2.2.2.1]; exact ⟨fun e => by simp [e], fun e => UScalar.eq_of_val_eq e⟩
  simp only [run.Run.send_macs, stageEq, bind_tc_ok, c, decide_eq_true_eq]
  split_ifs
  · simpa only [bind_tc_ok, Calls.macs.FIRST_val] using one macs.FIRST
  · simpa only [bind_tc_ok, Calls.macs.SECOND_val] using one macs.SECOND
  · simp
omit W in
theorem places_off (h : σ ≠ .Places) (t : Text) : run.Run.send_places r k σ t = ok t := by simp [run.Run.send_places, stageEq, h]
omit W in
theorem note_off (h : σ ≠ .Notes) (fresh out) : run.Run.send_note r σ fresh out = ok (r, out) := by simp [run.Run.send_note, stageEq, h]
theorem note_spec (h : IsParty r s False) (fresh : Array U8 32#usize) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    run.Run.send_note r .Notes fresh out ⦃ r' o => ∃ a : Array U8 32#usize, r' = { r with note := a } ∧ o.val = a.val ∧
      bytes a.val = short (bytes fresh.val) "large-engine/note" (s.view ++ le 1 (numberAt s.plan.terms s.me) ++ s.keys) ⦄ := by
  have := Pairs.umax
  simp only [run.Run.send_note, stageEq, decide_true, bind_tc_ok, if_true, lift, ct.open, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step as ⟨i, hi⟩
  step with SeedEngine.Proof.short_spec _ "large-engine/note" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  step with extend_spec out a.to_slice (by simp [ho]; omega) as ⟨o, e⟩
  refine ⟨a, rfl, by simp [e, ho], ?_⟩
  rw [ha, ← h.bytes.1, ← h.names.1, ← h.names.2.1, ← h.names.2.2.1, ← hi, ← Pairs.byte_cast]
  simp [joined, parts, Array.make]
omit W in
theorem check_off (h : r.prover = none) (out t) : run.Run.send_check r k σ out t = ok (r, out, t) := by
  cases r; cases h; rfl
omit W in
theorem check_on {x} (h : r.prover = some x) (out t) : run.Run.send_check r k σ out t = (do
    let (r', x', out', t') ← run.Run.prove { r with prover := none } k σ x out t
    ok ({ r' with prover := some x' }, out', t')) := by
  cases r; cases h; rfl

/-- The rounds of the check. -/
theorem check_spec (h : Primed r s) (hk : Serve k s) (e : stage s.plan s.round = σ) (h1 : s.plan.last.val + 1 < s.round) (h2 : σ ≠ .Over)
    (fresh : Bytes) (y : Option Bytes × Party) (hy : s.send k fresh = some y) (out : alloc.vec.Vec U8) (lo : out.val.length < 2 ^ 59)
    (ho : bytes out.val = if σ = .Echo then macsTo k 2 s.view else []) (t : Text) (ht : Wrote t []) :
    run.Run.send_check r k σ out t ⦃ r' o t' => ∃ l, Wrote t' l ∧ l.length < 2 ^ 60 ∧ o.val.length < 2 ^ 60 ∧
      some (bytes o.val ++ textBytes l) = y.1 ∧ IsParty r' y.2 ∧ y.2.Ready ⦄ := by
  have P := h.ready.plan.1
  have lv := levels_ok P
  have going : ¬ s.Passed := fun c => h2 (e.symm.trans c)
  obtain ⟨hp, hm, -, hr, -⟩ := h.code.names
  obtain ⟨hv, hn⟩ := h.code.bytes
  obtain ⟨K, eK⟩ := Option.isSome_iff_exists.1 (h.ready.prover.2 ⟨h1, going⟩)
  have pr := h.code.prover
  cases ex : r.prover with
  | none => simp [ex, eK] at pr
  | some x =>
  simp only [ex, eK] at pr
  obtain ⟨l, el⟩ : ∃ l : Usize, l.val = min (s.round - s.plan.last.val - 2) (levels s.plan) := ⟨word _, Build.word_val (by omega)⟩
  have pts : AreData r.points.deref.val s.points := by rw [deref_val]; exact h.code.points
  have C := (onCheck_holds W.out s.plan _ _ r.me P pts (h.ready.stands (by omega)) (hm ▸ h.ready.plan.2.1)).2 x K l False (by rwa [hm, el])
  rw [hm, el] at C
  have lK : K.length ≤ 5 := by
    have := congrArg List.length pr.rings
    rw [List.length_map, List.length_map] at this
    exact this ▸ (List.length_filterMap_le ..).trans (tests_le P)
  have seen (v) : Seen { r with prover := none, listed := v } s := ⟨hp, hm, h.code.points, h.code.drafts, h.ready, going⟩
  have keep {x'} (c : ¬ s.round + 3 < rounds s.plan) (p : Proves s.plan s.me x' K (min (s.round - s.plan.last.val - 2) (levels s.plan)) False)
      (v) {L} (hv : AreData v.val L) (hL : Light L) : IsParty { r with prover := some x', listed := v } { s with listed := L } ∧
      Party.Ready { s with listed := L } := after h r.note (some x') s.prover v hn hv hL rfl (by rw [eK, eq_false c]; exact p)
  have cases := stage_cases s.plan s.round
  have nil : textBytes [] = [] := rfl
  rw [check_on σ ex]
  simp only [Party.send, e, show s.prover.getD [] = K by rw [eK]; rfl] at hy cases
  cases σ <;> simp only [reduceCtorEq, and_false, false_or, or_false, and_true, if_true, if_false] at hy cases ho
  case Level j =>
    obtain rfl : j = l := by
      refine UScalar.eq_of_val_eq ?_
      have := cases.2.2.1
      unfold rounds at this
      rw [Stage.Level.inj cases.2.2.2, el, Build.word_val (by omega)]
      omega
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy
    simp only [run.Run.prove, hp, bind_assoc_eq, Build.unc, bind_tc_ok]
    refine spec_bind C.1 ?_
    rintro ⟨v, x'⟩ ⟨g1, g2⟩
    rw [← el] at g1
    step with padded_spec (r := { r with plan := s.plan, prover := none }) k hk.1 hm hr hv v _ g1
      (by rw [Proving.level, List.length_map]; exact (List.length_filter_le ..).trans (by omega)) (fun u hu => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
        have lt : j.val < (layout s.plan.steps.val a.ring).blocks.length := @of_decide_eq_true _ (propDecidable _) (List.mem_filter.1 ha).2
        have := (Build.layouts_holds W.out _ a.ring P.toShaped P.mass).2.2.1 _ (List.getElem_mem lt)
        rw [← getElem!_pos (layout s.plan.steps.val a.ring).blocks _ lt] at this
        refine small_of (show 1 ≤ 8 by omega) ((Nat.mul_le_mul (degree_le _) (show _ ≤ 16 from ?_)).trans (by norm_num))
        simp only [List.length_map, List.length_range]; omega) t ht b hb as ⟨u, t', k1, k2, k3⟩
    refine ⟨u, k1, k2, by omega, by rw [ho, k3]; rfl, ?_⟩
    rw [← hp]
    exact hp ▸ after h r.note (some x') (some _) r.listed hn h.code.lists.1 h.ready.listed (by rw [eK]; rfl)
      (by rw [eq_true cases.2.2.1, el]; exact g2)
  case Echo =>
    obtain rfl := Option.some.inj hy
    simp only [run.Run.prove, bind_tc_ok, Build.unc]
    exact (spec_ok _).2 ⟨[], ht, by simp, by omega, by rw [ho, nil, List.append_nil],
      keep (by omega) pr r.listed h.code.lists.1 h.ready.listed⟩
  case Form =>
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hy
    have light := form_light P hL
    simp only [run.Run.prove, bind_assoc_eq, Build.unc, bind_tc_ok]
    refine spec_bind (hp ▸ C.2.2.1 r.view L (hv ▸ hL)) ?_
    rintro ⟨v, x'⟩ ⟨g1, g2⟩
    step with list_name_spec { r with prover := none, listed := v } s .Form hv as ⟨ν, hν⟩
    step with Calls.list.send_spec k ν v.deref L (by rw [deref_val]; exact g1) r.without hk.1 light as ⟨o, eo⟩
    have C' := (onCheck_holds W.out s.plan _ _ r.me P pts (h.ready.stands (by omega)) (hm ▸ h.ready.plan.2.1)).2 x' K l False
      (by rwa [hm, el, ← hp])
    step with hp ▸ C'.2.2.2.1 as ⟨u, hu⟩
    step with open_spec (seen v) K pr.rings r.plan.tests.deref (by rw [deref_val, hp]) u.deref (by rw [deref_val]; exact hu) t ht as ⟨t', k1, k2⟩
    rw [hν] at eo
    exact ⟨_, k1, k2, by rw [← bytes_length, eo]; exact listSent_le hk.1 _ light, by rw [eo], keep (by omega) (hp ▸ g2) v g1 light⟩
  case Blind =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy
    have fits : FitsRoles K s.last (s.plan.terms.slots.val * coords ·) degreeOf := by
      have := List.forall₂_map_left_iff (f := fun x : Ring × program.Rows => x.1)
        (R := fun ρ v => Sized v ρ (s.plan.terms.slots.val * coords ρ) (degreeOf ρ)).2 (h.slots e)
      rw [← pr.rings] at this
      exact List.forall₂_map_left_iff.1 this
    simp only [run.Run.prove, hp, bind_assoc_eq, Build.unc, bind_tc_ok]
    refine spec_bind (C.2.2.2.2.1 r.last.deref _ (by rw [deref_val]; exact h.code.lists.2) fits) ?_
    rintro ⟨v, x'⟩ ⟨g1, g2⟩
    step with padded_spec (r := { r with plan := s.plan, prover := none }) k hk.1 hm hr hv v _ g1
      (by rw [Proving.blind, List.length_mapIdx]; omega) (fun u hu => by
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hu
        exact small_of (show 1 ≤ 8 by omega) ((Nat.mul_le_mul (degree_le _) (show _ ≤ 1 from le_rfl)).trans (by norm_num))) t ht b hb
      as ⟨u, t', k1, k2, k3⟩
    refine ⟨u, k1, k2, by omega, by rw [ho, k3]; rfl, ?_⟩
    rw [← hp]
    exact hp ▸ keep (by omega) g2 r.listed h.code.lists.1 h.ready.listed
  case Last =>
    obtain rfl := Option.some.inj hy
    have light : Light ((rowsIn s.plan).map fun x => s.points.getD x.2.last.val none) := by
      refine light_of (by rw [List.length_map]; exact (List.length_filterMap_le ..).trans (tests_le P)) fun u hu => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      have o := (row_ok P ha).2.1
      obtain ⟨g, eg, p, c⟩ := (h.ready.stands (by omega)).2 _ (h.ready.points.1 ▸ o.1)
      rw [eg]
      exact small_of (p ▸ coords_le _) (c ▸ o.2.2.1.le.trans ((Nat.div_le_self ..).trans ((degree_le _).trans (by norm_num))))
    simp only [run.Run.prove, bind_assoc_eq, Build.unc, bind_tc_ok, alloc.vec.Vec.clear]
    step with last_spec (seen r.listed) as ⟨v, g1⟩
    step with list_name_spec { r with prover := none, listed := v } s .Last hv as ⟨ν, hν⟩
    step with Calls.list.send_spec k ν v.deref _ (by rw [deref_val]; exact g1) r.without hk.1 light as ⟨o, eo⟩
    rw [hν] at eo
    exact ⟨[], ht, by simp, by rw [← bytes_length, eo]; exact listSent_le hk.1 _ light, by rw [eo, nil, List.append_nil],
      keep (by omega) pr v g1 light⟩
  all_goals first | omega | exact absurd rfl h2
end Sends
open Sends

theorem send_spec [W : Fact Words64] (r : run.Run) (s : Party) (k : Keys) (fresh : Array U8 32#usize) (h : Primed r s) (hk : Serve k s)
    (y : Option Bytes × Party) (hy : s.send k (bytes fresh.val) = some y) :
    run.Run.send r k fresh ⦃ m r' => m.map (bytes ·.val) = y.1 ∧ IsParty r' y.2 ∧ y.2.Ready ⦄ := by
  have P := h.ready.plan.1
  have lv := levels_ok P
  have := P.mass; have := P.last; have := Build.last_le s.plan; have := h.ready.plan.2.2.2; have := h.round
  have n : rounds s.plan = s.plan.last.val + 1 + levels s.plan + 4 := rfl
  obtain ⟨hp, hm, -, hr, -⟩ := h.code.names
  obtain ⟨hv, hn⟩ := h.code.bytes
  have off (c : ¬ (s.plan.last.val + 1 < s.round ∧ ¬ s.Passed)) : r.prover = none ∧ s.prover = none := by
    have a : s.prover = none := Option.not_isSome_iff_eq_none.1 (mt h.ready.prover.1 c)
    have b := h.code.prover
    cases e : r.prover <;> simp_all
  have same (c : ¬ (s.plan.last.val + 1 < s.round ∧ ¬ s.Passed)) (a : Array U8 32#usize) {N} (e : bytes a.val = N) :
      IsParty { r with note := a } { s with note := N } ∧ Party.Ready { s with note := N } :=
    after h a r.prover s.prover r.listed e h.code.lists.1 h.ready.listed rfl (by rw [(off c).1, (off c).2]; trivial)
  unfold run.Run.send
  step with ((ordered_holds W.out r.plan (hp ▸ P)).1 r.round).2.1 (by omega) as ⟨σ, e⟩
  rw [hp, hr] at e
  step as ⟨t, ht⟩
  simp only [stageEq, bind_tc_ok, decide_eq_true_eq]
  split <;> rename_i c
  · subst c
    simp only [Party.send, ← e, Option.some.injEq] at hy
    subst hy
    exact (spec_ok _).2 ⟨rfl, same (fun c => c.2 e.symm) r.note hn⟩
  step with macs_spec σ h.code hk.1 as ⟨o, lo, ho⟩
  have seen : Seen r s := ⟨hp, hm, h.code.points, h.code.drafts, h.ready, fun u => c (e.trans u)⟩
  have cases := stage_cases s.plan s.round
  rw [← e] at cases
  rcases cases with ⟨a, -⟩ | ⟨-, ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b⟩⟩
  · omega
  · simp only [Party.send, ← e] at hy
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hy
    step with places_spec k hk.1 hr hv seen t ht l hl as ⟨t', k1, k2⟩
    simp only [note_off .Places nofun, check_off .Places (off (by omega)).1, bind_tc_ok, Build.unc]
    step with Calls.Text.end_spec t' l k1 o (by omega) (by omega) as ⟨o', eo⟩
    exact ⟨by simp [eo, ho], same (by omega) r.note hn⟩
  · simp only [Party.send, ← e, Option.some.injEq] at hy
    subst hy
    rw [if_neg (by omega), if_neg nofun] at ho
    simp only [places_off .Notes nofun, bind_tc_ok]
    step with note_spec h.code fresh o (by simpa [bytes] using ho) as ⟨r', o', u, e1, e2, e3⟩
    subst e1
    rw [check_off .Notes (r := { r with note := u }) (off (by omega)).1]
    simp only [bind_tc_ok, Build.unc]
    step with Calls.Text.end_spec t [] ht o' (by simp) (by simp [e2]) as ⟨o'', eo⟩
    exact ⟨by simp [eo, e2, e3, show textBytes [] = [] from rfl], same (by omega) u e3⟩
  · rw [if_neg (by omega)] at ho
    simp only [places_off σ (by rintro rfl; simp at b), note_off σ (by rintro rfl; simp at b), bind_tc_ok, Build.unc]
    step with check_spec σ h hk e.symm a c _ y hy o lo ho t ht as ⟨r', o', t', l, k1, k2, k3, k4, k5, k6⟩
    step with Calls.Text.end_spec t' l k1 o' k2 k3 as ⟨o'', eo⟩
    exact ⟨by rw [← k4, ← eo]; rfl, k5, k6⟩

end Refine.LargeEngine
