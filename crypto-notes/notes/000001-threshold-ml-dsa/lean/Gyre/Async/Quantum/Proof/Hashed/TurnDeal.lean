import Gyre.Async.Quantum.Proof.Hashed.TurnBase
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Turn
open Gyre.Async Gyre.Async.Ctx Function
open Gyre.Async.Rename (withCalls)
open Gyre.Async.Rename.DA (live_joined forwarded actRebuild_eq)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {O : Opn P A} {c c' : Ctx K A P} {D : Digs P A} {x : Proc P A} {way : Way A} {au au' : P → Signed P A → Bool}
theorem off (g : Flag) : Faults.none g = false := rfl
theorem testHd_none (z : Proc P A) (g s i) (H : Header P A) : testHd .none z g s i H = H := rfl
theorem dealtAt_mem {s b} {z : List (List A) × Header P A} (h : x.dealtAt s b = some z) : .dealt s z.1 z.2 ∈ x.mem := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y <;> simp at e
  obtain ⟨⟨rfl, -⟩, rfl⟩ := e
  exact hy
variable (R : O.Rel c c') (T : Reads O c c' au au' x) (X : Positioned x) (S : Sound c D O)
include R T
theorem onHeld_eq (s) (H : Header P A) : c'.onHeld .none (O.proc x) s (O.hd H) = c.onHeld .none x s H := by
  simp only [onHeld, T.prevFor, hd_b, hd_prev]

theorem deal_turn {s b ks N} (B : Fit c x way D O (.deal (.deal s b ks N))) (g : guard c x way D (.deal (.deal s b ks N))) :
    c'.actDeal .none (O.proc x) s b ks N = (dealing D c au x way (.deal s b ks N)).map (O.res x.party) := by
  have hB := B.tree g
  have hS := B.sum
  simp only [actDeal, dealing, trees, sums, T.live, T.prevFor] at hB hS ⊢
  cases hy : c.live x s with
  | none => rfl
  | some y =>
  cases hp : c.prevFor .none x s b with
  | none => rfl
  | some prev =>
  have ha : c'.asDealer .none = c' := rfl
  simp only [hy, hp, Option.bind_some, Option.map_some, off, Bool.false_or, Bool.false_and, Bool.or_false] at hB hS
  simp only [Option.bind_some, ha, off, circ_eq R, T.fell, T.dealtHd, Option.isNone_map, Bool.false_or, Bool.false_and,
    Bool.or_false, Bool.false_eq_true, if_false, layout_eq R, dealPt_eq R, mkItem_eq R]
  refine when_map Iff.rfl fun hq => ?_
  simp only [if_pos hq, Option.isSome_some, Option.filter_some, if_true, Option.bind_some, Option.getD_some,
    List.forall_mem_map, Option.toList_some, List.forall_mem_singleton] at hB hS
  have hH : c'.mkHeader s y.1 prev N ks y.2 = O.hd (header D c s y.1 prev N ks y.2) := by
    obtain ⟨ro, hro⟩ : ∃ ro, ro = s.positions.map fun l => if l ∈ s.members ∧ l ≠ y.1 then rootOn D s (prev.length + 1) y.1 l
      (c.mkRoot s y.1 prev N l (keyOf ks l) (c.mkItem s y.1 prev N ks y.2 l)) else [] := ⟨_, rfl⟩
    have e : (s.positions.map fun l => if l ∈ s.members ∧ l ≠ y.1 then
        c.mkRoot s y.1 prev N l (keyOf ks l) (c.mkItem s y.1 prev N ks y.2 l) else []) = ro.map O.G := by
      simp only [hro, List.map_map]
      refine List.map_congr_left fun l _ => ?_
      simp only [comp_apply]
      split_ifs with hl
      · exact (hB l (List.mem_filter.2 ⟨hl.1, by simpa using hl.2⟩) hl.1).symm
      · exact R.nil.symm
    have w : c.weighs s y.1 (header D c s y.1 prev N ks y.2) = c.colW s y.1 prev N ro := by
      simp only [weighs, header, ← hro]
      rw [List.take_left' (by simp [hro, Sid.positions])]
    rw [w] at hS
    have e2 : ro.map O.G ++ [totals c (c.colW s y.1 prev N ro) s y.1 prev N ks y.2] = (ro ++ [root s (prev.length + 1) y.1
        (sumName c s y.1 prev N) (tree D (Plan.lg s.m) (totalDigs D (totals c (c.colW s y.1 prev N ro) s y.1 prev N ks y.2)))]).map O.G := by
      rw [List.map_append, List.map_singleton, hS]
    unfold totals at e2
    simp only [mkHeader, mkRoot_eq R, mkItem_eq R, e, R.colW, itemVals_eq R, itemAt_eq R, total_eq R, e2, R.masked,
      R.forms, R.coefW, dealTot_eq R, dealPt_eq R, header, ← hro, totals]
    rfl
  simp only [hH, Opn.res, List.map_append, List.map_cons, List.map_nil, List.map_map, Opn.fact, comp_def, Opn.pay]

include S
theorem good_turn {s i H} (B : Fit c x way D O (.deal (.good s i H))) (g : guard c x way D (.deal (.good s i H))) :
    c'.actGood .none (O.proc x) s i (O.hd H) = (dealing D c au x way (.good s i H)).map (O.res x.party) := by
  have hB := B.tree g
  simp only [actGood, dealing, trees, T.live, T.frame, hd_b] at hB ⊢
  cases hy : c.live x s with
  | none => rfl
  | some y =>
  cases hp : x.frame s i (1, none, H.b, 0) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  rename_i H' k it
  simp only [hy, hp, Option.bind_some, Option.toList_some, List.forall_mem_singleton] at hB
  have hm : (s, i, H, y.1) ∈ summed c x (.deal (.good s i H)) := List.mem_append_right _ (by simp [hy])
  have hr := g.2.2.1 _ hm
  have hc : (countedHere .none x s H.b i).map O.hd = some (O.hd H) ↔ countedHere .none x s H.b i = some H :=
    (Option.map_injective (hd_inj R)).eq_iff (b := some H)
  simp only [Option.map_some, Option.bind_some, Opn.pay, (hd_inj R).eq_iff, T.counted, hc, T.goodOn, onHeld_eq R T,
    testHd_none, passLoose_none, off, Bool.false_or, pass_eq R S hB hr (g.2.2.2.2 s i H y H' k it rfl hy hp).2
      fun h1 h2 => B.total _ hm h1 h2 hr]
  refine when_map Iff.rfl fun _ => ?_
  simp only [Opn.res, goodFacts_eq R x.party, List.map_nil]

omit S
omit R T in
theorem summed_of {b} {z} (hz : z ∈ tested c x b ++ stubs x b) : (z.1, z.2.1, z.2.2.1, z.2.2.2.1) ∈ summed c x b :=
  List.mem_append_left _ (List.mem_map_of_mem hz)
omit T in
theorem tested_ok {b} (B : Fit c x way D O b) (g : guard c x way D b) {s i H l lf} (hz : (s, i, H, l, lf) ∈ tested c x b) :
    c'.leafOk .none s i (O.hd H) l lf.h lf ∧ valid D c way s i H l lf.h lf ∧ O.S (stub D lf) = lf ∧
      c.totalAt s i (O.hd H) l = some (way.total l) := by
  have hv := g.1 _ hz
  have hm := summed_of (List.mem_append_left _ hz)
  have ht := B.total _ hm (valid_names hv).1.1 (valid_names hv).1.2.1 (g.2.2.1 _ hm)
  exact ⟨leafOk_of R hv (B.leaf _ hz hv).1 ht, hv, (B.leaf _ hz hv).2, ht⟩
omit R T in
theorem keyFrom_congr {s : Sid P A} {f : Leaf P A → Leaf P A} {zs : List (Leaf P A)}
    (h : ∀ z ∈ zs, (f z).h = z.h ∧ (f z).part = z.part) : c.keyFrom s (zs.map f) = c.keyFrom s zs := by
  have e : ∀ n, ((zs.map f).find? fun lf => decide (lf.h = n)).map (·.part) = (zs.find? fun lf => decide (lf.h = n)).map (·.part) := by
    intro n
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      obtain ⟨h1, h2⟩ := h z List.mem_cons_self
      simp only [List.map_cons, List.find?_cons, h1]
      split
      · simp [h2]
      · exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)
  have e2 : (zs.map f).map (·.h) = zs.map (·.h) := by
    rw [List.map_map]; exact List.map_congr_left fun z hz => (h z hz).1
  simp only [keyFrom, e, e2]

theorem confirm_turn {s b i l} (B : Fit c x way D O (.deal (.confirm s b i l))) (g : guard c x way D (.deal (.confirm s b i l))) :
    c'.actConfirm .none (O.proc x) s b i l = (dealing D c au x way (.confirm s b i l)).map (O.res x.party) := by
  have hK := B.key g
  have hL := fun z hz => And.intro (g.2.1 z hz) (B.stub z hz (g.2.1 z hz))
  have hT := fun z (hz : z ∈ stubs x (.deal (.confirm s b i l))) => have hm := summed_of (c := c) (List.mem_append_right _ hz)
    And.intro (g.2.2.1 _ hm) (B.total _ hm (leads_spec (g.2.1 z hz)).1.1 (leads_spec (g.2.1 z hz)).1.2.1 (g.2.2.1 _ hm))
  simp only [keyed, tested, stubs] at hK hL hT
  simp only [actConfirm, dealing, T.live, T.counted]
  cases c.live x s with
  | none => rfl
  | some y =>
  cases hH : countedHere .none x s b i with
  | none => rfl
  | some H =>
  cases s.party i with
  | none => rfl
  | some q =>
  simp only [Option.map_some, Option.bind_some, T.complaint]
  cases hp : complaintOf .none x s b i H l with
  | none => rfl
  | some zs =>
  simp only [hH, hp, Option.bind_some, Option.map_some, Option.getD_some, List.forall_mem_map, List.map_map, comp_def,
    List.map_id', List.nil_append] at hK hL hT
  simp only [Option.map_some, Option.bind_some, off, Bool.false_eq_true, if_false, T.prevFor, T.failed, Bool.false_or]
  by_cases hn : zs.length = s.f + 1
  swap
  · simp [stubsOk, placesOk, off, hn]
  rw [List.take_of_length_le hn.le] at hK hL hT
  have hf : ∀ z ∈ zs, (O.S z).h = z.h ∧ (O.S z).part = z.part := fun z hz =>
    ⟨congrArg (·.h) (hL z hz).2.2, congrArg (·.part) (hL z hz).2.2⟩
  have e1 : placesOk .none s (zs.map O.S) = placesOk .none s zs := by
    simp only [placesOk, List.map_map, List.length_map]
    rw [show zs.map ((·.h) ∘ O.S) = zs.map (·.h) from List.map_congr_left fun z hz => (hf z hz).1]
  obtain ⟨z0, rest, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < zs.length)
  have hr := hT z0 List.mem_cons_self
  have e2 : (((z0 :: rest).map O.S).all fun lf => stubOk .none s i (O.hd H) l lf.h lf) = true := by
    simp only [List.all_map, List.all_eq_true, comp_def]
    intro z hz
    obtain ⟨a, b1, -, b3, b4, -⟩ := leads_spec (hL z hz).1
    have k := (hL z hz).2.2
    simp only [stubOk, off, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, (hf z hz).1]
    exact ⟨⟨a, (hL z hz).2.1⟩, (congrArg (·.sid) k).trans b1, congrArg (·.b) k, (congrArg (·.i) k).trans b3,
      (congrArg (·.l) k).trans b4, trivial⟩
  have e3 : ((z0 :: rest).all (leads D way s i H l)) = true := List.all_eq_true.2 fun z hz => (hL z hz).1
  rw [stubsOk, e1, e2, e3, totalAt_eq R, hr.2, hr.1]
  by_cases hq : placesOk .none s (z0 :: rest) = true
  swap
  · simp [hq]
  simp only [List.map_cons, List.head?_cons, hq, Option.filter_some, if_true, Option.map_some, Option.toList_some,
    List.forall_mem_singleton] at hK
  have e4 : c'.testHere .none (O.proc x) s i (O.hd H) l ((z0 :: rest).map O.S) = testHere D c x way s i H l (z0 :: rest) := by
    rw [Ctx.testHere, testHere, onHeld_eq R T, agreeOn, keyFrom_eq R, keyFrom_congr hf]
    exact congrArg _ (agree_eq R hK hr.2)
  rw [e4]
  exact when_map Iff.rfl fun _ => rfl

include X
theorem rebuild_turn {s b i js} (B : Fit c x way D O (.deal (.rebuild s b i js)))
    (g : guard c x way D (.deal (.rebuild s b i js))) :
    c'.actRebuild .none (O.proc x) s b i js = (dealing D c au x way (.rebuild s b i js)).map (O.res x.party) := by
  have hK := B.key g
  have hL := @tested_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ R _ B g
  have ef : forwarded (O.proc x) s b i js = forwarded x s b i js := by
    refine List.filterMap_congr fun h _ => ?_
    rw [T.frame]
    cases x.frame s h (3, none, b, i) with
    | none => rfl
    | some p => cases p <;> rfl
  rw [actRebuild_eq, ef]
  have er : dealing D c au x way (.rebuild s b i js) = (c.live x s).bind fun y => (countedHere .none x s b i).bind fun H =>
      (s.party i).bind fun q => let lvs := forwarded x s b i js
      if decide (y.1 ≠ i) && (x.ptsOn s i H).isNone && (c.prevFor .none x s b).isSome &&
          (placesOk .none s lvs && lvs.all fun lf => valid D c way s i H y.1 lf.h lf) &&
          !(s.members.any fun h => x.madeTo s y.1 h (5, none, b, i)) then
        if testHere D c x way s i H y.1 lvs then some { facts := [.keyed s i H ((c.keyFrom s lvs).headD 0),
          .pts s i H ((c.layout s H.prev).map (c.ptFrom s i H y.1 (c.keyFrom s lvs) (c.itemFrom s i H y.1 lvs)))] }
        else some { facts := .failed s b i q ::
          (s.members.filter fun h => decide (h ≠ i)).map fun h => toPosition s y.1 h (.complaint i b (lvs.map (stub D))) }
      else none := rfl
  have et : tested c x (.deal (.rebuild s b i js)) = ((c.live x s).bind fun y => (countedHere .none x s b i).map fun H =>
      ((forwarded x s b i js).take (s.f + 1)).map (s, i, H, y.1, ·)).getD [] := rfl
  simp only [keyed, et, stubs] at hK
  simp only [et] at hL
  rw [er, T.live, T.counted]
  generalize forwarded x s b i js = lvs at *
  cases hy : c.live x s with
  | none => rfl
  | some y =>
  cases hH : countedHere .none x s b i with
  | none => rfl
  | some H =>
  cases s.party i with
  | none => rfl
  | some q =>
  simp only [hy, hH, Option.bind_some, Option.map_some, Option.getD_some, List.map_map, comp_def, List.map_id',
    List.append_nil] at hK hL
  simp only [Option.map_some, Option.bind_some, T.ptsOn, T.prevFor, T.madeTo, List.append_nil, leavesOk]
  by_cases hq : placesOk .none s lvs = true
  swap
  · simp [hq]
  have hn := places_len hq
  rw [List.take_of_length_le hn.le] at hK hL
  have hL' := fun lf (hl : lf ∈ lvs) => hL (List.mem_map_of_mem hl)
  rw [List.all_eq_true.2 fun lf hl => (hL' lf hl).1, List.all_eq_true.2 fun lf hl => (hL' lf hl).2.1]
  have es : (lvs.map (stub D)).map O.S = lvs := by
    rw [List.map_map]; exact (List.map_congr_left fun lf hl => (hL' lf hl).2.2.1).trans (List.map_id _)
  obtain ⟨z0, rest, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < lvs.length)
  simp only [List.map_cons, List.head?_cons, hq, Option.filter_some, if_true, Option.map_some, Option.toList_some,
    List.forall_mem_singleton] at hK
  have e4 : c'.testHere .none (O.proc x) s i (O.hd H) y.1 (z0 :: rest) = testHere D c x way s i H y.1 (z0 :: rest) := by
    rw [Ctx.testHere, testHere, onHeld_eq R T, agreeOn, keyFrom_eq R]
    exact congrArg _ (agree_eq R hK (hL' z0 List.mem_cons_self).2.2.2)
  rw [e4, keyFrom_eq R, itemFrom_eq R, ptFrom_eq R, layout_eq R]
  split_ifs
  · rfl
  · simp only [Option.map_some, Opn.res, List.map_cons (f := O.fact _), List.map_map, List.map_nil, comp_def,
      toPosition_fact (X s y (live_joined hy)), Opn.pay, es]
    rfl
  · rfl

theorem relay_turn {s b i l js} (B : Fit c x way D O (.deal (.relay s b i l js)))
    (g : guard c x way D (.deal (.relay s b i l js))) :
    c'.actRelay .none (O.proc x) s b i l js = (dealing D c au x way (.relay s b i l js)).map (O.res x.party) := by
  have hK := B.key g
  have hL := @tested_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ R _ B g
  simp only [keyed, tested] at hK hL
  simp only [actRelay, dealing, T.live, T.counted]
  cases hy : c.live x s with
  | none => rfl
  | some y =>
  cases hH : countedHere .none x s b i with
  | none => rfl
  | some H =>
  cases s.party i with
  | none => rfl
  | some q =>
  simp only [hH, Option.map_some, Option.getD_some] at hK hL
  by_cases hn : js.length = s.f + 1
  swap
  · simp [off, hn]
  rw [List.take_of_length_le hn.le] at hK hL
  have e : ∀ h ∈ js, c'.helpFrom .none (O.proc x) s b i (O.hd H) y.1 h = helpFrom D c x way s b i H y.1 h := fun h hh => by
    simp only [Ctx.helpFrom, helpFrom, T.frame, testHd_none, off, Bool.false_or]
    cases hp : x.frame s h (6, none, b, i) with
    | none => rfl
    | some p =>
    cases p <;> try rfl
    rename_i i' b' k lf
    obtain ⟨h1, h2, -, h4⟩ := hL (List.mem_filterMap.2 ⟨h, hh, by rw [hp]; rfl⟩)
    have h5 := agree_eq R (hK (s, i, H, h, lf.h, k) (List.mem_filterMap.2 ⟨h, hh, by rw [hp]; rfl⟩)) h4
    simp only [Option.map_some, Option.bind_some, Opn.pay, slice_eq R, stream_eq R, hd_b, hd_prev]
    by_cases e : lf.h = y.1
    · rw [← e, h1, h2, h5]
    · rw [Bool.eq_false_iff.2 fun k => e (leafOk_at k).2, Bool.eq_false_iff.2 fun k => e (valid_h k)]
      rfl
  have ea : (js.all fun h => (c'.helpFrom .none (O.proc x) s b i (O.hd H) y.1 h).isSome) =
      js.all fun h => (helpFrom D c x way s b i H y.1 h).isSome := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun h hh => by rw [e h hh]
  simp only [Option.map_some, Option.bind_some, T.failed, onHeld_eq R T, T.complaint, Option.isSome_map, T.madeTo,
    cols_eq R, atPosition_eq R, hd_prev, off, Bool.false_or, Bool.false_eq_true, if_false, ea]
  refine when_map Iff.rfl fun _ => ?_
  simp only [Opn.res, List.map_cons, List.map_nil, toPosition_fact (X s y (live_joined hy)), Opn.pay, atPosition]
  congr 4
  exact List.map_congr_left fun k _ => congrFun (interp_congr c.I fun h hh => by rw [e h (List.mem_of_mem_take hh)]) _

theorem answer_turn {s b h} (B : Fit c x way D O (.deal (.answer s b h))) :
    c'.actAnswer .none au' (O.proc x) s b h = (dealing D c au x way (.answer s b h)).map (O.res x.party) := by
  simp only [actAnswer, dealing, T.live, T.dealtHd, T.frame]
  cases hy : c.live x s with
  | none => rfl
  | some y =>
  rw [Proc.dealtHd]
  cases hd : x.dealtAt s b with
  | none => rfl
  | some z =>
  obtain ⟨ks, H⟩ := z
  cases x.frame s h (17, none, b, 0) with
  | none => rfl
  | some p =>
  cases p <;> try rfl
  rename_i H' ls
  simp only [Option.map_some, Option.bind_some, Opn.pay, (hd_inj R).eq_iff, T.goodCount, T.madeTo, T.firstGood,
    Option.isNone_map, off, Bool.false_eq_true, if_false]
  refine when_map Iff.rfl fun e => ?_
  simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at e
  simp only [Opn.res, List.map_cons, List.map_nil, toPosition_fact (X s y (live_joined hy)), Opn.pay, Opn.sts,
    List.map_filterMap, Option.map_map, comp_def]
  congr 4
  by_cases hh : h ∈ s.members
  swap
  · simp [leafAt, hh]
  simp only [hh, decide_true, Bool.and_true]
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun l hl => ?_
  have hl := (List.mem_filter.1 hl).1
  exact Dealing.leafAt_root hh ((B.own s ks H y l (dealtAt_mem hd) (live_joined hy) (e.1.2.2 l hl)
    fun h0 => e.1.1.2.1 (h0 ▸ hl)) :)

theorem forward_turn {s b i l} (B : Fit c x way D O (.deal (.forward s b i l))) (g : guard c x way D (.deal (.forward s b i l))) :
    c'.actForward .none (O.proc x) s b i l = (dealing D c au x way (.forward s b i l)).map (O.res x.party) := by
  obtain ⟨z, hz, y, hy, e⟩ := g.2.2.2.1 s b i l rfl
  obtain ⟨hL, hv, -⟩ := tested_ok R B g hz
  simp only [tested, Option.mem_toList, Option.bind_eq_some_iff] at hz
  obtain ⟨H, hH, p, hp, hz⟩ := hz
  cases p <;> try cases hz
  rename_i b' sts lvs
  obtain ⟨lf, hf, rfl⟩ := Option.map_eq_some_iff.1 hz
  dsimp only at hv hL e
  rw [e] at hv hL
  have e1 : (lvs.find? fun lf => c'.leafOk .none s i (O.hd H) l y.1 lf) = some lf := by
    cases e0 : lvs.find? fun lf => c'.leafOk .none s i (O.hd H) l y.1 lf with
    | none => exact absurd hL (List.find?_eq_none.1 e0 lf (List.mem_of_find?_eq_some hf))
    | some lf' => exact (leafOk_at (List.find?_some e0)).1.symm.trans (leafOk_at hL).1
  simp only [actForward, dealing, T.live, T.firstHd, T.frame, Option.mem_def.1 hy, hH, hp, Option.map_some, Option.bind_some,
    Opn.pay, e1, hf, Option.filter_some, hv, if_true, T.madeTo, off, Bool.false_eq_true, if_false]
  refine when_map Iff.rfl fun _ => ?_
  simp only [Opn.res, List.map_cons, List.map_nil, toPosition_fact (X s y (live_joined hy)), Opn.pay]
end Gyre.Async.Hashed.Turn
