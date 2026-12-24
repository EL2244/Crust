import Gyre.Async.Proof.Model.OpeningActs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem group_mem {f : ℕ} {ds : List ℕ} {k l : ℕ} (hk : k ∈ ds) (hl : l ∈ groupOf f ds k) : l ∈ ds := by
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hl
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (List.length_pos_of_mem hk))]
  exact List.getElem_mem _

theorem keyedOn_mem {s : Sid P A} {i : ℕ} {Hd : Header P A} {k : A} (h : x.keyedOn s i Hd = some k) :
    Fact.keyed s i Hd k ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
  cases z <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
  exact hz

theorem keyHere_true (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {pub : Pub P A} {j k : ℕ} {sh : Share A}
    (hj : .joined s j sh ∈ x.mem) (hk : k ∈ Ctx.dealersOn Faults.none s pub) {y : ℕ × ℕ}
    (hy : y ∈ padPairs Faults.none s.f (Ctx.dealersOn Faults.none s pub) k j) {a : A}
    (ha : Ctx.keyHere Faults.none x s pub j y = some a) : a = c.trueKey Faults.none s pub.deal y.1 y.2 := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
  replace hl1 : l ∈ groupOf s.f (Ctx.dealersOn Faults.none s pub) k := hl1
  have hne : l ≠ j := by simpa using hl2
  obtain ⟨Hd, hH, ha⟩ := Option.bind_eq_some_iff.1 ha
  simp only [flag_off, Bool.false_eq_true, if_false] at ha
  simp only [Ctx.trueKey, hH, Option.map_some, Option.getD_some]
  obtain ⟨k1, k2, k3⟩ := H.keys x hxm s j sh hj
  split_ifs at ha with e
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨hz1, hz2⟩ := filter_some hz
    have e' : max j l = l := by omega
    rw [e', (k2 z.1 z.2 (dealtAt_mem hz1) l (Calc.dealer_member (group_mem hk hl1)) hne).2, of_decide_eq_true hz2]
  · have e' : max j l = j := by omega
    rcases Option.or_eq_some_iff.1 ha with ha | ⟨-, ha⟩
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ha
      rw [e', (k1 _ Hd z.1 z.2 (goodOn_mem hz) e).2]
    · rw [e', k3 _ Hd a (keyedOn_mem ha)]

theorem partVals_congr {F : Faults} {s : Sid P A} {st : Step} {ds : List ℕ} {k h : ℕ} {xs : List A}
    {key key' : ℕ → ℕ → A} (e : ∀ y ∈ padPairs F s.f ds k h, key y.1 y.2 = key' y.1 y.2) :
    c.partVals F s st ds k h xs key = c.partVals F s st ds k h xs key' := by
  unfold Ctx.partVals
  refine List.map_congr_left fun v _ => ?_
  rw [List.map_congr_left (g := c.padAt F s st key' h v) fun y hy => by simp only [Ctx.padAt, e y hy]]

theorem ok_part (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step}
    (ha : c.actPart Faults.none x s st = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actPart, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, flag_off,
    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨y, hy, pub, hg, ⟨⟨hmode, -⟩, -⟩, rfl⟩ := ha
  have hj := (live_spec hy).2
  obtain ⟨hpre, hag⟩ := gate_one H hxm hj hg
  refine addsOk_facts (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2
    ⟨factOk_with (gate_used H hxm hg), fun z hz => ?_⟩, fun z hz => ?_⟩, fun z hz => ?_⟩) fun _ _ _ _ _ k => ?_
  · split_ifs at hz with hxs
    · rw [List.mem_singleton.1 hz]
      exact opened_nil hpre hxs
    · simp at hz
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
    obtain ⟨hk3, hk4⟩ := List.mem_filter.1 hk1
    have hd : k ∈ Ctx.dealersOn Faults.none s pub := List.mem_of_mem_take hk3
    have hp : PayOk c σ s y.1 k (.part st (c.partVals Faults.none s st (Ctx.dealersOn Faults.none s pub) k y.1
        (c.stepVals Faults.none s pub st (c.myPt x s))
        fun i l => (Ctx.keyHere Faults.none x s pub y.1 (i, l)).getD 0)) := by
      refine ⟨pub, ⟨hpre, hmode⟩, of_decide_eq_true hk4, hd, ?_⟩
      rw [stepVals_congr hag]
      refine partVals_congr fun w hw => ?_
      obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hk2 w hw)
      rw [← keyHere_true H hxm hj hd hw e, e, Option.getD_some]
    by_cases e : k = y.1
    · rw [if_pos e]
      subst e
      exact fun _ _ => ⟨y.1, y.2, List.mem_append_right _ hj, hp, fun _ _ _ e => by cases e⟩
    · rw [if_neg e]
      exact fun _ => ⟨y.1, y.2, List.mem_append_right _ hj, hp, fun _ _ _ e => by cases e⟩
  · split_ifs at hz
    · simp at hz
    · rw [List.mem_singleton.1 hz]
      trivial
  · simp only [List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq, false_or] at k
    rcases k with (k | ⟨a, -, k⟩) | k <;> split_ifs at k <;> simp at k

theorem ok_kingSum (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step}
    (ha : c.actKingSum Faults.none x s st = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actKingSum, groupIn, flag_off, Bool.false_eq_true, if_false, Bool.false_or, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨y, hy, pub, hm, ⟨⟨hk, -⟩, hv⟩, rfl⟩ := ha
  have hj := (live_spec hy).2
  have hK := (mulOn_run H hxm hj hm).1.one
  refine addsOk_all hj trivial (by simp) (fun _ => ⟨pub, fun h => if c.honest s h = true then
    c.trueParts Faults.none s pub st h y.1 else (x.vecOf s h (19, some st, 1, 0)).getD [], hK, List.mem_of_mem_take hk,
    fun h hh => if_pos hh, ?_⟩) fun _ => rfl
  rw [Ctx.listLen, stepVals_length c _ s pub st _ (c.truePt s 0)]
  refine List.map_congr_left fun i _ => congrArg List.sum (List.map_congr_left fun h hh => ?_)
  by_cases hon : c.honest s h = true
  · obtain ⟨v, e, -⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 hv h hh)
    obtain ⟨pub', hp', -, -, e'⟩ := got_true H hx hj (vecOf_part e) rfl hon
    simp only [hon, if_true, e, Option.getD_some, e', presc_unique H.good H.oneDec hp'.1 hK.1]
  · simp only [hon, Bool.false_eq_true, if_false]

theorem ok_digestEcho (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step}
    (ha : c.actDigestEcho Faults.none x s st = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actDigestEcho, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, hy, pub, hm, -, rfl⟩ := ha
  have hj := (live_spec hy).2
  refine addsOk_all hj ⟨pub, (mulOn_run H hxm hj hm).1.one, rfl, ?_⟩ (by simp) (fun _ => trivial) fun _ => rfl
  simp only [joinSums, List.length_map, List.length_range, Ctx.listLen]
  exact stepVals_length c _ s pub st _ _

theorem ok_digestHold {s : Sid P A} {st : Step} (ha : c.actDigestHold Faults.none x s st = some r) :
    AddsOk c σ pid x r := by
  simp only [Ctx.actDigestHold, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, -, dg, hd, -, rfl⟩ := ha
  exact addsOk_one (Calc.echoedDigest_mem hd).1 (by simp)

theorem held_digest (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {pub : Pub P A}
    (hK : c.PrescribedK Faults.none σ s st pub) {dg : Digest P A} (hd : x.heldDigest s st = some dg) :
    .digestHeld dg ∈ x.mem ∧ dg.sid = s ∧ dg.st = st ∧ dg.deal = pub.deal ∧
      dg.sums.length = (c.stepVals Faults.none s pub st (c.truePt s 0)).length := by
  obtain ⟨h1, rfl, rfl⟩ := Calc.heldDigest_mem hd
  obtain ⟨pub', hp', h2, h3⟩ := H.inv.facts x hxm _ (H.inv.facts x hxm _ h1)
  obtain rfl := presc_unique H.good H.oneDec hp'.1 hK.1
  exact ⟨h1, rfl, rfl, h2, h3⟩

theorem not_proved {s : Sid P A} {st : Step} {run : ℕ} (h : x.provedIn s st run = false) (j : ℕ) (pf : Proof P A) :
    .proved s st run j pf ∉ x.mem := fun k => by
  simpa using List.any_eq_false.1 h _ k

theorem ok_check (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step}
    (ha : c.actCheck Faults.none x s st = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actCheck, flag_off, Bool.false_eq_true, if_false, Bool.false_or, Bool.not_eq_true',
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, hy, pub, hm, dg, hd, hno, rfl⟩ := ha
  have hj := (live_spec hy).2
  obtain ⟨hR, hag⟩ := mulOn_run H hxm hj hm
  obtain ⟨h1, h2, h3, h4, -⟩ := held_digest H hxm hR.one hd
  refine ⟨List.forall_mem_cons.2 ⟨⟨y.2, List.mem_append_right _ hj⟩, toAll_ok (List.mem_append_right _ hj)
    (fun _ => ⟨pub, dg, hR.one, had_of_mem hxm h1, h2, h4, h3, checkOn_congr hag _ _ _⟩) fun _ _ _ _ e => ?_⟩,
    by simp, fun s' st' run j pf k => ?_⟩
  · cases e
    exact List.mem_cons_self ..
  · obtain ⟨⟩ := (List.mem_cons.1 k).resolve_right proved_not_toAll
    refine ⟨not_proved hno, fun j' pf' k' => ?_⟩
    obtain ⟨⟩ := (List.mem_cons.1 k').resolve_right proved_not_toAll
    rfl

theorem stands_spec (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {run j : ℕ} {pub : Pub P A}
    (hR : RunMul c σ s st run pub) {pf : Proof P A} (h : Ctx.stands Faults.none x s st run j = some pf) :
    .proofHeld s st run j pf ∈ x.mem ∧ Ctx.endsMeet (c.endsOn Faults.none s pub st run j pf (c.truePt s j)) := by
  obtain ⟨h1, h2⟩ := filter_some h
  simp only [flag_off, Bool.false_eq_true, if_false, Bool.false_or, Option.any_eq_true, decide_eq_true_eq] at h1 h2
  obtain ⟨e, he, hmeet⟩ := h2
  obtain ⟨pub', pf', k1, k2, k3⟩ := H.inv.facts x hxm _ (endsAt_mem he)
  rw [runMul_unique H k1 hR, H.oneProof.1 s st run j pf' pf k2 (had_of_mem hxm (heldProof_mem h1))] at k3
  exact ⟨heldProof_mem h1, k3 ▸ hmeet⟩

theorem takes_spec {α : Type} {js : List ℕ} {g : ℕ → Option α} {zs : List (ℕ × α)}
    (h : js.mapM (fun j => (g j).map fun z => (j, z)) = some zs) :
    (∀ w ∈ zs, g w.1 = some w.2) ∧ ∀ h' ∈ js, ∃ z, zs.lookup h' = some z ∧ g h' = some z := by
  obtain ⟨hl, hget⟩ := mapM_spec h
  have hw : ∀ w ∈ zs, g w.1 = some w.2 := by
    intro w hwz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwz
    obtain ⟨a, -, ha⟩ := hget i _ (List.getElem?_eq_getElem hi)
    obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 ha
    rw [← e]
    exact hz
  have hkeys : zs.map (·.1) = js := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map]
    obtain ⟨a, ha, hb⟩ := hget i _ (List.getElem?_eq_getElem (by simpa using h1))
    obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.1 hb
    rw [List.getElem?_eq_getElem h2] at ha
    rw [← e]
    exact (Option.some.inj ha).symm
  refine ⟨hw, fun h' hh => ?_⟩
  obtain ⟨z, hz⟩ := lookup_some (hkeys ▸ hh)
  exact ⟨z, hz, hw _ (lookup_mem hz)⟩

theorem ok_takeSums (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {js : List ℕ}
    (ha : c.actTake Faults.none x s st js = some r) (hS : ∀ dg, .tookSums dg ∈ r.facts → ¬ c.LuckySums dg)
    (hC : ∀ s st j pf, .tookCheck s st j pf ∈ r.facts → ¬ c.LuckyCheck s st j pf) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actTake, Ctx.weighed, flag_off, Bool.false_eq_true, if_false, Bool.false_or, Bool.or_false,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at ha
  obtain ⟨y, hy, pub, hm, dg, hd, zs, hzs, ⟨⟨⟨-, hjs⟩, hlen⟩, hon, hzero⟩, rfl⟩ := ha
  have hj := (live_spec hy).2
  have hro := live_committee H hxm hy
  have hR := (mulOn_run H hxm hj hm).1
  obtain ⟨-, rfl, rfl, h4, h5⟩ := held_digest H hxm hR.one hd
  obtain ⟨hT, epub⟩ := mulTrue_of_presc hR.one
  rw [← h4] at hT epub
  obtain ⟨-, hlook⟩ := takes_spec hzs
  have hG : ∃ G : List ℕ, G.Sublist js ∧ 2 * dg.sid.f < G.length ∧ ∀ h ∈ G, ((zs.lookup h).map (·.ts)).getD [] =
      [c.chkOn Faults.none dg.sid pub dg.st h dg (c.truePt dg.sid h)] := by
    cases hp : (c.shapeOn Faults.none dg.sid pub).proved
    · refine ⟨js.filter fun j => c.honest dg.sid j, List.filter_sublist, ?_, fun h hh => ?_⟩
      · have := honest_count c hro hjs
        simp only [hp, Bool.false_eq_true, if_false] at hlen
        omega
      · obtain ⟨pf, e1, e2⟩ := hlook h (List.mem_filter.1 hh).1
        obtain ⟨k1, k2⟩ := filter_some e2
        simp only [hp, Bool.false_and, Bool.false_eq_true, if_false, flag_off, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq] at k1 k2
        obtain ⟨pub', dg', hp', -, -, -, -, e⟩ := got_true H hx hj (firstProof_mem k1) rfl (List.mem_filter.1 hh).2
        rw [presc_unique H.good H.oneDec hp'.1 hR.one.1] at e
        obtain rfl : dg' = dg := Option.some.inj ((congrArg Proof.dg e).symm.trans k2.1)
        rw [e1, Option.map_some, Option.getD_some, e]
        rfl
    · refine ⟨js, List.Sublist.refl _, by simp only [hp, if_true] at hlen; omega, fun h hh => ?_⟩
      obtain ⟨pf, e1, e2⟩ := hlook h hh
      obtain ⟨k1, k2⟩ := filter_some e2
      simp only [hp, flag_off, Bool.not_false, Bool.and_self, if_true, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq] at k1 k2
      have hmeet := (stands_spec H hxm hR k1).2
      have hu : pf.ts.headD 0 = c.chkOn Faults.none dg.sid pub dg.st h dg (c.truePt dg.sid h) := by
        by_contra hne
        refine hC dg.sid dg.st h pf (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.2 ⟨(h, pf), lookup_mem e1, rfl⟩))) ⟨dg, pub.vals, k2.1, rfl, rfl, hT, ?_, epub ▸ hmeet, epub ▸ hne⟩
        rw [h4, ← shapeOn_eq (presc_ne hR.one.1)]
        exact hp
      rw [e1, Option.map_some, Option.getD_some, ← hu]
      obtain ⟨u, e⟩ := List.length_eq_one_iff.1 k2.2
      rw [e]
      rfl
  obtain ⟨G, g1, g2, g3⟩ := hG
  rw [take_true c Faults.none hro pub dg.st dg hjs g1 g2 g3 hon, List.singleton_inj] at hzero
  have hs : dg.sums = c.stepVals Faults.none dg.sid pub dg.st (c.truePt dg.sid 0) := by
    by_contra hne
    exact hS dg (List.mem_cons_self ..) ⟨pub.vals, hT, epub ▸ h5, epub ▸ hzero.symm, epub ▸ hne⟩
  refine addsOk_facts (List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨⟨pub, hR.one.1, by rw [hs]⟩,
    fun z hz => ?_⟩⟩) fun _ _ _ _ _ k => by simp at k
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
  trivial

theorem ok_fallback {s : Sid P A} (ha : c.actFallback x s = some r) : AddsOk c σ pid x r := by
  simp only [Ctx.actFallback, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, -, -, rfl⟩ := ha
  exact addsOk_one trivial (by simp)

end Opening

end Gyre.Async
