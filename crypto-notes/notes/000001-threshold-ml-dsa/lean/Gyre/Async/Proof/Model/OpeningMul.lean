import Gyre.Async.Proof.Model.OpeningKings

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem ok_proofEcho (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {run j : ℕ}
    (ha : c.actProofEcho Faults.none x s st run j = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actProofEcho, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true] at ha
  obtain ⟨y, hy, pub, hm, pf, hpf, ⟨hform, -⟩, rfl⟩ := ha
  have hj := (live_spec hy).2
  refine addsOk_all hj ⟨firstProof_mem hpf, pub, (mulOn_run H hxm hj hm).1, ?_⟩ (by simp) (fun _ => trivial)
    fun _ => rfl
  unfold Ctx.proofForm at hform
  split_ifs at hform ⊢
  · simp only [flag_off, Bool.false_or, Bool.and_eq_true] at hform
    exact hform.1.1
  · exact (of_decide_eq_true hform).2.2

theorem ok_proofHold {s : Sid P A} {st : Step} {run j : ℕ}
    (ha : c.actProofHold Faults.none x s st run j = some r) : AddsOk c σ pid x r := by
  simp only [Ctx.actProofHold, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, flag_off,
    Bool.false_or, Bool.and_eq_true] at ha
  obtain ⟨y, -, pf, -, ⟨⟨he, -⟩, -⟩, rfl⟩ := ha
  exact addsOk_one (show _ ∈ x.mem by simpa [Proc.has] using he) (by simp)

theorem ok_endsShow (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {run j : ℕ}
    (ha : c.actEndsShow Faults.none x s st run j = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actEndsShow, flag_off, Bool.false_eq_true, if_false, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, hy, pub, hm, pf, hpf, -, rfl⟩ := ha
  have hj := (live_spec hy).2
  obtain ⟨hR, hag⟩ := mulOn_run H hxm hj hm
  refine addsOk_all hj trivial (by simp) (fun _ => ⟨pub, pf, ?_, had_of_mem hxm (heldProof_mem hpf),
    endsOn_congr hag _ _ _ _⟩) fun _ => rfl
  obtain ⟨-, pub', hR', k⟩ := H.inv.facts x hxm _ (H.inv.facts x hxm _ (heldProof_mem hpf))
  rw [runMul_unique H hR' hR] at k
  exact hR.imp_left fun h => ⟨h.1, h.2, by simpa only [h.1, if_true] using k⟩

theorem ok_endsDec (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {run j : ℕ}
    {js : List ℕ} (ha : c.actEndsDec Faults.none x s st run j js = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actEndsDec, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true] at ha
  obtain ⟨y, hy, ⟨-, hdec⟩, rfl⟩ := ha
  obtain ⟨hjs, hq, hsome, hon⟩ := decodes_spec hdec
  have hj := (live_spec hy).2
  have hro := live_committee H hxm hy
  have hpay : ∀ h ∈ js, c.honest s h = true → ∃ pub pf, RunMul c σ s st run pub ∧ σ.Had (.proofHeld s st run j pf) ∧
      (x.vecOf s h (15, some st, run, j)).getD [] = c.endsOn Faults.none s pub st run j pf (c.truePt s h) := by
    intro h hhj hhon
    obtain ⟨xs, hxs⟩ := hsome h hhj
    obtain ⟨pub, pf, k1, k2, k3⟩ := got_true H hx hj (vecOf_ends hxs) rfl hhon
    exact ⟨pub, pf, k1.imp_left fun k => ⟨k.1, k.2.1⟩, k2, by rw [hxs, Option.getD_some, k3]⟩
  obtain ⟨h0, h0j, h0h⟩ := exists_honest c hro hjs hq
  obtain ⟨pub, pf, hR, hheld, -⟩ := hpay h0 h0j h0h
  refine addsOk_one ⟨pub, pf, hR, hheld, ends_true c Faults.none hro pub st run j pf hjs hq (fun h hhj hhon => ?_) hon⟩
    (by simp)
  obtain ⟨pub', pf', hR', hh', e⟩ := hpay h hhj hhon
  rwa [runMul_unique H hR' hR, H.oneProof.1 s st run j pf' pf hh' hheld] at e

theorem stepVals_mul {s : Sid P A} {st : Step} {pub : Pub P A} (h : c.PrescribedM Faults.none σ s st pub)
    (pt : ℕ → Header P A → Val → A) :
    c.stepVals Faults.none s pub.first st pt = c.stepVals Faults.none s pub st pt := by
  obtain ⟨k, rfl⟩ := pre_of_mul h.1.2
  exact stepVals_first k

theorem ok_mulSend (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {salts : List ℕ}
    (ha : c.actMulSend Faults.none x s st salts = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actMulSend, flag_off, Bool.false_eq_true, if_false, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true', Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, hy, pub, hg, ⟨-, hno⟩, rfl⟩ := ha
  have hj := (live_spec hy).2
  have hu := gate_used H hxm hg
  have hM := (hu.1.resolve_left fun k => absurd k.1 (by decide)).2
  have hag := used_agree H hxm hj hu
  have rest : ∀ {b b' : Prop} [Decidable b] [Decidable b'] {p1 p2 : ℕ → Pay P A} {s' st' run j pf},
      Fact.proved s' st' run j pf ∉ (if b then (if b' then [Fact.opened s st []] else []) else
        toAll s y.1 p1 ++ toAll s y.1 p2) := by
    intro b b' _ _ p1 p2 s' st' run j pf k
    split_ifs at k
    · simp at k
    · simp at k
    · rcases List.mem_append.1 k with k | k <;> exact proved_not_toAll k
  refine ⟨List.forall_mem_cons.2 ⟨factOk_with hu, List.forall_mem_cons.2 ⟨⟨y.2, List.mem_append_right _ hj⟩,
    fun z hz => ?_⟩⟩, by simp, fun s' st' run j pf k => ?_⟩
  · split_ifs at hz with hxs hop
    · rw [List.mem_singleton.1 hz]
      exact opened_nil hM.1.1 ((stepVals_mul hM _).trans hxs)
    · simp at hz
    · rcases List.mem_append.1 hz with hz | hz
      · refine toAll_ok (List.mem_append_right _ hj) (fun l => ?_) (fun _ _ _ _ e => ?_) z hz
        · exact ⟨pub, hM, mulVals_congr hag st y.1 l⟩
        · cases e
      · refine toAll_ok (List.mem_append_right _ hj) (fun l => ?_) (fun _ _ _ _ e => ?_) z hz
        · exact ⟨pub, salts, hM, proofOn_congr hag st y.1 salts⟩
        · cases e
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · obtain ⟨⟩ := (List.mem_cons.1 ((List.mem_cons.1 k).resolve_left (by simp))).resolve_right rest
    refine ⟨not_proved hno, fun j' pf' k' => ?_⟩
    obtain ⟨⟩ := (List.mem_cons.1 ((List.mem_cons.1 k').resolve_left (by simp))).resolve_right rest
    rfl

theorem takeVec_spec {s : Sid P A} {st : Step} {k : ℕ} {D : List (Stmts P A)} {m j : ℕ} {pf : Proof P A}
    {xs : List A} (h : c.takeVec Faults.none x s st k D m j = some (pf, xs)) :
    (∃ salt, .got s j (.mulVec st xs salt) ∈ x.mem ∧ pf.hashes[k - 1]? = some (xs, salt)) ∧
      Ctx.stands Faults.none x s st 2 j = some pf ∧ xs.length = m + 1 ∧ c.sumMeets s D st j k pf xs := by
  obtain ⟨pay, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hm, hn⟩ := frame_mem hp
  cases pay
  case mulVec st' xs' salt =>
    obtain rfl : st' = st := by simpa [Pay.name] using hn
    simp only [flag_off, Bool.false_or, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at h
    obtain ⟨pf', hpf, ⟨⟨hlen, hhash⟩, hsum⟩, rfl, rfl⟩ := h
    exact ⟨⟨salt, hm, hhash⟩, hpf, hlen, hsum⟩
  all_goals cases h

theorem ok_mulKing (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {js : List ℕ}
    {m : ℕ} (ha : c.actMulKing Faults.none x s st js m = some r)
    (hL : ∀ s st j k D pf xs, .took s st j k D pf xs ∈ r.facts → ¬ c.LuckyVec s st j k D pf xs) :
    AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actMulKing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨y, hy, pub, hm, zs, hzs, ⟨⟨-, hjs⟩, hlen⟩, rfl⟩ := ha
  have hj := (live_spec hy).2
  have hro := live_committee H hxm hy
  have hq : 2 * s.f + 1 ≤ js.length := by simpa [Ctx.quorum, Faults.none] using hlen.ge
  have hR := (mulOn_run H hxm hj hm).1
  have hM := hR.two
  obtain ⟨hw, hlook⟩ := takes_spec hzs
  obtain ⟨h0, h0j, h0h⟩ := exists_honest c hro hjs hq
  obtain ⟨z0, -, hz0⟩ := hlook h0 h0j
  obtain ⟨⟨salt0, hg0, -⟩, -, hl0, -⟩ := takeVec_spec hz0
  obtain ⟨pub1, hp1, e1⟩ := got_true H hx hj hg0 rfl h0h
  rw [prescM_unique H.good H.oneDec hp1 hM] at e1
  have epub := view_mul hM.2.1 hM.1.2
  have hT := (mulTrue_of_presc hM.1).1
  rw [deal_first] at hT
  have htrue : ∀ w ∈ zs, w.2.2 = c.mulVals Faults.none s pub st w.1 y.1 (c.truePt s w.1) := by
    intro w hwz
    obtain ⟨⟨salt, -, hhash⟩, hpf, hlw, hsum⟩ := takeVec_spec (hw w hwz)
    obtain ⟨hheld, hmeet⟩ := stands_spec H hxm hR hpf
    obtain ⟨-, _, -, hts⟩ := H.inv.facts x hxm _ (H.inv.facts x hxm _ hheld)
    by_contra hne
    refine hL s st w.1 y.1 pub.deals w.2.1 w.2.2
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hwz)))
      ⟨pub.vals, hT, hM.2.2, epub ▸ hmeet, ⟨salt, hhash⟩, hsum, by simpa using hts, ?_, epub ▸ hne⟩
    rw [← epub, hlw, mulVals_length c _ s pub _ w.1 h0 y.1 _ (c.truePt s h0), ← e1, hl0]
  have hvec : ∀ g, (fun h => ((zs.lookup h).map fun z => z.2.getD g 0).getD 0) =
      fun h => (((zs.lookup h).map (·.2)).getD []).getD g 0 := fun g => by
    funext h
    cases zs.lookup h <;> simp
  have hking := mulKing_true c Faults.none hro pub st y.1 (vec := fun h => ((zs.lookup h).map (·.2)).getD [])
    hjs hq (fun h hh => by
      obtain ⟨z, hz, -⟩ := hlook h hh
      simp only [hz, Option.map_some, Option.getD_some]
      exact htrue (h, z) (lookup_mem hz)) (fun h hh => by
      obtain ⟨z, hz, hg⟩ := hlook h hh
      simp only [hz, Option.map_some, Option.getD_some]
      exact (takeVec_spec hg).2.2.1)
  refine addsOk_facts (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, fun z hz => ?_⟩,
    toAll_ok (List.mem_append_right _ hj) (fun l => ⟨pub.first, hM.1.1, Or.inr ⟨rfl, hM.1.2⟩, ?_⟩)
      fun _ _ _ _ e => by cases e⟩) fun _ _ _ _ _ k => ?_
  · obtain ⟨w, hwz, rfl⟩ := List.mem_map.1 hz
    exact ⟨pub, hM, rfl, htrue w hwz⟩
  · simp only [hvec]
    rw [stepVals_mul hM]
    exact hking
  · rcases List.mem_append.1 k with k | k
    · simp at k
    · exact proved_not_toAll k

end Opening

end Gyre.Async
