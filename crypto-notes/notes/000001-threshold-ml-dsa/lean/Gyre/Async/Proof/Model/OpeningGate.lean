import Gyre.Async.Proof.Model.OpeningState
import Gyre.Async.Proof.Model.OpeningView

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A}

theorem pubHeld_of_pubFor (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A}
    (h : c.pubFor Faults.none x s st run = some pub) : σ.PubHeld s st pub := by
  obtain ⟨hds, hneed, -, hmsg, hnil, hfix⟩ := pubFor_spec h
  refine ⟨fun b D k => had_of_mem hxm ((dealsFor_spec hds).1 b D k), ?_, ?_⟩
  · split_ifs with hm
    · obtain ⟨a, ha⟩ := needs_msg_iff.1 hm
      refine ⟨fun e => ?_, fun i m k => had_of_mem hxm (hmsg i m k)⟩
      have k := serves_pos ((servedBy_attempt ha).1 (needsOn_spec.1 hneed).2).2
      rw [e] at k
      simp at k
    · refine hnil ?_
      cases ha : st.attemptNo with
      | none => rfl
      | some a => exact absurd (needs_msg_iff.2 ⟨a, ha⟩) hm
  · split_ifs at hfix ⊢
    · obtain ⟨js, e, k⟩ := hfix
      exact ⟨js, e, had_of_mem hxm k⟩
    · exact hfix

theorem pubHeld_first {s : Sid P A} {st : Step} {pub : Pub P A} (h : σ.PubHeld s st pub) : σ.PubHeld s st pub.first :=
  ⟨fun b D k => h.1 b D (by
    have k' : (pub.deals.take 1)[b]? = some D := k
    rw [List.getElem?_take] at k'
    split_ifs at k'
    exact k'), h.2⟩

theorem true_of_pubFor (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A}
    (h : c.pubFor Faults.none x s st run = some pub) :
    ∀ y ∈ pub.vals, c.TrueOpen Faults.none s pub.deal pub.msgs pub.acks y.1 y.2 := by
  have hheld := pubHeld_of_pubFor hxm h
  obtain ⟨hds, hneed, hop, -⟩ := pubFor_spec h
  obtain ⟨hkeys, hserv⟩ := needsOn_spec.1 hneed
  have hown : ∀ y ∈ pub.vals, ∃ p0, c.Prescribed Faults.none σ s y.1 p0 ∧
      c.TrueOpen Faults.none s p0.deal p0.msgs p0.acks y.1 y.2 := fun y hy => by
    obtain ⟨p0, h0, hx0⟩ := H.inv.facts x hxm _ (hop y hy)
    exact ⟨p0, h0, hx0 ▸ trueOpen_of_presc h0⟩
  intro y hy
  obtain ⟨p0, h0, t0⟩ := hown y hy
  have hu := hkeys ▸ key_mem hy
  have ed : p0.deal = pub.deal :=
    deals_compat H.oneDec h0.2.1 hheld (deal_get (presc_ne h0)) (deal_get (dealsFor_ne hds))
  have hc := msgs_compat H.oneDec h0.2.1 hheld
  rw [ed] at t0
  refine trueOpen_prefix H.good (prefix_of_compat hc ?_) t0
    fun hf => acks_eq H.oneDec h0.2.1 hheld hf (fix_up H.good hu hf)
  cases hr0 : y.1.attemptNo with
  | none =>
    rw [msgs_nil h0.2.1 hr0]
    exact Nat.zero_le _
  | some b =>
    obtain ⟨k1, k2⟩ := presc_needs h0
    have hb := both_vals (vals := p0.vals) (vals' := pub.vals) fun u xs xs' e e' => by
      obtain ⟨p1, h1, t1⟩ := hown _ e'
      refine true_eq H.good H.oneDec h0 h1 (h0.2.2.2.1 _ e) t1 fun q => ?_
      have q' := fix_up H.good (k1 ▸ key_mem e) q
      rw [needs_msg_iff.2 ⟨b, hr0⟩] at q'
      cases q'
    rw [ed] at k1 k2
    rw [k1, hkeys] at hb
    obtain ⟨k3, k4⟩ := (servedBy_attempt hr0).1 k2
    have hm : st.needs = some .msg := by
      rcases needs_needs H.good hu with e | e <;> rw [needs_msg_iff.2 ⟨b, hr0⟩] at e
      · cases e
      · exact e.symm
    obtain ⟨a, ha⟩ := needs_msg_iff.1 hm
    have hL := live_eq hr0 ha hb
    obtain ⟨a', ha', hle⟩ := needs_attemptSet H.good hu hr0 (hL ▸ live_of_runs hr0 k3)
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
    have k5 := ((servedBy_attempt ha).1 hserv).2
    rw [← hL] at k5 hle
    obtain ⟨j, hj, hjle⟩ := serves_mono k5 hle
    exact le_trans (le_of_eq (serves_agree (msgAt_compat hc) (signs_eq hr0 ha hb hle).2 k4 hj)) hjle

theorem gate_used (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A}
    (h : c.gate Faults.none x s st run = some pub) : FactOk c σ x (.used s st run pub) := by
  obtain ⟨hp, hstep, hruns, hrun, hpts⟩ := gate_spec h
  have hheld := pubHeld_of_pubFor hxm hp
  have htrue := true_of_pubFor H hxm hp
  obtain ⟨hds, hneed, -⟩ := pubFor_spec hp
  have hk := (dealsFor_spec hds).2
  refine ⟨?_, hpts⟩
  rcases hrun with rfl | ⟨rfl, hm⟩
  · exact Or.inl ⟨rfl, by simpa using hk, hheld, hneed, htrue, hstep, hruns⟩
  · refine Or.inr ⟨rfl, ⟨⟨?_, pubHeld_first hheld, ?_, ?_, ?_, ?_⟩, ?_⟩, hheld, by simpa using hk⟩
    · have := List.length_pos_iff.2 (dealsFor_ne hds)
      simp only [Pub.first, List.length_take]
      omega
    · rw [deal_first]
      exact hneed
    · rw [deal_first]
      exact htrue
    · simpa only [Ctx.hasStep, shapeOn_first] using hstep
    · unfold Ctx.runsOn
      rw [shapeOn_first]
      exact hruns
    · unfold Ctx.modeOn
      rw [shapeOn_first]
      exact hm

theorem counted_b {s : Sid P A} {b : ℕ} {sts : Stmts P A} {d : ℕ × Header P A}
    (h : d ∈ Ctx.counted Faults.none s b sts) : d.2.b = b := by
  obtain ⟨i, -, e⟩ := List.mem_filterMap.1 h
  obtain ⟨H, hH, rfl⟩ := Option.map_eq_some_iff.1 e
  have k := List.find?_some hH
  simp only [Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at k
  exact k.1

theorem gate_agree (hD : σ.OneDecision) (hF : c.OneFamily Faults.none σ) (hO : c.PointsOnHeld Faults.none σ)
    (hE : ∀ e, σ.Had (.held e) → σ.Had (.echoed e)) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {pub : Pub P A}
    {j : ℕ} {sh : Share A} (hj : .joined s j sh ∈ x.mem) (hheld : σ.PubHeld s st pub)
    (hpts : ∀ D ∈ Ctx.countedAll Faults.none s pub.deals, ∀ d ∈ D, ∃ xs, .pts s d.1 d.2 xs ∈ x.mem) :
    Agree c Faults.none s pub (c.myPt x s) (c.truePt s j) := by
  intro b d hd v hv
  have hb : b < pub.deals.length := by
    by_contra hb
    rw [List.getD_eq_default _ _ (by simpa [Ctx.countedAll] using hb)] at hd
    cases hd
  have e : (Ctx.countedAll Faults.none s pub.deals).getD b [] = Ctx.counted Faults.none s (b + 1) pub.deals[b] := by
    rw [List.getD_eq_getElem _ _ (by simpa [Ctx.countedAll] using hb)]
    simp [Ctx.countedAll]
  obtain ⟨ys, hys⟩ := hpts _ (by
    rw [List.getD_eq_getElem _ _ (by simpa [Ctx.countedAll] using hb)]
    exact List.getElem_mem _) d hd
  rw [e] at hd
  obtain ⟨xs, hxs⟩ := ptsOn_some hys
  have e1 := (hF s _ _ (hE _ (hheld.1 b _ (List.getElem?_eq_getElem hb))) d hd).2 x hxm j sh xs hj (ptsOn_mem hxs)
  obtain ⟨ds, h1, h2⟩ := hO x hxm s d.1 d.2 ys hys
  have hl : ds.length = b := by
    have k := counted_b hd
    simp only [Header.b, h2, Ctx.shapes, List.length_map, List.length_zipIdx] at k
    omega
  have e2 : ds = pub.deals.take b := by
    apply List.ext_getElem (by simp only [List.length_take]; omega)
    intro i k1 k2
    rw [List.getElem_take]
    exact (Entry.deal.inj (hD _ _ (had_of_mem hxm (h1 i _ (List.getElem?_eq_getElem k1)))
      (hheld.1 i _ (List.getElem?_eq_getElem (by omega))) rfl)).2.2
  rw [← shapes_take, ← e2, ← h2] at hv
  simp only [Ctx.myPt, hxs, Option.getD_some, e1]
  exact getD_map_idxOf _ hv

theorem echoed_of_held (I : Inv c σ) (e : Entry P A) (h : σ.Had (.held e)) : σ.Had (.echoed e) := by
  obtain ⟨z, hz, k⟩ := h
  exact ⟨z, hz, I.facts z hz _ k⟩

theorem used_agree (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A}
    {j : ℕ} {sh : Share A} (hj : .joined s j sh ∈ x.mem) (h : FactOk c σ x (.used s st run pub)) :
    Agree c Faults.none s pub (c.myPt x s) (c.truePt s j) :=
  gate_agree H.oneDec H.family H.onHeld (echoed_of_held H.inv) hxm hj (h.1.elim (·.2.2.1) (·.2.2.1)) h.2

theorem gate_one (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {pub : Pub P A} {j : ℕ}
    {sh : Share A} (hj : .joined s j sh ∈ x.mem) (h : c.gate Faults.none x s st 1 = some pub) :
    c.Prescribed Faults.none σ s st pub ∧ Agree c Faults.none s pub (c.myPt x s) (c.truePt s j) :=
  ⟨((gate_used H hxm h).1.resolve_right fun k => absurd k.1 (by decide)).2, used_agree H hxm hj (gate_used H hxm h)⟩

theorem mulOn_run (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A} {j : ℕ}
    {sh : Share A} (hj : .joined s j sh ∈ x.mem) (h : c.mulOn Faults.none x s st run = some pub) :
    RunMul c σ s st run pub ∧ Agree c Faults.none s pub (c.myPt x s) (c.truePt s j) := by
  obtain ⟨h1, h2⟩ := filter_some h
  have k := H.inv.facts x hxm _ (startedOn_mem h1)
  simp only [decide_eq_true_eq] at h2
  exact ⟨k.1.imp_left (And.imp_right fun p => ⟨p, h2.1⟩), used_agree H hxm hj k⟩

theorem RunMul.one {s : Sid P A} {st : Step} {pub : Pub P A} (h : RunMul c σ s st 1 pub) :
    c.PrescribedK Faults.none σ s st pub := (h.resolve_right fun k => absurd k.1 (by decide)).2

theorem RunMul.two {s : Sid P A} {st : Step} {pub : Pub P A} (h : RunMul c σ s st 2 pub) :
    c.PrescribedM Faults.none σ s st pub := (h.resolve_left fun k => absurd k.1 (by decide)).2

theorem runMul_unique (H : Premises c σ) {s : Sid P A} {st : Step} {run : ℕ} {pub pub' : Pub P A}
    (h : RunMul c σ s st run pub) (h' : RunMul c σ s st run pub') : pub = pub' := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact presc_unique H.good H.oneDec h.1 h'.one.1
  · exact prescM_unique H.good H.oneDec h h'.two

theorem opened_nil {s : Sid P A} {st : Step} {pub : Pub P A} (hpre : c.Prescribed Faults.none σ s st pub)
    {pt : ℕ → Header P A → Val → A} (h : c.stepVals Faults.none s pub st pt = []) :
    FactOk c σ x (.opened s st []) := by
  refine ⟨pub, hpre, ?_⟩
  have hl := stepVals_length c Faults.none s pub st pt (c.truePt s 0)
  rw [h, List.length_nil] at hl
  rw [List.length_eq_zero_iff.1 hl.symm, padded_nil]

theorem toAll_ok {s : Sid P A} {j : ℕ} {sh : Share A} (hj : .joined s j sh ∈ x.mem) {pay : ℕ → Pay P A}
    (hp : ∀ l, PayOk c σ s j l (pay l))
    (hpr : ∀ l st run pf, proves (pay l) = some (st, run, pf) → .proved s st run j pf ∈ x.mem) :
    ∀ z ∈ toAll s j pay, FactOk c σ x z := by
  intro z hz
  rcases mem_toAll hz with rfl | ⟨l, rfl⟩
  · exact fun _ _ => ⟨j, sh, hj, hp j, fun st run pf e => Or.inl (hpr j st run pf e)⟩
  · exact fun _ => ⟨j, sh, hj, hp l, hpr l⟩

theorem proved_not_toAll {s s' : Sid P A} {j j' run : ℕ} {pay : ℕ → Pay P A} {st : Step} {pf : Proof P A} :
    Fact.proved s' st run j' pf ∉ toAll s j pay := by
  intro h
  rcases mem_toAll h with e | ⟨l, e⟩ <;> cases e

theorem addsOk_all {s : Sid P A} {j : ℕ} {sh : Share A} (hj : .joined s j sh ∈ x.mem) {z : Fact P A}
    {pay : ℕ → Pay P A} (hz : FactOk c σ x z) (hn : ∀ s st run j pf, z ≠ .proved s st run j pf)
    (hp : ∀ l, PayOk c σ s j l (pay l)) (hpr : ∀ l, proves (pay l) = none) :
    AddsOk c σ pid x { facts := z :: toAll s j pay } := by
  refine addsOk_facts (List.forall_mem_cons.2 ⟨factOk_with hz,
    toAll_ok (List.mem_append_right _ hj) hp fun l st run pf e => by rw [hpr l] at e; cases e⟩) fun s st run j pf k => ?_
  rcases List.mem_cons.1 k with e | k
  · exact hn _ _ _ _ _ e.symm
  · exact proved_not_toAll k

theorem addsOk_one {z : Fact P A} (hz : FactOk c σ x z) (hn : ∀ s st run j pf, z ≠ .proved s st run j pf) :
    AddsOk c σ pid x { facts := [z] } :=
  addsOk_facts (List.forall_mem_singleton.2 (factOk_with hz))
    fun _ _ _ _ _ k => hn _ _ _ _ _ (List.mem_singleton.1 k).symm

theorem got_true (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {j h : ℕ} {sh : Share A}
    (hj : .joined s j sh ∈ x.mem) {pay : Pay P A} (hg : .got s h pay ∈ x.mem) (ho : openFrame pay = true)
    (hh : c.honest s h = true) : PayOk c σ s h j pay := by
  obtain ⟨j', sh', hj', k, -⟩ := H.inv.facts x (List.mem_of_getElem? hx) _ hg ho hh
  obtain ⟨-, rfl, -⟩ := H.oneProc pid pid x x hx hx s j' sh' j sh hj' hj (Or.inr rfl)
  exact k

theorem decodes_spec {s : Sid P A} {nm : Name} {js : List ℕ} {m : ℕ} (h : c.decodes Faults.none x s nm js m = true) :
    positionSet s.n js = true ∧ 2 * s.f + 1 ≤ js.length ∧ (∀ h ∈ js, ∃ xs, x.vecOf s h nm = some xs) ∧
      c.onDeg s.f m js (fun h => (x.vecOf s h nm).getD []) = true := by
  simp only [Ctx.decodes, Ctx.looseLengths, Ctx.quorum, flag_off, Bool.false_or, Bool.false_and, Bool.false_eq_true,
    if_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2.ge, fun a ha => Option.isSome_iff_exists.1 (h.1.2 a ha), h.2⟩

end Opening

end Gyre.Async
