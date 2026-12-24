import Gyre.Async.Proof.Model.DealingInv

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async

namespace Dealing

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem honest_stmt (h : Inv c σ) {s : Sid P A} {b j : ℕ} {st : Stmt P A}
    (hok : Ctx.stmtOk Faults.none (c.auth σ) s b j st = true) (hj : c.honest s j = true) :
    st.sid = s ∧ ∃ x ∈ σ.procs, s.party j = some x.party ∧ StmtInv x st := by
  unfold Ctx.stmtOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hsid, _⟩, _⟩, hauth⟩ := hok
  refine ⟨hsid, ?_⟩
  unfold Ctx.honest at hj
  cases hp : s.party j with
  | none => simp [hp] at hj
  | some p =>
    simp only [hp, Option.any_some, Bool.not_eq_true'] at hj hauth
    unfold Ctx.auth at hauth
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hauth
    rcases hauth with hc | ⟨y, hy, hyp, hyx⟩
    · rw [hc] at hj
      cases hj
    · obtain ⟨x, hx, hxp, hinv⟩ := h.sigs y hy st hyx
      exact ⟨x, hx, by rw [hxp, hyp], hinv⟩

theorem counts_spec {s : Sid P A} {i : ℕ} {sts : Stmts P A} {H : Header P A} (hm : s.t ≤ s.m)
    (hc : s.m ≤ Ctx.sayers s sts (·.goodOn i H) ∨ s.t ≤ Ctx.sayers s sts (·.doneOn i H)) :
    ∃ a : List ℕ, a.Nodup ∧ s.t ≤ a.length ∧ ∀ j ∈ a, j ∈ s.members ∧ ∃ z ∈ sts, z.1 = j ∧
      ∃ say, z.2.on i = some say ∧ say.hd = H ∧ (say.good = true ∨ say.done = true) := by
  rcases hc with hp | hp
  · refine ⟨_, members_nodup.filter _, hm.trans hp, fun j hj => ⟨(List.mem_filter.1 hj).1, ?_⟩⟩
    have h2 := (List.mem_filter.1 hj).2
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Stmt.goodOn, Option.any_eq_true] at h2
    obtain ⟨z, hz, e, say, h1, h2, h3⟩ := h2
    exact ⟨z, hz, e, say, h1, h2, Or.inl h3⟩
  · refine ⟨_, members_nodup.filter _, hp, fun j hj => ⟨(List.mem_filter.1 hj).1, ?_⟩⟩
    have h2 := (List.mem_filter.1 hj).2
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Stmt.doneOn, Option.any_eq_true] at h2
    obtain ⟨z, hz, e, say, h1, h2, h3⟩ := h2
    exact ⟨z, hz, e, say, h1, h2, Or.inr h3⟩

theorem countedAt_spec {s : Sid P A} {b i : ℕ} {sts : Stmts P A} {H : Header P A}
    (hc : Ctx.countedAt Faults.none s b sts i = some H) :
    H.b = b ∧ (s.m ≤ Ctx.sayers s sts (·.goodOn i H) ∨ s.t ≤ Ctx.sayers s sts (·.doneOn i H)) := by
  simpa [Faults.none] using List.find?_some hc

theorem counted_mem {F : Faults} {s : Sid P A} {b : ℕ} {sts : Stmts P A} {d : ℕ × Header P A}
    (hd : d ∈ Ctx.counted F s b sts) : d.1 ∈ s.members ∧ Ctx.countedAt F s b sts d.1 = some d.2 := by
  obtain ⟨i, hi, hm⟩ := List.mem_filterMap.1 hd
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hm
  exact ⟨hi, hz⟩

theorem signed_goods (h : Inv c σ) {s : Sid P A} {b i : ℕ} {sts : Stmts P A} {H : Header P A}
    (hd : (∀ z ∈ sts, Ctx.stmtOk Faults.none (c.auth σ) s b z.1 z.2 = true) ∧ s.t ≤ s.m) (hr : c.committeeOk s.committee = true) (hi : 1 ≤ i)
    (hc : Ctx.countedAt Faults.none s b sts i = some H) :
    ∃ js, memberSet s js = true ∧ s.f < js.length ∧ ∀ j ∈ js, ∃ x ∈ σ.procs, s.party j = some x.party ∧
      Fact.first s i H ∈ x.mem ∧ ∃ key item, Fact.good s i H key item ∈ x.mem := by
  obtain ⟨a, hnd, hat, ha⟩ := counts_spec hd.2 (countedAt_spec hc).2
  refine ⟨a.filter fun j => c.honest s j, memberSet_spec.2 ⟨hnd.filter _, fun j hj => (ha j (List.mem_filter.1 hj).1).1⟩,
    honest_of_quorum hr hnd (fun j hj => members_positions (ha j hj).1) hat, fun j hj => ?_⟩
  obtain ⟨hja, hjh⟩ := List.mem_filter.1 hj
  obtain ⟨-, z, hz, rfl, say, hon, rfl, hsay⟩ := ha j hja
  obtain ⟨hsid, x, hx, hxp, hinv⟩ := honest_stmt h (hd.1 z hz) hjh
  obtain ⟨h1, h2⟩ := hinv i say hi hon
  rw [hsid] at h1 h2
  exact ⟨x, hx, hxp, h1, h2 hsay⟩

theorem counted_goods (h : Inv c σ) {s : Sid P A} {b i : ℕ} {sts : Stmts P A} {H : Header P A}
    (hd : DealOk c σ s b sts) (hr : c.committeeOk s.committee = true) (hi : 1 ≤ i)
    (hc : Ctx.countedAt Faults.none s b sts i = some H) :
    ∃ js, memberSet s js = true ∧ s.f < js.length ∧ ∀ j ∈ js, ∃ x ∈ σ.procs, s.party j = some x.party ∧
      Fact.first s i H ∈ x.mem ∧ ∃ key item, Fact.good s i H key item ∈ x.mem :=
  signed_goods h hd.2 hr hi hc

theorem signed_dealt (h : Inv c σ) {s : Sid P A} {b i : ℕ} {sts : Stmts P A} {H : Header P A}
    (hd : (∀ z ∈ sts, Ctx.stmtOk Faults.none (c.auth σ) s b z.1 z.2 = true) ∧ s.t ≤ s.m)
    (hr : c.committeeOk s.committee = true) (hi : 1 ≤ i) (hc : Ctx.countedAt Faults.none s b sts i = some H)
    (hon : c.honest s i = true) : Dealt σ s i H := by
  obtain ⟨js, -, hlt, hjs⟩ := signed_goods h hd hr hi hc
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (by omega : 0 < js.length)
  obtain ⟨x, hx, -, h1, -⟩ := hjs j hj
  exact (h.facts x hx _ h1).2 hon

theorem counted_dealt (h : Inv c σ) {s : Sid P A} {b i : ℕ} {sts : Stmts P A} {H : Header P A}
    (hd : DealOk c σ s b sts) (hr : c.committeeOk s.committee = true) (hi : 1 ≤ i)
    (hc : Ctx.countedAt Faults.none s b sts i = some H) (hon : c.honest s i = true) : Dealt σ s i H :=
  signed_dealt h hd.2 hr hi hc hon

theorem countedHere_spec (h : Inv c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {b i : ℕ} {H : Header P A}
    (hz : Ctx.countedHere Faults.none x s b i = some H) :
    ∃ sts, DealOk c σ s b sts ∧ c.committeeOk s.committee = true ∧ Ctx.countedAt Faults.none s b sts i = some H := by
  obtain ⟨sts, hd, hc⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨h1, h2⟩ := h.facts x hxm _ (gateDeal_mem hd) s b sts rfl
  exact ⟨sts, h1, h2, hc⟩

theorem onHeld_of_heldPrev (hO : OneHeld c) (hσ : c.Reachable Faults.none σ) (hxm : x ∈ σ.procs) {s : Sid P A}
    {H : Header P A} {z : Proc P A} (hz : z ∈ σ.procs) (hP : HeldPrev c z s H)
    (hp : (c.prevFor Faults.none x s H.b).isSome = true) : c.onHeld Faults.none x s H = true := by
  obtain ⟨prev, hp⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨hlen, ds', h1', rfl⟩ := prevFor_spec hp
  obtain ⟨ds, h1, h2⟩ := hP
  have hl : ds'.length = ds.length := by
    rw [shapes_length] at hlen
    rw [hlen, Header.b, h2, shapes_length]
    omega
  have e : ds' = ds := List.ext_getElem hl fun k hk' hk => by
    have e := hO σ hσ _ _ ⟨x, hxm, h1' k _ (List.getElem?_eq_getElem hk')⟩ ⟨z, hz, h1 k _ (List.getElem?_eq_getElem hk)⟩ rfl
    exact (Entry.deal.inj e).2.2
  exact decide_eq_true (by rw [hp, e, h2])

theorem fail_corrupt (hσ : c.Reachable Faults.none σ) (h : Inv c σ) (hxm : x ∈ σ.procs) {s : Sid P A}
    {b i l : ℕ} {H : Header P A} {q : P} {lvs : List (Leaf P A)} (hz : Ctx.countedHere Faults.none x s b i = some H)
    (hq : s.party i = some q) (hp : (c.prevFor Faults.none x s b).isSome = true)
    (hok : c.stubsOk Faults.none s i H l lvs = true) (hfail : c.testHere Faults.none x s i H l lvs = false)
    (hO : OneHeld c) : c.cor q = true := by
  by_contra hc
  have hon : c.honest s i = true := by simpa [Ctx.honest, hq] using hc
  obtain ⟨sts, hd, hro, hcz⟩ := countedHere_spec h hxm hz
  obtain ⟨⟨keys, sh, hH⟩, z, hzm, hP⟩ := dealt_honest h (counted_dealt h hd hro (mem_positions.1 (party_position hq)).1 hcz hon)
  rw [← (countedAt_spec hcz).1] at hp
  rw [Ctx.testHere, onHeld_of_heldPrev hO hσ hxm hzm hP hp, honest_stubs_agree hH hok] at hfail
  cases hfail

theorem not_honest {s : Sid P A} {j : ℕ} {q : P} (hp : s.party j = some q) (hq : c.cor q = true) :
    c.honest s j = false := by
  simp [Ctx.honest, hp, hq]

theorem actOk_rebuild (hσ : c.Reachable Faults.none σ) (h : Inv c σ) (hx : σ.running pid = some x)
    {s : Sid P A} {b i : ℕ} {hs : List ℕ} (ha : c.actRebuild Faults.none x s b i hs = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actRebuild, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Faults.none, Bool.false_or,
    Bool.false_eq_true, if_false, List.append_nil, Bool.and_eq_true, Ctx.testHd] at ha
  obtain ⟨y, hy, H, hz, q, hq, ⟨⟨⟨-, hp⟩, hok⟩, -⟩, ha⟩ := ha
  split at ha
  · rename_i ht
    cases ha
    rw [Ctx.testHere, Bool.and_eq_true] at ht
    refine actOk_facts h hx fun w hw => ?_
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨⟨onHeld_spec ht.1, y.1, y.2, live_joined hy, _, hok, ht.2, rfl⟩, fun k => k⟩
    · rw [List.mem_singleton.1 hw]
      exact ⟨⟨onHeld_spec ht.1, y.1, y.2, live_joined hy, Or.inr (Or.inr (Or.inl ⟨_, hok, ht.2, rfl⟩))⟩, fun k => k⟩
  · rename_i ht
    cases ha
    have hcq := fail_corrupt hσ h (running_mem hx) hz hq hp (stubsOk_of_leavesOk hok) (Bool.eq_false_iff.2 ht)
    refine actOk_facts h hx fun w hw => ?_
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨⟨hcq, hq⟩, fun k => k⟩
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hw
      refine toPosition_ok ⟨fun hO => not_honest hq (hcq hO), fun lf hlf => ?_⟩
      obtain ⟨-, -, -, -, h1, -, h2, -⟩ := leafOk_spec ((leavesOk_spec hok).2.2 lf hlf)
      exact ⟨h1, h2⟩

theorem actOk_confirm (hσ : c.Reachable Faults.none σ) (h : Inv c σ) (hx : σ.running pid = some x)
    {s : Sid P A} {b i l : ℕ} (ha : c.actConfirm Faults.none x s b i l = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actConfirm, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, Faults.none, Bool.false_or, Bool.not_eq_true', Bool.false_eq_true, if_false] at ha
  obtain ⟨y, hy, H, hz, q, hq, lvs, -, ⟨⟨⟨hp, -⟩, hok⟩, hfail⟩, rfl⟩ := ha
  refine actOk_facts h hx fun w hw => ?_
  rw [List.mem_singleton.1 hw]
  exact ⟨⟨fail_corrupt hσ h (running_mem hx) hz hq hp hok hfail, hq⟩, fun k => k⟩

theorem failed_corrupt (h : Inv c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {b i : ℕ} {q : P}
    (hf : x.has (.failed s b i q) = true) (hO : OneHeld c) : c.honest s i = false :=
  have k := h.facts x hxm _ (of_decide_eq_true hf)
  not_honest k.2 (k.1 hO)

theorem actOk_help (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {b i : ℕ}
    (ha : c.actHelp Faults.none x s b i = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actHelp, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, Faults.none, Bool.false_or, Bool.false_eq_true, if_false, Ctx.helpWith, decide_eq_true_eq] at ha
  obtain ⟨y, hy, H, hz, q, hq, g, hg, ⟨⟨hf, hne⟩, -⟩, rfl⟩ := ha
  obtain ⟨sts, hd, hc⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨-, j, sh, hj, hor⟩ := h.facts x (running_mem hx) _ (goodOn_mem hg)
  obtain ⟨rfl, -⟩ := (h.once x (running_mem hx)).2 _ _ _ _ _ hj (live_joined hy)
  refine actOk_facts h hx fun w hw => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hw
  exact toPosition_ok ⟨failed_corrupt h (running_mem hx) hf, y.1, sh, sts, H, g.1, g.2, hj, gateDeal_mem hd, hc,
    hor.resolve_left fun k => hne k.1, rfl, rfl⟩

theorem helpFrom_spec {s : Sid P A} {b i j l : ℕ} {H : Header P A} {xs : List A}
    (h : c.helpFrom Faults.none x s b i H j l = some xs) : ∃ z : A × Leaf P A,
      (c.leafOk Faults.none s i H l j z.2 = true ∧ c.agree s i H l z.1 = true) ∧
      xs = List.zipWith (· + ·) z.2.frag (c.slice s H.prev (fun v => c.stream s H.b i l [z.1] (.point v)) j) := by
  obtain ⟨pay, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases pay with
  | help i' b' k lf =>
    simp only [Faults.none, Bool.false_or, Option.ite_none_right_eq_some, Option.some.injEq, Ctx.testHd,
      Bool.false_eq_true, if_false, Bool.and_eq_true] at h
    exact ⟨(k, lf), h.1, h.2.symm⟩
  | _ => simp at h

theorem atPosition_congr {f m j : ℕ} {js : List ℕ} {vec vec' : ℕ → List A} (h : ∀ l ∈ js, vec l = vec' l) :
    c.atPosition f m js vec j = c.atPosition f m js vec' j :=
  List.map_congr_left fun k _ => congrFun (interp_congr c.I fun l hl => by rw [h l (List.mem_of_mem_take hl)]) j

theorem relayOf_helps {s : Sid P A} {b i j l : ℕ} {H : Header P A} {hs : List ℕ} (hset : memberSet s hs = true)
    (hlen : hs.length = s.f + 1) (hall : ∀ h ∈ hs, (c.helpFrom Faults.none x s b i H j h).isSome = true) :
    RelayOf c s i H j l (c.atPosition s.f (c.cols s H.prev).length hs
      (fun h => (c.helpFrom Faults.none x s b i H j h).getD []) l) := by
  have key : ∀ h, ∃ z : A × Leaf P A, h ∈ hs →
      (c.leafOk Faults.none s i H h j z.2 = true ∧ c.agree s i H h z.1 = true) ∧
      (c.helpFrom Faults.none x s b i H j h).getD [] =
        List.zipWith (· + ·) z.2.frag (c.slice s H.prev (fun v => c.stream s H.b i h [z.1] (.point v)) j) := fun h => by
    by_cases hh : h ∈ hs
    · obtain ⟨xs, e⟩ := Option.isSome_iff_exists.1 (hall h hh)
      obtain ⟨z, h1, h2⟩ := helpFrom_spec e
      exact ⟨z, fun _ => ⟨h1, by rw [e, Option.getD_some, h2]⟩⟩
    · exact ⟨(0, Ctx.keyLeaf s 0 0 0 0), fun k => absurd k hh⟩
  choose z hz using key
  exact ⟨hs, fun h => (z h).1, fun h => (z h).2, hset, hlen, fun h hh => (hz h hh).1,
    atPosition_congr fun h hh => (hz h hh).2⟩

theorem actOk_relay (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {b i l : ℕ} {hs : List ℕ}
    (ha : c.actRelay Faults.none x s b i l hs = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actRelay, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
  obtain ⟨y, hy, H, hz, q, hq, ⟨⟨⟨⟨⟨⟨hf, -⟩, -⟩, hset⟩, hlen⟩, hall⟩, -⟩, rfl⟩ := ha
  obtain ⟨sts, hd, hc⟩ := Option.bind_eq_some_iff.1 hz
  have hR := relayOf_helps (l := l) hset hlen hall
  refine actOk_facts h hx fun w hw => ?_
  rw [List.mem_singleton.1 hw]
  unfold toPosition
  split
  · rename_i e
    subst e
    exact ⟨⟨_, y.2, live_joined hy, fun _ => ⟨failed_corrupt h (running_mem hx) hf, x, running_mem hx, sts, H,
      gateDeal_mem hd, hc, hR⟩⟩, fun k => k⟩
  · exact ⟨⟨failed_corrupt h (running_mem hx) hf, y.1, y.2, sts, H, live_joined hy, gateDeal_mem hd, hc, hR⟩,
      fun k => k⟩

theorem relayFrom_mem {s : Sid P A} {b i l : ℕ} {xs : List A} (h : Ctx.relayFrom x s b i l = some xs) :
    Fact.got s l (.relay i b xs) ∈ x.mem := by
  obtain ⟨pay, hp, h⟩ := Option.bind_eq_some_iff.1 h
  cases pay with
  | relay i' b' xs' =>
    cases h
    obtain ⟨hm, hn⟩ := frame_mem hp
    simp only [Pay.name, Prod.mk.injEq, true_and] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact hm
  | _ => simp at h

theorem actOk_helped (hσ : c.Reachable Faults.none σ) (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A}
    {b i : ℕ} {hs : List ℕ} (ha : c.actHelped Faults.none x s b i hs = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actHelped, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
  obtain ⟨y, hy, H, hz, ⟨⟨⟨⟨⟨-, hP⟩, hset⟩, hlen⟩, hall⟩, hdeg⟩, rfl⟩ := ha
  obtain ⟨sts, hd, hc⟩ := Option.bind_eq_some_iff.1 hz
  refine actOk_facts h hx fun w hw => ?_
  rw [List.mem_singleton.1 hw]
  refine ⟨⟨onHeld_spec hP, y.1, y.2, live_joined hy, Or.inr (Or.inr (Or.inr ⟨hs, _, hset, hlen, hdeg,
    fun hO l hl hon => ?_, rfl⟩))⟩, fun k => k⟩
  obtain ⟨xs, e⟩ := Option.isSome_iff_exists.1 (hall l hl)
  obtain ⟨j, sh, hj, hk⟩ := h.facts x (running_mem hx) _ (relayFrom_mem e)
  obtain ⟨rfl, -⟩ := (h.once x (running_mem hx)).2 _ _ _ _ _ hj (live_joined hy)
  obtain ⟨-, z, hzm, sts', H', h1, h2, h3⟩ := hk hon
  obtain rfl : sts' = sts :=
    (Entry.deal.inj (hO σ hσ _ _ ⟨z, hzm, h1⟩ ⟨x, running_mem hx, gateDeal_mem hd⟩ rfl)).2.2
  obtain rfl : H' = H := Option.some.inj (h2.symm.trans hc)
  rw [e]
  exact h3

end Dealing

end Gyre.Async
