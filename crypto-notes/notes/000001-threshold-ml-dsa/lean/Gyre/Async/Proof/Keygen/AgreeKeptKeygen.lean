import Gyre.Async.Proof.Fallback.AgreeKeygen
import Gyre.Async.Proof.Keygen.Twin
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
open Gyre.Async.Basic Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {x x' : Proc P A} {r : Res P A} {σ : State P A}

theorem Same₃.elim (h : Same₃ c c') : ∃ a b d e f g i j k l n o p q, c' =
    { c with strm := a, pad := b, masked := d, forms := e, chkMasked := f, chkForms := g, mulMasked := i, mulForms := j
             circ := { c.circ with forms := k, prods := l, result := n, bits := o, omega := p, tee := q } } :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
theorem find_move₃ {β : Type} (μ : Move₃ K A P) (x : Proc P A) (f : Fact P A → Option β)
    (hf : ∀ y, f (μ.fact x y) = f y) : (μ.proc x).mem.findSome? f = x.mem.findSome? f := by
  simp only [Move₃.proc, List.findSome?_map]
  exact congrArg (List.findSome? · x.mem) (funext hf)
theorem alike_proc₃ (μ : Move₃ K A P) (x : Proc P A) : Alike x (μ.proc x) :=
  ⟨funext fun _ => funext fun _ => find_move₃ μ x _ fun y => by cases y <;> rfl,
    funext fun _ => funext fun _ => find_move₃ μ x _ fun y => by cases y <;> rfl,
    funext fun _ => funext fun _ => funext fun _ => find_move₃ μ x _ fun y => by cases y <;> rfl⟩
theorem outcome_kept₃ (hS : Same₃ c c') (R : Rows₂ c σ) (hK : Kept c c' σ) (hx : x ∈ σ.procs) (hx' : Alike x x')
    (s : Sid P A) (r : ℕ) : c'.outcome .none x' s r = c.outcome .none x s r := by
  have e1 : x'.startedOn s (.lam r) 1 = x.startedOn s (.lam r) 1 := by rw [hx'.started]
  have e2 : c'.shapeOn = c.shapeOn := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hS.elim; rfl
  simp only [Ctx.outcome, e1, hx'.opened, e2]
  refine Option.bind_congr fun pub hp => Option.bind_congr fun xs ho => Option.map_congr fun mm hm => ?_
  have hu := startedOn_mem hp
  have p := R.presc ⟨x, hx, hu⟩
  obtain ⟨pw, hw⟩ := R.six hx hu
  have q := R.presc ⟨x, hx, hw⟩
  rw [shapeOn_eq (presc_ne p), deal_eq R.one p q, hK s r pw mm _ ⟨x, hx, hw⟩ ?_ fun u k => ⟨x, hx, ?_⟩]
  · rw [Pub.msg, ← msgs_eq R.good R.one p q (r := r) rfl rfl]; exact hm
  · rcases List.mem_cons.1 k with rfl | k
    · rw [valsAt_cons_self]; exact openedAt_mem ho
    · rw [← deal_eq R.one p q] at k
      have hne : u ≠ .lam r := fun e => lt_irrefl _ (e ▸ (R.good.reads_lower s _ _ u k).2.1)
      rw [valsAt_cons_ne hne]
      exact (R.began hx hu).2 _ (valsAt_mem ((presc_needs p).1 ▸ reads_needs k))

theorem needs_kept₃ (hS : Same₃ c c') (R : Rows₂ c σ) (hK : Kept c c' σ) (hx : x ∈ σ.procs) {s D}
    (hD : Ctx.gateDeal .none x s 1 = some D) (st : Step) :
    c'.needs .none s (c.shape .none s 1 D) (Ctx.gateMsg .none x s) (x.openedAt s) st =
      c.needs .none s (c.shape .none s 1 D) (Ctx.gateMsg .none x s) (x.openedAt s) st := by
  have e : c'.needList = c.needList ∧ c'.liveAttempts = c.liveAttempts ∧ c'.attemptSetOf = c.attemptSetOf ∧ c'.runsAttempt = c.runsAttempt ∧
      c'.attemptSetAttempts = c.attemptSetAttempts ∧ c'.picked = c.picked := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hS.elim; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  simp only [Ctx.needs, e1]
  refine if_ctx_congr Iff.rfl (fun hall => congrArg _ ?_) fun _ => rfl
  cases hr : st.attemptNo with
  | none => rw [servedBy_other hr, servedBy_other hr]
  | some r =>
    simp only [Ctx.servedBy, hr, e2, e3, e4, flag_off, Bool.false_eq_true, if_false]
    refine if_ctx_congr Iff.rfl (fun _ => serves_same _ fun a ha j mm hj hm => ?_) fun _ => rfl
    simp only [Ctx.attemptSetSigns, e5, e6]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun r' => and_congr_right fun hr' => ?_
    simp only [Bool.and_eq_true]
    refine and_congr_right fun hp => ?_
    obtain ⟨hL, hwv⟩ := List.mem_filter.1 hr'
    obtain rfl : c.attemptSetOf _ r' = a := of_decide_eq_true hwv
    have hv : c.voided s (c.shape .none s 1 D) (Ctx.valuation (x.openedAt s)) r' = false := by
      simp only [Ctx.picked, Ctx.accepted, Bool.and_eq_true, Bool.not_eq_true'] at hp
      exact hp.1.1
    have took : ∀ u ∈ Step.lam r' :: c.circ.reads s (c.shape .none s 1 D) (.lam r'),
        .opened s u (Ctx.valuation (x.openedAt s) u) ∈ x.mem := fun u hu => by
      have hm : u ∈ c.needList .none s (c.shape .none s 1 D) (Ctx.valuation (x.openedAt s)) st := by
        refine earlier_needs hr (List.mem_flatMap.2 ⟨r', List.mem_filter.2 ⟨hL, decide_eq_true ha⟩, ?_⟩)
        simp only [Ctx.settleReads, Ctx.testReads, hp, hv, if_true, Bool.false_eq_true, if_false, List.mem_append,
          List.mem_singleton]
        exact (List.mem_cons.1 hu).elim Or.inr fun k => Or.inl (Or.inr k)
      obtain ⟨xs, e⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hall u hm)
      simpa [Ctx.valuation, e] using openedAt_mem e
    obtain ⟨pl, hl⟩ := R.started hx (took _ (List.mem_cons_self ..))
    obtain ⟨pw, hw⟩ := R.six hx hl
    have q := R.presc ⟨x, hx, hw⟩
    obtain rfl : D = pw.deal := (Entry.deal.inj (R.one _ _ ⟨x, hx, Opening.gateDeal_held hD⟩
      (q.2.1.1 0 _ (deal_get (presc_ne q))) rfl)).2.2
    rw [hK s r' pw mm _ ⟨x, hx, hw⟩ (R.served hx hw hL hj hm) fun u hu => ⟨x, hx, took u hu⟩]

theorem pub_kept₃ (hS : Same₃ c c') (R : Rows₂ c σ) (hK : Kept c c' σ) (hx : x ∈ σ.procs) (hx' : Alike x x')
    (s : Sid P A) (st : Step) (run : ℕ) : c'.pubFor .none x' s st run = c.pubFor .none x s st run := by
  have e1 : Ctx.gateDeal .none x' = Ctx.gateDeal .none x := by
    funext s b; simp [Ctx.gateDeal, Ctx.gateDec, Faults.none, hx'.held]
  have e2 : Ctx.gateMsg .none x' = Ctx.gateMsg .none x := by
    funext s b; simp [Ctx.gateMsg, Ctx.gateDec, Faults.none, hx'.held]
  have e3 : ∀ g, Ctx.gateFix .none x' g = Ctx.gateFix .none x g := fun g => by
    funext s; simp [Ctx.gateFix, Ctx.gateDec, Faults.none, hx'.held]
  have e4 : c'.shapes = c.shapes := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hS.elim; rfl
  have e5 : c'.circ.rows = c.circ.rows := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hS.elim; rfl
  have e6 : c'.dealsFor .none x' s run = c.dealsFor .none x s run := by simp only [Ctx.dealsFor, Ctx.heldDeals, e1, e4, e5]
  simp only [Ctx.pubFor, e6, Proc.openedAll, e2, e3, e4, hx'.opened, flag_off, Bool.false_eq_true, if_false]
  refine Option.bind_congr fun ds hds => ?_
  obtain ⟨D, r, hD, rfl⟩ := dealsFor_head hds
  exact congrArg (Option.bind · _) (needs_kept₃ hS R hK hx hD st)
theorem len_same₃ (hS : Same₃ c c')
    (hf : ∀ s η m vals st, (c'.circ.forms s η m vals st).length = (c.circ.forms s η m vals st).length)
    (hp : ∀ s η vals k, (c'.circ.prods s η vals k).length = (c.circ.prods s η vals k).length)
    (ho : c'.circ.omega.length = c.circ.omega.length) (ht : ∀ xs, (c'.circ.tee xs).length = (c.circ.tee xs).length)
    (s : Sid P A) (pub st pt pt') : (c'.stepVals .none s pub st pt').length = (c.stepVals .none s pub st pt).length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hS.elim
  cases st
  case pre k =>
    simp only [Ctx.stepVals, Ctx.preVals]
    refine (apply_ite List.length ..).trans (.trans (if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => ?_) (apply_ite List.length ..).symm)
    · simp only [List.length_map]; exact hp ..
    · simp only [List.length_map]; exact hf ..
  case give => rfl
  case coms =>
    simp only [Ctx.stepVals, Ctx.reshareVals, Ctx.comsVals, Ctx.newShare, List.length_append, List.length_flatMap,
      Output.flat_length, List.length_map, flag_off, Bool.false_and, Bool.false_eq_true, if_false]
  case rho => simpa only [Ctx.stepVals, Ctx.reshareVals, Ctx.omegaOn, List.length_map] using ho
  case pub => simpa only [Ctx.stepVals, Ctx.reshareVals, Ctx.teeOn, List.length_map] using ht _
  all_goals
    simp only [Ctx.stepVals, List.length_map]
    exact hf ..
end Gyre.Async.Both
