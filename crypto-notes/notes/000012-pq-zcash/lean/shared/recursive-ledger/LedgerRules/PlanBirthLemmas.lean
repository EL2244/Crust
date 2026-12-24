import LedgerRules.PlanTermShapes
/-! The birth of each plan of a plain run. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.Own
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits List
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p : KP P Hs accts roles}
variable {k : Nat} {u v : KW p} {m e}
variable (p) in
structure Bn (r : Nat) (x : PlanRec (KCo p)) (k : Nat) (iq : IReq Term) (ck gr : Term) (hks : List Term) : Prop where
  ev : ∃ tip, p.x[k]? = some (.plan r x.p tip iq.ins ((x.req.outs.zip iq.outs).map fun y => (acct p y.1.1, y.2.2)) x.req.pub x.req.cap
    (acct p x.req.chg) r iq.len x.req.ext ((x.req.outs.map Prod.fst ++ [x.req.chg]).map fun w => if (acct p w).isSome then 0 else hks.idxOf w + 1) 0 true)
  memo : x.req.memo = (range iq.len).map ((env p).memo (2 * r))
  ins : x.req.ins.length = iq.ins.length ∧ ∀ (i : Nat) y, x.req.ins[i]? = some y → ∃ m, iq.ins[i]? = some (y.1, m) ∧ y.1.1 = x.p ∧
    noteAt p.w m = some y.2 ∧ ∃ j, (y.1, y.2, j) ∈ p.w.credits
  outs : x.req.outs.length = iq.outs.length ∧ ∀ (i : Nat) y, x.req.outs[i]? = some y → ∃ z, iq.outs[i]? = some z ∧ y.2.1 = z.2.1 ∧
    y.2.2 = .coin (3 * (k + 1)) (2 * i + 1)
  hk : hks <+: p.w.hkeys ∧ ∀ u, ∀ j > k, Upto p j u → ∀ w ∈ x.req.outs.map Prod.fst ++ [x.req.chg], acct p w = none →
    w ∈ hks ∧ w ∈ u.hkeys ∧ w ∈ (inp p k).words
  key : ∃ vw, ck = hT DomainTagNumber.ck [hT DomainTagNumber.key [hT DomainTagNumber.key [.seed x.p, .num 4, .num 0], .num 3, .num 0], .coin (3 * (k + 1)) 0, vw]
  oe : ((x.req.outs.zip iq.outs).map fun y => (acct p y.1.1, y.2.2)) = x.req.outs.map fun y => (acct p y.1, y.2.1, 0)
  bal : bTot (W := Term) x.req = (x.req.cap + (x.req.outs.map (·.2.1)).sum : Nat)
  al : x.outs = x.req.outs.zipIdx.map fun y => if bFold P x.req y.1 then none else some (bOu (symOps p.lt) P (coin (symOps p.lt) ck) gr y).1.nt
  cf : x.closed = true → ∃ ord dg, (∃ od, .join r [] 0 od true ∈ p.x ∧ ord = od.filterMap (slot x.req.ins.length (kpOf P x.req))) ∧
    Cf (symOps p.lt) P (env p) x.p x.req ck gr ord x.plan dg
  coin : x.req.ext.coin % 2 = 0 ∨ coinOwner x.req.ext.coin = x.p
  new : ∀ j u, Upto p j u → r < u.plans.length → k < j
theorem birth (hP : P.Ok) (g : Pl p) (nt : taped p.w = false) {r x} (h : p.w.plan? r = some x) :
    ∃ k iq ck gr hks, Bn p r x k iq ck gr hks := by
  obtain ⟨k, -, u, m, v, e, a, n1, n2⟩ := first (fun w => r < w.plans.length) (Nat.not_lt_zero _) pre_all
    (List.getElem?_eq_some_iff.1 (plan?_iff.1 h)).1
  have d := a.did g; have pe := a.pe g
  have sp : v.plans = (sk v).plans := rfl
  have sh : v.hkeys = (sk v).hkeys := rfl
  generalize ent p k = dd, sk v = s at d sp sh
  cases d with
  | join | press => rw [sp, length_set] at n2; exact absurd n2 n1
  | @plan q d tip tape n os cw is pl pt dk dk' hks rq iq hn hq ho hc hi er hp eh =>
    have rl : r = u.plans.length := by rw [sp, length_append, length_singleton] at n2; omega
    have t0 : tape = 0 := by simpa using any_eq_false.1 nt _ (mem_reverse.1 (mem_of_getElem? a.ev.1))
    subst t0 rl
    simp only [Criterion.pe, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, all_eq_true, true_and] at pe
    obtain ⟨⟨pc, pm⟩, ps⟩ := pe
    have co : coOf (env p) u 0 = fun i => .coin (3 * (k + 1)) i := by rw [coOf, if_pos rfl, a.t]; rfl
    rw [co] at ho hp
    obtain ⟨G, i⟩ := Upto.inv a.pre
    obtain ⟨l1, i1⟩ := mapM_idx hi; obtain ⟨l2, i2⟩ := mapM_idx ho
    have j1 : ∀ (i : Nat) y, is[i]? = some y → ∃ m, iq.ins[i]? = some (y.1, m) ∧ y.1.1 = q ∧ noteAt u m = some y.2 ∧ ∃ j ∈ n.path, (y.1, y.2, j) ∈ u.credits := fun i y e => by
      obtain ⟨z, b, c⟩ := i1 i y e
      obtain ⟨m, c', rfl⟩ := Option.map_eq_some_iff.1 c
      have c := Option.filter_eq_some_iff.1 c'
      exact ⟨z.2, b, hq z (mem_of_getElem? b), c.1, credited_iff.1 c.2⟩
    have j2 : ∀ (i : Nat) y, os[i]? = some y → ∃ z, iq.outs[i]? = some z ∧ (payee (env p) u z.1 = some y.1 ∧ z.2.2 = 0) ∧ y.2.1 = z.2.1 ∧
        y.2.2 = .coin (3 * (k + 1)) (2 * i + 1) := fun i y e => by
      obtain ⟨⟨z, j⟩, b, c⟩ := i2 i y e
      obtain ⟨w, c', rfl⟩ := Option.map_eq_some_iff.1 c
      rw [getElem?_zipIdx] at b
      obtain ⟨_, b', f⟩ := Option.map_eq_some_iff.1 b
      cases f
      have := ps _ (mem_map_of_mem (mem_of_getElem? (i := i) ((getElem?_zip_eq_some (z := (_, _))).2 ⟨e, b'⟩)))
      exact ⟨z, b', ⟨c', this⟩, rfl, by simp only [show z.2.2 = 0 from this, Nat.zero_add, if_true]⟩
    obtain ⟨ck, gr, kk, al, cf⟩ := part_cf (E := env p) (low := fun _ => 0) hP hp fun y my => by
      refine (funded_pk (n := n) hP i (fun y my => ?_) y my).2.2
      obtain ⟨j, e⟩ := getElem?_of_mem (show y ∈ is by subst er; exact my)
      exact let ⟨_, _, b, _, c⟩ := j1 j y e; ⟨b, c⟩
    obtain ⟨y, b, gw⟩ := grew_run a.rest g (plan?_iff.2 (by rw [sp]; exact getElem?_concat_length)) rfl
    cases h.symm.trans b
    obtain ⟨e1, e2, e3, e4⟩ : x.p = q ∧ x.req = rq ∧ x.outs = align (c := KCo p) (Plan.outs pl) os ∧
        (x.closed = true → ∃ od, .join u.plans.length [] 0 od true ∈ p.w.ev ∧ (KCo p).join pl [] od = some x.plan) := by
      rcases gw with rfl | ⟨_, b, c, d, e⟩
      · exact ⟨rfl, rfl, rfl, nofun⟩
      · exact ⟨b, c, d.trans (map_id'' (fun z => by cases z <;> rfl) _), fun _ => e⟩
    subst er
    have hv := Upto.hk g a.post
    replace sh : v.hkeys = hks := sh
    refine ⟨k, iq, ck, gr, hks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j w b l => ?_⟩ <;> (try rw [e1]) <;> (try rw [e2])
    · exact ⟨tip, pm ▸ a.ev.1⟩
    · rw [pm]
    · exact ⟨l1, fun i y e => let ⟨m, b, c, d, j, _, f⟩ := j1 i y e; ⟨m, b, c, Upto.note g a.pre d, j, (Upto.fin a.pre).credits.subset f⟩⟩
    · exact ⟨by simpa using l2, fun i y e => let ⟨z, b, _, c⟩ := j2 i y e; ⟨z, b, c⟩⟩
    · refine ⟨sh ▸ hv.2, fun w j l b y my n => ?_⟩
      have : y ∈ hks := eh ▸ mem_eraseDups.2 (mem_append_right _ (mem_filter.2 ⟨my, by simp [show acctOf _ _ y = none from n]⟩))
      obtain ⟨_, rn⟩ := a.post.run b l
      refine ⟨this, (hk_run rn (b.pl g) hv.1).2.subset (sh ▸ this), ?_⟩
      rw [inp, getD_eq_getElem?_getD, getElem?_map, a.mv]
      refine mem_list.2 ⟨.w y, mem_filterMap.2 ⟨.word y, ?_, rfl⟩, .head _⟩
      rcases mem_append.1 my with my | my
      · obtain ⟨z, mz, rfl⟩ := mem_map.1 my
        obtain ⟨i, e⟩ := getElem?_of_mem mz
        obtain ⟨t, b, c, _⟩ := j2 i z e
        exact mem_append_left _ (payee_word c.1 n ▸ mem_map_of_mem (mem_of_getElem? b))
      · cases mem_singleton.1 my; exact mem_append_right _ (payee_word hc n ▸ .head _)
    · exact kk
    · refine ext_getElem? fun i => ?_
      rw [getElem?_map, getElem?_map]
      cases e : os[i]? with
      | none => rw [getElem?_eq_none (by have := List.getElem?_eq_none_iff.1 e; simp; omega)]; rfl
      | some y =>
        obtain ⟨⟨_, _, _⟩, b, ⟨_, rfl⟩, rfl, _⟩ := j2 i y e
        rw [(getElem?_zip_eq_some (z := (_, _))).2 ⟨e, b⟩]; rfl
    · exact al.1
    · exact e3.trans al.2
    · exact fun c => let ⟨od, j, l⟩ := e4 c; let ⟨dg, f⟩ := cf od _ l; ⟨_, dg, ⟨od, mem_reverse.2 j, rfl⟩, f⟩
    · exact pc
    · exact Nat.lt_of_not_le fun t => absurd l (Nat.not_lt.2 (b.le a.pre t).plen)
  | _ => rw [sp] at n2; exact absurd n2 n1
end LedgerRules.Criterion.PlanWorlds.ReadBack
