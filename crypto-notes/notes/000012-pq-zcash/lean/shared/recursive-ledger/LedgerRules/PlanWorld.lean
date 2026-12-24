import LedgerRules.UnfoldedDraft
/-! The world of a family of machine plans, with coins, grounds and sums in the open. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {lt : Term → Term → Bool} {Hs : Hist} {low : Term → U}
theorem from_acts (hP : P.Ok) {x : PlanRec (cK lt P Hs low)} {t d ord} (f : From x t d ord) :
    x.plan.q.cells.flatMap (·.acts) = (wire d ord).map (·.1) ∧ x.plan.q.fee = some (d.chg, coC d.ck (ordT d ord) 0, d.w, d.cap) ∧
    x.plan.q.chg (symOps lt) P = some ⟨d.chg, x.plan.prev.cell (val (symOps lt)) P, coC d.ck (ordT d ord) 0, d.w⟩ := by
  have wl := wire_len hP f.run.D f.run.pm; have c0 := hP.C.1
  have nn : d.hd.n.toNat = (wire d ord).length := by rw [wl.1]; simp only [uu, UInt64.toNat_ofNat']; omega
  have ge : (wire d ord).length ≤ P.cells (wire d ord).length * P.C := by
    have := Nat.div_add_mod ((wire d ord).length + P.C - 1) P.C; have := Nat.mod_lt ((wire d ord).length + P.C - 1) c0
    unfold Par.cells; rw [Nat.mul_comm]; omega
  have fe : x.plan.q.fee = some (d.chg, coC d.ck (ordT d ord) 0, d.w, d.cap) := by
    rw [SReq.fee, f.run.lay.cells, cells_fee _ _ _ _ _ _ _ _ (fun q => by
      have := congrArg (·.flatten.length) q; simp only [flat_chunks, nn, List.length_take, List.flatten_nil, List.length_nil] at this; omega)]; rfl
  refine ⟨by rw [f.run.lay.cells, cells_acts, flat_chunks, nn, List.take_of_length_le ge], fe, ?_⟩
  obtain ⟨a, b⟩ := f.run.own
  have l : (lks P lt x.plan).length = x.plan.q.hi := by simp [lks, SReq.hi, f.hd.1]
  rw [List.getLast?_eq_getElem?, l] at b
  simp only [SReq.chg, fe, a, List.getD_eq_getElem?_getD, List.getElem?_map, b, u, hP.on, Option.map_some, Option.getD_some]; rfl
theorem from_tick {x : PlanRec (cK lt P Hs low)} {t d ord t' d' ord'} (f : From x t d ord) (k : From x t' d' ord') : t = t' := by
  have e := f.run.D.au.2.1.symm.trans (f.run.dr.2.1.symm.trans (k.run.dr.2.1.trans k.run.D.au.2.1))
  obtain ⟨_, a⟩ := f.run.D.ck; obtain ⟨_, b⟩ := k.run.D.ck
  simp [coD, a, b] at e; omega
variable (F : Nat → Option (Dt lt P Hs low))
def preF (r : Nat) : List Term := ((F r).map fun z => argsOf z.d.ck).getD [.num r, .coin 0 0]
def Base.fill (B : Base) (inj : ∀ r s, preF F r = preF F s → r = s) : Base :=
  { B with pre := preF F, inj, od := fun r => ((F r).map fun z => ordT z.d z.ord).getD .nil
           tf := fun r => ((F r).map fun z => (wire z.d z.ord).all fun y => y.1.vr.isNone && !y.1.sp).getD false
           ix := fun r t => ((F r).map fun z => let i := (widx z.d z.ord).getD t 0; if i < z.x.req.ins.length then i else i - z.x.req.ins.length).getD 0
           gnd := fun r => (F r).bind fun z => (wire z.d z.ord).findIdx? (·.2.2.2.2)
           st := fun r => ((F r).map fun z => (low (coC z.d.ck (ordT z.d z.ord) 1) - z.d.hd.vbal, z.d.hd.coin == 0, z.d.x1)).getD default }
variable {F}
theorem from_ck {z : Dt lt P Hs low} (f : From z.x z.t z.d z.ord) :
    ∃ l, argsOf z.d.ck = keyT z.x.p 3 0 :: .coin (3 * z.t) 0 :: l ∧ z.d.ck = H DomainTagNumber.ck (argsOf z.d.ck) := by
  obtain ⟨l, k⟩ := f.run.D.ck; rw [k]; exact ⟨l, args_ofList _, congrArg (H _) (args_ofList _).symm⟩
theorem pre_inj (h : ∀ r z, F r = some z → From z.x z.t z.d z.ord) (ti : ∀ r s z y, F r = some z → F s = some y → z.t = y.t → r = s) (r s)
    (e : preF F r = preF F s) : r = s := by
  cases a : F r <;> cases b : F s <;> simp only [preF, a, b, Option.map, Option.getD] at e
  · simpa [Int.natCast_inj] using e
  · obtain ⟨_, k, _⟩ := from_ck (h _ _ b); rw [k] at e; cases e
  · obtain ⟨_, k, _⟩ := from_ck (h _ _ a); rw [k] at e; cases e
  · obtain ⟨_, k, _⟩ := from_ck (h _ _ a); obtain ⟨_, k', _⟩ := from_ck (h _ _ b); rw [k, k'] at e
    simp only [List.cons.injEq, Term.coin.injEq] at e; exact ti _ _ _ _ a b (by omega)
theorem world_fill (hP : P.Ok) (B : Base) {inj} (C : B.C = P.C) (so : ∀ r, B.hf r = true ∧ B.rs r = some r ∧ B.lo r = 0) (N : B.Names)
    (no : ∀ r, ¬B.run r → F r = none ∧ (B.pl r).acts = []) (yes : ∀ r, B.run r → ∃ z, F r = some z)
    (h : ∀ r z, F r = some z → Named B r z.x ∧ From z.x z.t z.d z.ord) : (B.fill F inj).tw.WF ∧ (∀ r, ∃ t, .coin (3 * t) 0 ∈ preF F r) ∧
    ∀ r z, F r = some z → Real P lt (B.fill F inj) r z.x.req (.coin (3 * z.t) 0) none z.d z.ord z.x.plan := by
  have re : ∀ r z, F r = some z → Real P lt (B.fill F inj) r z.x.req (.coin (3 * z.t) 0) none z.d z.ord z.x.plan := fun r z e => by
    obtain ⟨n, f⟩ := h r z e; obtain ⟨a1, a2, _⟩ := from_acts hP f
    have u : B.run r := Classical.byContradiction fun u => by simp [(no r u).1] at e
    have fe := a2.symm.trans n.fee.1; simp only [Option.some.injEq, Prod.mk.injEq] at fe
    refine ⟨?_, fun y m => n.own.1 ▸ (f.ins y m).2, fun y m => let ⟨a, b, k, _⟩ := f.seeds y m; ⟨a, b, k⟩, C, ?_, (so r).2.1, fun t i k => ?_, ?_, ?_,
      fun t s => (N.scA r t u s.1).2 s.2, ⟨n.fee.2, ?_, fe.1.symm, fe.2.2.1.symm, fe.2.2.2.symm⟩, n.own.2, n.w⟩
    · simp only [Base.fill, e, Option.map, Option.getD, n.own.1, (so r).1]; exact f.run
    · simp only [Base.fill, preF, e, Option.map, Option.getD, (so r).2.2, f.hd.1]; exact ⟨(from_ck f).choose_spec.2, trivial, trivial⟩
    · simp only [Base.fill, e, Option.map, Option.getD_some, List.getD_eq_getElem?_getD, k]; rfl
    · simp only [Base.fill, e, Option.bind]
    · have := n.acts; rw [a1, List.map_map] at this; exact this
    · simp only [Base.fill, e, Option.map, Option.getD]; exact fe.2.1.symm
  refine ⟨wf_of_runs (lt := lt) hP C ⟨N.desc, N.rs, N.out, N.chg, N.cf, N.ontoO, N.ontoF, N.srcO, N.srcF, N.cls, N.scA, N.scF, N.bnd⟩
    (fun r u => ⟨(no r u).2, by simp only [Base.fill, (no r u).1, Option.bind]⟩) fun r u => ?_, fun r => ?_, re⟩
  · obtain ⟨z, e⟩ := yes r u; exact ⟨_, _, _, _, _, _, re r z e⟩
  · cases a : F r with
    | none => exact ⟨0, by simp [preF, a]⟩
    | some z => obtain ⟨_, k, _⟩ := from_ck (h _ _ a).2; exact ⟨z.t, by simp [preF, a, k]⟩
end LedgerRules.Priv.PlanLayout
