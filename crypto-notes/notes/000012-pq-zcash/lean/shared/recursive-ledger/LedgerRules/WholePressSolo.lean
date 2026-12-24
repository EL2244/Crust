import LedgerRules.CoFundingSafety
/-! Whole presses are solo presses. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par}
/-- SOLO: a whole press is a press of the solo signer, with the same screen, lines, signatures, section and lane message -/
theorem pressF_whole {d sd R one sole chk cd en ln own F x r} (on : ∀ k, P.off k = false) (h : pressF o P d sd R one sole chk cd en ln own F x = some r) (w : F.whole) :
    pressL o P d sd R (fun a v q => chk a v ⟨q, [], none, ln.isSome || own⟩) cd en ln own F.q x = some (((r.1.1, r.1.2.2.2.2.1, r.2.1), r.1.2.2.2.2.2), r.2.2) := by
  obtain ⟨_, ⟨_, _, sg, _⟩, _, _, _, _, _, _, _, g, _⟩ := pressF_inv on h
  obtain ⟨q, op, tl, l0⟩ := F
  rw [if_pos (by exact w), Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at g
  obtain ⟨rfl, g⟩ : op = [] ∧ (q.display o P).rest = 0 := g
  obtain ⟨f, ef⟩ : ∃ f, q.fee = some f := by cases e : q.fee; simp [SReq.display, SReq.chg, e] at g; exact ⟨_, rfl⟩
  have k := all_eq_true.1 (Option.ite_none_right_eq_some.1 sg).1
  simp only [SReq.cks, FReq.cks, filter_cons, filter_nil, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq, reduceCtorEq,
    not_false_eq_true, and_self, ite_true, on, Bool.and_eq_true, cons_append, nil_append, forall_mem_cons, Bool.false_or, ef, all_eq_true, beq_iff_eq] at k
  obtain rfl : tl = none := by cases tl; rfl; simp at k
  have w' : q.lo = 0 ∧ q.hi = q.hd.As.length := by simpa [FReq.whole] using w
  have n : q.conds = [] := eq_nil_iff_forall_not_mem.2 fun y m => by
    have := (List.getElem?_eq_some_iff.1 (k.2.2.2.2.1 y m).1.1).1; have := k.2.2.2.2.2.1.1 y m; simp at this; omega
  have s2 := signF_solo (F := ⟨q, [], none, ln.isSome || own⟩) on sg n rfl ((if_pos (congrArg Option.isSome ef)).mpr (.inr (.inr rfl)))
  dsimp only at s2 sg
  clear k
  have dp := (Option.ite_none_right_eq_some.1 s2).2
  cases dp
  have gd : ∀ {b : Bool} {u}, (guard (b = true) : Option Unit) = some u → b = true := fun {b _} h => by cases b; cases h; rfl
  have fe : (FReq.fees ⟨q, [], none, ln.isSome || own⟩ != []) = true := by simp [FReq.fees, ef]
  have w2 : FReq.whole ⟨q, [], none, ln.isSome || own⟩ = true := w
  simp only [pressF, on, Bool.false_or, Bool.not_false, Bool.true_and, fe, Bool.true_or, ite_true, w2, Bool.not_true, Bool.false_and, Bool.or_false, sg, n] at h
  obtain ⟨_, g1, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨s, g2, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ls, c, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, l, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, ⟨⟩, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases h
  have l : ls.length = (q.paid o P).length := by simpa using gd l
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (gd g1)).1
  have : ∀ m, (ls.mapIdx fun i y => { y with kept := m && decide (i < (q.paid o P).length) && y.kept }) = ls.map fun y => { y with kept := m && y.kept } := fun m =>
    ext_getElem (by simp) fun i u _ => by simp at u; simp [← l, u]
  simp only [pressL, pressN, press, on, ef, s2, a, b, c, l, g, g2, this, guard, Option.bind_eq_bind, Bool.not_false, Option.isSome_some, Bool.true_or, Bool.and_self, ite_true,
    Option.bind_some, Option.pure_def, beq_self_eq_true, Bool.or_true, Option.filter_some, Option.map_some]
/-- one party pays the fee: nobody gives to a foreign fee note, and its holder pays all of it -/
theorem RanF.no_cap {D p} (r : RanF o P D p) : (p.2.tail o P).1 = (p.2.q.fee.map fun f => (f.2.2.1.toNat : Int)).getD 0 := by
  have k := r.cks; simp only [FReq.cks, forall_mem_cons, all_eq_true, beq_iff_eq, FReq.fees] at k
  replace k := k.2.2.2.1; unfold FReq.tail
  cases ef : p.2.q.fee with
  | some f => simp [k f (by simp [ef])]
  | none => cases et : p.2.tl with
    | none => rfl
    | some t =>
      have a := X_of (·.2.1) (fun _ : Unit => p.2.q.lo) (p.2.sh o P t.2.2.2.1) [()] (by simp); have b := X_nn (·.2.1) ((p.2.sh o P t.2.2.2.1).of p.2.q.lo)
      have := k t.2.2 (by simp [et]); simp [X, Sh.x] at a b this ⊢; omega
end LedgerRules.Safe
#print axioms LedgerRules.Safe.RanF.no_cap
#print axioms LedgerRules.Safe.pressF_whole
