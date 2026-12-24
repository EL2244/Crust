import AccountVoids.ByteStep
/-! The machine on bytes is the image of the machine on terms. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 200000
namespace LedgerRules.LiteralVoids.TermBytesModel
variable [S : Src] {c : Core Term} {c' : ∀ t : Tgt, Core t.W} [CM c c'] [Laws c] {E : Env Term} {E' : ∀ t : Tgt, Env t.W} [EM E E'] [KM c c' E E'] {w : World c}
/-- admissibility of the moves that name a party -/
def stepB {W} [DecidableEq W] {c : Core W} (E : Env W) (w : World c) : Move c → Option Bool
  | .plan p _ tip q tape => some ((w.nodes[tip]?).isSome && (tape ≤ w.t && q.coinOk c.joint p && E.accts.any (·.1 == p) && q.ins.all fun x => x.1.1 == p) &&
      q.outs.all (fun x => (payee E w x.1).isSome) && (payee E w q.chg).isSome)
  | .pressX p s => some (can E w.K (c.docSReq s) && E.accts.any (·.1 == p))
  | .ask _ _ _ tip pol _ => some ((w.nodes[tip]?).isSome && pol.mode ≤ 2) | .credit _ _ _ tip => some (w.nodes[tip]?).isSome
  | .reveal x => some (revOk E x) | _ => none
omit S in
theorem mapM_is {α β} (g : α → Option β) : ∀ l : List α, (l.mapM g).isSome = l.all fun x => (g x).isSome
  | [] => rfl | a :: l => by rw [List.mapM_cons, List.all_cons, ← mapM_is g l]; cases g a; rfl; cases l.mapM g <;> rfl
omit S in
theorem stepB_eq {W} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {m b} (h : stepB E w m = some b) : (LedgerRules.step E w m).isSome = b := by
  cases m <;> cases h <;> simp only [LedgerRules.step]
  · next p d tip q tape =>
    cases w.nodes[tip]?; rfl
    cases (tape ≤ w.t && q.coinOk c.joint p && E.accts.any (·.1 == p) && q.ins.all fun x => x.1.1 == p); rfl
    have : ∀ k : Payee W × Nat × Nat → Nat → W → W × Nat × W, q.outs.all (fun x => (payee E w x.1).isSome) = (q.outs.zipIdx.mapM fun y => (payee E w y.1.1).map (k y.1 y.2)).isSome := fun k => by
      rw [mapM_is]; conv => lhs; rw [← List.zipIdx_map_fst 0 q.outs, List.all_map]
      simp [Function.comp_def]
    rw [this fun x i k => (k, x.2.1, if x.2.2 = 0 then E.coin (if tape = 0 then w.t else tape - 1) (2 * i + 1) else E.nseed (x.2.2 - 1))]
    show (Option.bind _ _).isSome = _; generalize List.mapM (m := Option) _ q.outs.zipIdx = y; cases y; rfl
    cases payee E w q.chg; rfl
    simp only [guard, if_true, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    (repeat' split) <;> rfl
  · next p s => cases (can E w.K (c.docSReq s) && E.accts.any (·.1 == p)); rfl; cases device c E p s <;> rfl
  · next tip pol _ => cases w.nodes[tip]?; rfl; by_cases h : pol.mode ≤ 2 <;> simp [h, guard]
  · next tip => cases w.nodes[tip]? <;> rfl
  · next x => cases revOk E x; rfl; cases x <;> rfl
def formB {W} [DecidableEq W] {c : Core W} (E : Env W) (w : World c) (b : Bool) : Move c → Bool
  | .plan p _ tip q tape => tip < w.nodes.length && tape ≤ w.t && q.coinOk c.joint p && E.accts.any (·.1 == p) && q.ins.all (·.1.1 == p) &&
      (q.chg :: q.outs.map (·.1)).all fun | .acct a => E.accts.contains a | _ => true
  | .join r hon hos order => r < w.plans.length && joinOk E w r hon hos.length order && w.ev.all fun | .join r' .. => r' != r | _ => true
  | .pressX p _ => E.accts.any (·.1 == p)
  | .answer t _ tip .. => (w.heard.lookup t).isSome && tip < w.nodes.length
  | .deliver a _ tip => E.accts.contains a && tip + 1 == w.nodes.length
  | .forge .. | .offer .. => true
  | _ => b
omit S in
theorem formB_eq {W} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} (m : Move c) : m.formed E w = formB E w (LedgerRules.step E w m).isSome m := by cases m <;> rfl
theorem someJ {m} (h : ∀ r x, w.plan? r = some x → NS x.p) : R (LedgerRules.step E w m).isSome (fun t => (LedgerRules.step (E' t) (mp t w) (mp t m)).isSome) ∧ R (m.formed E w) fun t => (mp t m).formed (E' t) (mp t w) := by
  have b : R (stepB E w m) fun t => stepB (E' t) (mp t w) (mp t m) := by unf; par
  have a : R (LedgerRules.step E w m).isSome fun t => (LedgerRules.step (E' t) (mp t w) (mp t m)).isSome := by
    cases e : stepB E w m with
    | some x => exact b.mono fun t z => (stepB_eq (z.trans ((Cst.eq ..).trans e))).trans (stepB_eq e).symm
    | none => exact (stepJ (by cases m <;> first | exact h _ | trivial | cases e)).mono fun t z => (congrArg _ z).trans Option.isSome_map
  refine ⟨a, ?_⟩; simp only [formB_eq]
  refine R.subC (fun t y => formB (E' t) (mp t w) y (mp t m)) a ?_; generalize (LedgerRules.step E w m).isSome = y; clear a b; unf; par
end LedgerRules.LiteralVoids.TermBytesModel
