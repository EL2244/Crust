import LedgerRules.LiveBorn
/-! A closed plan's id is its message; a plan with a txid is closed and its signatures come from the device, and a plan without one has none (from Built). -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {E : Env W} {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)}
theorem plan_id (hP : P.Ok) (i : Inv E w G) {r x} (h : w.plan? r = some x) : x.id = (if x.closed then some (x.plan.q.hd.m o P) else none) ∧
    match x.txid with
    | none => x.sigs = [] | some m => x.closed = true ∧ m = x.plan.q.hd.m o P ∧ ∃ D, device (core o P Hs low) E x.p x.plan.q = some (D, x.sigs) := by
  obtain ⟨_, _, _, _, _, _, _, _, b⟩ := plan_built hP i h
  have sg : (core o P Hs low).sign (E.seed x.p) x.plan.q = _ := b.sign hP rfl
  obtain ⟨_, _, _, k⟩ := i.plan r x h
  refine ⟨by rw [k.id]; split; exact congrArg (Option.map _) sg; rfl, ?_⟩
  cases e : x.txid with
  | none => exact k.idle e
  | some m =>
    obtain ⟨c, D, p, _⟩ := k.press m e
    exact ⟨c, Option.some.inj (e.symm.trans (plan_txid i h (by simp [e]))), D, p.sign⟩
end LedgerRules.ChainCircuits
