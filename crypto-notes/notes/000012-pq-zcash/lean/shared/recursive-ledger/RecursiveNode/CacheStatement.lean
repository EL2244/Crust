import RecursiveNode.StampStatement
import RecursiveNode.FixedHistoryInputs
/-! The recursive design with the cache: V leaves val or pay. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows List
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (d m dp : Nat) (D : Cs W) (vs : List (View W)) (as : List (Anc W)) (us : List (Step W))
/-- RecursiveRows.Two without validity -/
def TwoLoose : Prop := liftC o (lifts us) ⊆ D ∧ ∀ x w, .v x w ∈ us → Val o P true d dp D x.anc w.e (w.hist.take m) ∨ CachedHistory.Kid o P true d D w.hr (w.hist.take m) false ∨ Sem o P vs as x.anc w.e (w.hist.take m)
variable {o P d m dp D vs as us}
theorem held_loose {Au x} (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (en : Ends o) (nc : NC o.H (zero o) D) (c : Ctx o P d m dp D vs as) (u : TwoLoose o P d m dp D vs as us) (s : ∀ s ∈ us, s.calls o ⊆ D)
    (k : Can o P as x.anc) (h : Held o P (outQuad P true d m) box us (.v x)) : ∃ R0, ∀ R ≥ R0, HeldV o P d m vs Au us R x := by
  obtain ⟨b, w, ls, p, l, e, r⟩ := h
  have ⟨hP, ⟨_, _, _, an⟩, aD, _⟩ := c
  replace r : (ChainCircuits.R o P (outQuad P true d m) Au (.v { x with anc := b }) (.v [] w)).isSome := by simpa only [ChainCircuits.R, e, unlift] using r
  have t : Two o P d m dp D vs as Au [.v { x with anc := b } w] := ⟨Bool.and_eq_true_iff.2 ⟨r, rfl⟩, forall_mem_singleton.2 (s _ p), nofun, fun _ _ q => by cases mem_singleton.1 q; exact u.2 _ _ p⟩
  have z : b ≠ zero o := by
    simp only [ChainCircuits.R, unlift, Option.bind_some, Option.isSome_ite, Bool.and_eq_true] at r
    exact fun q => nc.nz _ (s _ p (.tail _ (.tail _ (.head _)))) ((((V_ok hP.on r.2).1.trans (ancOf_eq hP ..)).symm.trans q :))
  exact (leaf_R ho hn en nc c t (.head _) (k.low hP nc an aD ⟨ls, fun _ q => let ⟨i, p, q⟩ := mem_flatMap.1 q; u.1 (mem_flatMap.2 ⟨i, l p, q⟩), e⟩ z)).imp fun _ g R y => let ⟨r, g⟩ := g R y; ⟨b, w, ls, r, l, e, ⟨p, g.1.2⟩, g.2⟩
end
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.held_loose
