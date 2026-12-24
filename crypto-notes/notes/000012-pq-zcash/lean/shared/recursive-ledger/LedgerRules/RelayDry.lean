import LedgerRules.QuadHistorySlot
/-! The pool's native test files words and closes no file. -/
namespace LedgerRules.ChainCircuits
@[reducible] def Hist.dry (Hs : Hist) (P : Par) (two : Bool) (win : {X : Type} → Hs.S X → Win X) : Hist :=
  { Hs with step := fun _ s t v => (v.pairs.foldlM (Win.file P two t) (win s)).map fun _ => s }
theorem dryQuad {W} [DecidableEq W] (o : Ops W) (P two cv d m R s b ms) :
    (apply o P ((hQuad P two cv d m R).dry P two (·.1)) s b ms).toBool = (apply o P (hQuad P two cv d m R) s b ms).toBool := by
  simp only [apply, hQuad, bind, Except.bind]
  generalize List.foldlM (Win.file (W := W) P two s.n) _ _ = z
  generalize need P .room _ = a; generalize need P .one _ = c; generalize List.forM (m := Except Ck) _ _ = e
  cases a <;> cases c <;> cases e <;> cases z <;> rfl
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.dryQuad
