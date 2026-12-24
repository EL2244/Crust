import MoulinUnaided.Proof.EngineWire.PartsFair
/-! # The parts of tosses and seeds: witness and control -/
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Moulin.Engine Parts

/-- **The premise on parts holds** for tosses and for seeds. -/
def PartsFair : Prop := ∀ (G : Setup) (Γ : Suite G) x, (Γ.tables.σ x).Fair (Γ.tables.μ x)
/-- **Control.** Without the premise the two tables differ. -/
def FairNeeded : Prop := ¬ ∀ (Λ : Parts.Shape) (α : Type) (A : Prog (Call Λ) (Call.Ans Λ) α),
  (lawWith byParts A fun _ _ => none).map Prod.fst = (lawWith atOnce A fun _ => none).map Prod.fst

theorem partsFair : PartsFair := fun _ => fair_tables
theorem fairNeeded : FairNeeded := fun h => by
  have := h ⟨Unit, fun _ => Unit → Bool, fun _ => .pure fun _ => true, fun _ => ⟨Unit, fun _ => Bool, .refl _, fun _ => .pure false⟩⟩ Bool
    (.ask (.part () ()) .ret)
  simp only [lawWith, byParts, atOnce, Option.elim_none, PMF.pure_map, PMF.pure_bind] at this
  have := congrArg (· true) this
  simp at this
end MoulinUnaided.EngineWire.Witness
