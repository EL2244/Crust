import Block.Engine.Proof.Rules
import Moulin.Proof.Engine.BaseLaw
open Common Common.Coin Shared.Circuit
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (lawOf lawOf_bind lawOf_call lawOf_map lawOf_unif)
open Classical Finset
open scoped ENNReal
variable {Q' Q₂ Q₃ α β γ σ σ' : Type} {R : Q' → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {G : Setup}

section
variable (a : (x : Q') → PMF (R x))
end

def portLaw (exact : Bool) : (x : Port G) → PMF x.Reply
  | .draw l => l.pmf exact
  | .send _ => .pure (⟨{}, 0, 0, (0, 0, 1, 0), 0, none⟩ : Got G)
theorem lawD_eq (exact : Bool) (p : PartyProg G α) : lawD exact p = lawOf (portLaw exact) p := by
  unfold lawD
  induction p with
  | ret v => exact PMF.pure_map _ _
  | coin n k ih => exact (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext ih))
  | ask x k ih =>
    cases x with
    | draw l => exact (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext ih))
    | send m =>
      refine (PMF.map_bind _ _ _).trans ((PMF.pure_bind _ _).trans ((ih _).trans ?_))
      exact (PMF.pure_bind _ fun r => lawOf (portLaw exact) (k r)).symm
section
variable (H : Bytes → Out)
end
section
variable (exact : Bool)
theorem lawD_pure (v : α) : lawD exact (pure v : PartyProg G α) = .pure v :=
  lawD_eq _ _
theorem lawD_bind (p : PartyProg G α) (f : α → PartyProg G β) : lawD exact (p >>= f) = (lawD exact p).bind fun v => lawD exact (f v) := by
  simp only [lawD_eq, lawOf_bind]
theorem lawD_map (f : α → β) (p : PartyProg G α) : lawD exact (f <$> p) = (lawD exact p).map f := by
  simp only [lawD_eq, lawOf_map]
theorem lawD_draw (l : Dist) : lawD exact (draw (G := G) l) = l.pmf exact :=
  (lawD_eq _ _).trans (lawOf_call _ (Port.draw l))
theorem lawD_unif (β : Type) [Fintype β] [Nonempty β] : lawD exact (Coin.unif β : PartyProg G β) = PMF.uniformOfFintype β := by
  rw [lawD_eq, lawOf_unif]
end
end MoulinBlock.Engine
