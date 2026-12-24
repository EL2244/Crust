import Graupel.Keygen.Joins.Proof.OneKey.Plan
import Graupel.Keygen.Joins.Proof.Own.Top
/-! # A later game that uses the KEM keys again: the steps down to the ideal exchange -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Common Common.Channels MoulinUnaided _root_.Graupel.Keygen.Joins
abbrev Each (p : ∀ T N C R (J : Joint (Program.setup T N C R)) (loads : Table → Prop) (α K₀ P : Type) (κ : Capsule K₀) (σ : Slots)
    (F : Opener κ σ P J.late.Hist α) (Q : ℕ) (_ : EngineWire.Limits) (_ : ℕ) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin N)
    (_ : K₀ → Written.Input (OnKem.format J) κ → Key) (H : K₀ → P × Fin σ.U × κ.CT → Key) (_ : Adversary loads F Q H), Prop) : Prop :=
  ∀ T N C R J loads α K₀ P κ σ F Q L n [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G H A,
    p T N C R J loads α K₀ P κ σ F Q L n party G H A
/-- The game is the real exchange around reading, and a move draws coins once at most. -/
def Reals : Prop := Each fun _ _ _ _ J _ _ _ _ _ _ _ _ L n _ _ _ party G H A =>
  (played L n party G A).Same (Crossed.real party (joint party G H) J.prf J.flat (reading L n A)) ∧
    ∀ qH q₂ M m q₁, Bounded A qH q₂ M m q₁ → Law.Calls Sum.isRight (played L n party G A) M
/-- A call of the exchange becomes one move at most. -/
def Absorbs : Prop := Each fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ party G _ A => ∀ qH q₂ M m q₁ d, Bounded A qH q₂ M m q₁ →
  (∀ y, (A y).Calls Sum.isRight d) → Bounded (absorbed party G A) qH q₂ (M + d) m q₁
end Graupel.Keygen.Links.Joins.OneKey
