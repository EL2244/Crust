import Nunatak.Engine.Keygen.Witness.Signed
import Nunatak.Engine.Keygen.Proof.Signed.Forge
/-! # The forgers win where a message is planted -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed.Witness
open Common Nunatak.Protocol

/-- **Control: the terms of EUF-CMA are reached.** Under the premises of `PlantWins` and a code that is one to one for each sender, the
two forgers against the scheme, run on the adversary that plants a message, win with chances whose sum is at least 1 less three
times ML-KEM's rate of failure. -/
def PlantForges : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c i : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (ik : Γ.PK) (ρ : Roles), i ≠ c →
    Sure Γ → Plain Γ code → (∀ ik ρ hs, NoDraw (dg ik ρ hs)) →
    1 - 3 * κ.fails ≤ forgeries c code C nm Mac F expandA dg (oneRun ρ (plant c code C nm Mac F expandA ik i ρ))
theorem plantForges : PlantForges := fun G κ Γ _ Yb _ _ L C nm Mac F expandA c i code dg ik ρ hi sure plain hd =>
  (plantWins G κ Γ Yb L C nm Mac F expandA c i code dg ik ρ hi sure plain.1 hd).trans
    (((Prog.Below.map _ fun _ => And.right).pr _).trans (forges G κ Γ Yb L C nm Mac F expandA c code dg _ _ plain))
end Nunatak.Engine.Keygen.Signed.Witness
