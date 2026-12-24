import Graupel.Proof.UpSpec
import Graupel.Proof.WholeCountDownSpec
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Imitate
import Shared.Circuit.Base1Graupel
open Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (tests)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole
export Graupel.Proof.Whole (Tallied)
end Graupel.Proof.Two.Whole
noncomputable section
namespace Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up
open Common (Gains Layer Sends onBelow onSide)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Rosters Look)
variable {I Q α I' Q' α' β γ : Type} {R : Q → Type} {E : Engine} {S : Setup E}

def Layered : Prop := ∀ C (E : Sign.Engine) (S : Setup E) (R : Rosters S) (N : Wide.Links S) H (α β : Type) (look : Look S α β),
  Tallied (Reductions.control R N C α) Wide.Call.isOra Wide.Op.isOra id 32 128 0 ∧
  Tallied (toHanded R N C α) Wide.Op.isOra Held.Ask.isOra (max · 2) 3 1 128 ∧
  Tallied (toHeldWith R look) Held.Ask.isOra Held.Call.isOra id 3 1 128 ∧
  Tallied (toSign R C H α) Held.Call.isOra Sign.Call.isOra id 133 1 0
end Graupel.Proof.Two.Whole
