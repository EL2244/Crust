import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
noncomputable section
namespace Graupel.Proof.Whole
open Graupel.Proof.Up
open Common (Gains Layer Sends onBelow onSide)
open Graupel.Proof.Sign (Engine Caps)
variable {I Q α I' Q' α' β γ : Type} {R : Q → Type} {R' : Q' → Type}

def Tallied (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (c : ℕ → ℕ) (w m s : ℕ) : Prop :=
  L.Profile o o' c ∧ L.Steps o (onBelow o') (fun _ => True) w ∧ L.Steps o (onBelow (!o' ·)) (fun _ => True) m ∧
    L.Steps o (onSide fun _ => true) (fun _ => True) s
end Graupel.Proof.Whole
