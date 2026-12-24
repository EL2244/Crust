import Common.Hops.Proof.Eval
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.HideSpec
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.SignLabelLab
import Graupel.Proof.Signer.WCDitherCoset
import Graupel.Proof.UpPadSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
open Common.Hop
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Function Common
open Graupel.Proof.Games
open Graupel.Proof.Sign (Engine Top Caps)
open Graupel.Proof.Offsets (Cell)

theorem fixed_first {Z γ : Type} {W : Z → Type} (t : (z : Z) → W z) (p : PMF γ) (f : γ → Prog Z W Bool) :
    fixed t (sample p >>= f) true = avg p fun a => fixed t (f a) true := bind_true ..
theorem lazy_first {Z γ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (p : PMF γ) (f : γ → Prog Z W Bool) (t) :
    lazy ν (sample p >>= f) t true = avg p fun a => lazy ν (f a) t true := bind_true ..
end Graupel.Proof.Up.Held
