import Graupel.Proof.UpJoinHost
open Common.Hop Graupel.Proof.Sign
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game Layer Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Engine Top Caps Yields)
open Graupel.Proof.Offsets (Rid Cell)
open scoped ENNReal
variable {E : Engine} (g : (z : Sign.Top) → z.Ans E)

theorem val_plugged {Q σ γ : Type} {V : Q → Type} (K : (x : Q) → σ → PMF (V x × σ)) (p : Prog Sign.Top (Top.Ans E) γ) (fin s) :
    Hop.val K fin (p.via fun z => pure (g z)) s = avg (fixed g p) fun b => fin b s := val_route (fun _ _ => rfl) ..
theorem avg_true (p : PMF Bool) : avg p (fun b => PMF.pure b true) = p true :=
  (bind_true p PMF.pure).symm.trans (congrArg (· true) (PMF.bind_pure p))
end Graupel.Proof.Up.Held
