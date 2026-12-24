import Graupel.Proof.UpSumBase
open Common
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel (Key)
open Common (Game Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Engine Top Caps Output Yields Batch Holder Held Open Close forgesOf keepOf armOf staged signing raised)
open scoped ENNReal
variable {E : Engine} (g : (z : Sign.Top) → z.Ans E)

abbrev Inside (E : Engine) := (Holder × GeneratorSeed) × Sign.Tries E.Block × Unit
variable {k : Holder × GeneratorSeed} {u : Sign.Tries E.Block}
def heldOf (k : Holder) (x : Open) (b : E.Block) (y : Pair) : Option Held := x.m.bind fun m =>
  let o := cellsOf g k.pk.A (muOf (hashOf g) k.pk m) (x.rounded (Common.image k.pk.A y))
  keepOf (hashOf g) k.s y o (armOf E (hashOf g) b x.k k.s k.γ o)
def opened (u : Sign.Tries E.Block) (pk : PK) (x : Open) (h : Option Held) : Sign.Tries E.Block :=
  { u with used := (x.no, x.k) :: u.used, stage := update u.stage x.τ (staged h)
           mus := x.m.elim u.mus fun m => muOf (hashOf g) pk m :: u.mus }

def tableOf (i : Sign.Public E) : Table E := ⟨i, g (.inr (.a i.rho)), g (.inr (.main i.seed)), g (.inr (.sub i.seed))⟩
end Graupel.Proof.Up.Sums
