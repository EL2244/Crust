import Graupel.Proof.UpMoreTied
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_map val_pure)
open Graupel.Proof.Sign (Engine Top Caps Public)
open Graupel.Proof.Up.Sums (Tied Inside tableOf armed)
open scoped ENNReal
variable {E : Engine}

theorem retabled {κ : Keys E} {T T' t u} (h : Tied { κ with table := T } t u) : Tied { κ with table := T' } t u :=
  ⟨h.blocks, h.used, h.mus, h.new, h.held⟩
end Graupel.Proof.Up.Held
