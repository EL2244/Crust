import Refine.Glaze.Statement.Parts.Start
import Rust.GlazeJoinedKeys.Funs
import Glaze.Centred.Game.Statement.Series
/-! # What key::shape keeps

The claims on keys take the starting values from Refine.Glaze.Start. -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Mldsa (par)
open _root_.Glaze.Game.Spec (wide less inverted rooted nearest)
open Glaze (Ints ip pairs setOf)
open Glaze.Nonce (wideOf restOf weighed)

abbrev Start := (Fin 256 → ℤ) → Fin 256 → ℤ
variable (reciprocal root : Start)
/-- Newton's steps from Gamma and kappa at 96 bits to kappa^-1 / D and phi / D, as in the model's Line.shape. -/
def newton (load k : Fin 256 → ℤ) (D : ℕ) : (Fin 256 → ℤ) × (Fin 256 → ℤ) :=
  let inverse := inverted k (reciprocal k); let square := wide inverse inverse
  let b := less 1 (wide load square); let s := less 1 (-wide b (rooted b (root b)))
  let scaled (a : Fin 256 → ℤ) (t : Fin 256) := if D = 1 then a t else nearest (a t * (2 ^ 96 / D)) 96
  (scaled inverse, scaled (wide square (inverted s (reciprocal s))))
/-- T holds the rest, kappa and the numbers of the row, and its kappa^-1 and phi are Newton's, on Gamma with the variances of T. -/
structure Shapes (row : params.Row) (d : params.Derived) (rest : key.Rest) (κ : Ints) (T : key.Tested) : Prop where
  copied : T.rest = rest ∧ T.kappa = κ ∧ T.row = row.number ∧ T.bound = (d.m0, d.b) ∧ T.l.val = (par (setOf d.format)).l
  variances : pairs (T.variances.val ++ [T.wide]) = (pairs [d.var1, d.var2, d.var0]).map fun v => (v.1 - 16 ^ 2 * v.2, v.2)
  steps : let t := restOf T; let P := par (setOf d.format)
    ((t.inverse[·]), (t.phi[·])) = newton reciprocal root ((weighed P.l P.k { t with scale := t.scale ^ 2 } t.x)[·])
      (fun e => nearest ((ip κ)[e] * 2 ^ 40 * d.inverse_scale.val) 70) t.scale.toNat

end Refine.GlazeJoined
