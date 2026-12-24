import Refine.GlazeLasting.Statement.Lanes
/-! # The equation of a lane is that of the model Glaze.Lasting -/
noncomputable section
namespace Refine.GlazeLasting.Model
open Classical
open Glaze (F)
open Check (Claim)
open _root_.Glaze.Lasting (Sq Draw)

/-- The left side of a claim less its value, on the slots x. -/
def gap (c : Claim) (x : ℕ → F) : F := (c.terms.map fun t => t.2 * x t.1).sum - c.value

/-- **Lemma Q2 (b) of proofs/glaze-lasting-pool.md speaks of the claims of the Lean text.** On any slots, the gap of a claim on a difference is sc a - sp - df, and the gap of the
equation of a lane is the left side less the right side of the model's equation. -/
def Equation : Prop := ∀ (L : Layout) (κ : L.Model) (w : Draw Moulin.P L.sources (L.masks + 1)) (q t : ℕ → F) (y : Lanes) (ρ : Record)
    (df : List F) (lambda link : Glaze.Four) (l : ℕ) (x : ℕ → F), l < 5 → y.lanes[l]! = Lane.of L κ w q t →
  let a (s : Sq L.sources L.masks) := x (L.source y.coin (L.number s))
  let sp (i : ℕ) := x (L.spare y.group l i)
  let d (s : Sq L.sources L.masks) := df[l * L.squares + L.number s]!
  (∀ s, gap (y.claims L ρ df lambda link)[l * L.squares + L.number s]! x = κ.sc 7 w s * a s - sp (κ.place 7 w s) - d s) ∧
  gap (y.claims L ρ df lambda link)[5 * L.squares + 4 + l]! x =
    (κ.Lf 7 w (Sum.elim (q ·) (t ·)) a (fun _ => x (L.plain y.coin)) - 2 * ∑ s, κ.w 7 w s * d s * sp (κ.place 7 w s) - sp L.squares) -
      (∑ s, κ.w 7 w s * d s ^ 2 + ρ.spare[5 * y.group + l]!)

end Refine.GlazeLasting.Model
