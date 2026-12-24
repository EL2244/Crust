import Refine.GlazeLevers.Statement.Lanes
import Refine.GlazeLasting.Statement.Modelled
/-! # What the claims of a call say on slots -/
noncomputable section
namespace Refine.GlazeLevers
open Finset
open Glaze (F Four Hash)
open GlazeLasting.Layout (value)

/-- **The forms complete the squares.** If no w_s omega_s is zero, the weighted squares of the forms of the sources add up to psi'_s a_s^2 over the sources and
g_st a_s a_t over the crosses. -/
def Lanes.Squared : Prop := ∀ (L : Layout) (g w omega a : ℕ → F), L.Fits → (∀ s < L.sources, w s * omega s ≠ 0) →
  ∑ s ∈ range L.sources, w s * value a (L.form g w omega s) ^ 2 =
    ∑ s ∈ range L.sources, L.reduced g w omega s * a s ^ 2 + ∑ x ∈ range L.crosses.length, g x * (a L.crosses[x]!.1 * a L.crosses[x]!.2.1)
/-- The true atoms of a coin whose sources, masks and u are a. -/
def Layout.truth (L : Layout) (a : ℕ → F) (i : ℕ) : F :=
  if i < L.one then a i else if i = L.one then 1 else if i < L.crossed then a (L.sources + (i - L.one - 1)) ^ 2
  else a L.crosses[i - L.crossed]!.1 * a L.crosses[i - L.crossed]!.2.1
/-- **The claims of a call weigh the errors of the coin.** Let the lanes be those of coin k and a group, under any family of streams, on any view, and let df be the true
differences on the slots x. Each claim on a difference is then true of x, the four claims on the link have the gaps mu + lambda' u - l, and the gap of the equation of
lane l is the sum of the errors of the opened values against their formulas on the true atoms, under the words times 7 or 1, plus the errors of the opened squares under
psi', less the error of the spare sum. psi' may be zero, so a lane can pass a false square. No chance is claimed here. -/
def Lanes.Weighed : Prop := ∀ (H : Hash) (L : Layout) far (ρ : Record) k group view y (x spare : List F) (lambda link : Four), L.Fits →
  Lanes.of H L far ρ k group view = some y →
  let f := L.formulas far (ρ.q L k) (ρ.t L k)
  let gaps := (y.claims L spare (y.shares L x) lambda link).map (·.gap x)
  let a (s : ℕ) := x[L.source k s]!
  gaps.length = 5 * L.squares + 9 ∧ (∀ i < 5 * L.squares, gaps[i]! = 0) ∧
    (∀ j : Fin 4, gaps[5 * L.squares + j]! = x[L.mu (k / L.per) j]! + lambda j * a L.squares - link j) ∧
    ∀ l < 5, ∃ w ∈ words H L view l, let psi (j : ℕ) := w.1[j]!; gaps[5 * L.squares + 4 + l]! =
      Lane.times L f psi * ∑ j ∈ range (L.masks + 1), psi j * (ρ.t L k j - ∑ i ∈ range L.atoms, f[j]! i * L.truth a i) +
        ∑ s ∈ range L.sources, Lane.onSquare L f psi (w.2[·]!) s * (ρ.q L k s - a s ^ 2) -
        (spare[5 * group + l]! - (∑ i ∈ range L.squares, L.weight i * x[L.spare group l i]! ^ 2 - x[L.spare group l L.squares]!))

end Refine.GlazeLevers
