import Frm.TestBox
import Frm.LssParity
import Frm.LssLaw
/-! Tests of the Shamir and replicated sharings, of Lagrange coefficients and of the coins of a sharing. -/
namespace Frm.Test.LayCodes
open Skel Skel.Dist Comp Comp.Tests Frm.Lss

/-- (1 − 2X)(1 − 3X) = 1 − 5X + 6X², by coefficients and by values. -/
theorem polynomial :
    let inv (i : Nat) : Int := i
    coefs inv [2, 3] = [-5, 6] ∧ coefs inv [] = [] ∧ [0, 1, 2].map (coef inv [2, 3]) = [-5, 6, 0] ∧ [0, 1, 2].map (vanish inv [2, 3]) = [1, 2, 15] := by
  decide +kernel

/-- A Shamir share is the value of x + ρ₀ X + ρ₁ X² at the party's point, and the sharing of 1 vanishes at the points listed. -/
theorem shamir_rows :
    let S : Par Nat Nat Rat := shamir (· / 10) (· + 1) (↑·) (fun i => 1 / i) fun c => if c = 0 then [2] else [12, 13]
    S.rows 3 = [3] ∧ (S.com 12, S.dim 1) = (1, 2) ∧ [2, 3].map (S.row 0 (7 : Rat) fun j => j + 5) = [17, 22] ∧ S.row 1 (7 : Rat) (fun j => j + 5) 2 = 41 ∧
      [2, 4].map (S.ell 0) = [0, -1] ∧ [12, 13, 6].map (S.ell 1) = [0, 0, 7 / 26] := by
  decide +kernel

/-- The summands of a replicated sharing add up to the secret, a party holds those of the sets that it is outside, and the sharing of 1 lies in
the summand that the corrupt parties lack. -/
theorem replicated_rows :
    let S := replicated Int (· / 10) (· + 3) (fun c t => [10 * c + t]) fun c => 2 * c
    [0, 1, 5, 12].map S.rows = [[1, 2], [0, 2], [0, 1, 2], [0, 1, 3]] ∧ [0, 1, 2].map (S.row 0 (7 : Int) fun j => 10 * j + 10) = [-23, 10, 20] ∧
      [0, 1, 2, 3].map (S.row 1 (7 : Int) fun j => 10 * j + 10) = [-53, 10, 20, 30] ∧ [0, 1, 2].map (S.ell 0) = [1, 0, 0] ∧
      [0, 1, 2, 3].map (S.ell 1) = [0, 0, 1, 0] := by
  simp +decide [replicated, List.range_succ]

/-- The Lagrange coefficients of the points 1, 2 and 3 for the points 0 and 4. -/
theorem lagrange :
    let c (z : Rat) := [1, 2, 3].map (lag (fun i : Nat => (i : Rat)) (fun i => 1 / i) [1, 2, 3] z)
    c 0 = [3, -3, 1] ∧ c 4 = [1, -3, 3] := by
  simp +decide only [lag, List.map, List.filter, ne_eq, decide_not, decide_true, decide_false, Bool.not_true, Bool.not_false]
  decide +kernel

/-- All points need their inverses, and the listed parties are distinct and have distinct points. -/
theorem points :
    let pt (i : Fin 3) : Rat := if i = 0 then 2 else 3
    Points pt (fun i => 1 / pt i) [0, 1] ∧ ¬ Points pt (fun i => if i = 2 then 1 else 1 / pt i) [0, 1] ∧ ¬ Points pt (fun i => 1 / pt i) [0, 1, 1] ∧
      ¬ Points pt (fun i => 1 / pt i) [0, 1, 2] :=
  ⟨⟨by decide +kernel, by decide, by decide +kernel⟩, fun h => absurd (h.unit 2) (by decide +kernel), fun h => absurd h.nodup (by decide),
    fun h => absurd (h.inj 1 (by decide) 2 (by decide) rfl) (by decide)⟩

/-- Two coins are drawn independently, and the places after them hold 0. -/
theorem coins_law (G) : ((coins Int (unif [(3 : Int), 4]) 2).map fun ρ => [ρ 0, ρ 1, ρ 2]).E G =
    (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => G [a, b, 0] := by
  simp [coins, put]

end Frm.Test.LayCodes
