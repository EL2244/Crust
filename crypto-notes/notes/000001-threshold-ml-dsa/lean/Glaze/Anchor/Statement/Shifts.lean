import Common.Dist
import Glaze.Anchor.Statement.Image

/-!
# Shifts under fresh Gaussian masks

A game shows values `g + s + u`, where `g` is a fresh discrete Gaussian mask and the past fixes the integer vectors `s` (the
shift) and `u` (the rest). Both may read secrets. This file holds Lemma N4 on the anchor: one factor and one small term pay
for dropping all shifts of a run.

What the model takes and leaves.
* A game is a classical program whose calls ask for masked values. It holds the adversary, all oracles and all other code,
  so the past, which holds its draws and all earlier answers, fixes each request.
* One program serves both games, and each call draws a new `g`. The program names `s` and `u`, so it can form `g` from an
  answer in the first game, and it then holds `g - s` in the second. It may also still read `s` in the second game.
* The proof of Theorem N5 in proofs/glaze-lasting-anchor.md, with Lemmas 1 (a) and 4 of proofs/glaze-lasting-pool.md, shows that this models the protocol: a
  mask is read only in the value that it hides, so it may be drawn at the
  call though the protocol commits to it earlier, at Upload, and the second game reads the secret nowhere else.
* The bound on shifts holds on every path. The proof of Theorem N5 gets it from the tests K2 and K2′ on the matrices and from a stop at long
  noise.
* Masks are exact discrete Gaussians (`gauss`). The step from the sampler of the protocol to them is outside.
* The claims go both ways, since other files read the lemma backward.
* Not in Lean: the points above that rest on those two files, the widths of the protocol's masks, quantum queries and any game of
  sessions.
-/

noncomputable section

namespace Glaze.Anchor

open Common Finset
open scoped Classical

/-- A request for a masked value: its length, the width of the mask at each place, the shift `s` and the rest `u`. -/
structure Ask where
  len : ℕ
  width : Fin len → ℝ
  shift : Fin len → ℤ
  rest : Fin len → ℤ

/-- The answer is an integer vector of this length. -/
abbrev Ask.Reply (x : Ask) : Type := Fin x.len → ℤ

/-- A game returns whether the event holds. -/
abbrev Game : Type 1 := Prog Ask Ask.Reply Prop

/-- The environment that answers `g + s + u` for a fresh `g` if `keep` holds, and `g + u` if not. -/
def masks (keep : Bool) : Env Ask Ask.Reply where
  σ := Unit
  start := .pure ()
  answer x _ := (each x.len fun i => gauss (x.width i)).map fun g => (g + (if keep then x.shift else 0) + x.rest, ())

/-- All places have the width `ς` or more, and the shift has a length of at most `s`. -/
def Ask.Fits (x : Ask) (ς s : ℝ) : Prop := (∀ i, ς ≤ x.width i) ∧ √(∑ i, (x.shift i : ℝ) ^ 2) ≤ s

/-- The bound between the two games at `V`, both ways. -/
def Dropped (G : Game) (V : ℝ) : Prop :=
  ∀ keep, (masks keep).Pr G ≤ Real.exp (14 * √V + V / 2) * (masks !keep).Pr G + Real.exp (-98)

/-- **Lemma N4.** Let the game make at most `q` calls on each path, and none that does not fit `ς` and `s`. Then the bound holds
at `V = q s² / ς²`. -/
def ShiftClaim : Prop :=
  ∀ (G : Game) (q : ℕ) (ς s : ℝ), 0 < ς → Law.Calls (fun _ => true) G q → Law.Calls (fun x => ¬ x.Fits ς s) G 0 →
    Dropped G (q * s ^ 2 / ς ^ 2)

/-- On each path all widths are positive, and the squared shifts over the variances of their masks add up to at most `V`. -/
def Within : Game → ℝ → Prop
  | .ret _, V => 0 ≤ V
  | .draw p k, V => ∀ b ∈ p.support, Within (k b) V
  | .ask x k, V => (∀ i, 0 < x.width i) ∧ ∀ r, Within (k r) (V - ∑ i, (x.shift i : ℝ) ^ 2 / x.width i ^ 2)

/-- **The lemma with `V` as a budget**, as the store on modules reads it. Widths may differ between places and calls, and
the past may pick them. -/
def BudgetClaim : Prop := ∀ (G : Game) (V : ℝ), Within G V → Dropped G V

/-- The bound `((6/5) n)^(1/2) 128 ē` on a shift, for an anchor of `m` samples and `n = 256 m`. -/
def shiftBound (m : ℕ) : ℝ := √(6 / 5 * (256 * m)) * 128 * noise m

/-- In each game with at most `2^64` calls (one for each run in proofs/glaze-lasting-anchor.md), widths from `ς` on and shifts up to `s`, the shifts
drop at `e^c` and `2^-141`. -/
def DropsAt (ς s c : ℝ) : Prop :=
  ∀ G : Game, Law.Calls (fun _ => true) G (2 ^ 64) → Law.Calls (fun x => ¬ x.Fits ς s) G 0 →
    ∀ keep, (masks keep).Pr G ≤ Real.exp c * (masks !keep).Pr G + 2 ^ (-141 : ℝ)

/-- **The lemma in figures.** An anchor of 69 samples, as in proofs/glaze-lasting-anchor.md, gives shifts under `2^23.5`, and one of 75 samples a little more.
From the width `2^67.2` on (the pool and the classes A, A′ and W) the factor is `e^0.0043`, or
`e^0.0045` at 75 samples, inside the `e^0.005` of Theorem N5. From `2^66.04` on (all classes of the levers) it is the `e^0.01`
of Corollary N7, at both sizes. The widths are computed from Table 3 of proofs/glaze-lasting-pool.md and Table 2 of proofs/glaze-lasting-levers.md, outside Lean. -/
def ShiftFigures : Prop :=
  shiftBound 69 < 2 ^ (23.5 : ℝ) ∧ 2 ^ (23.5 : ℝ) < shiftBound 75 ∧ DropsAt (2 ^ (67.2 : ℝ)) (2 ^ (23.5 : ℝ)) 0.0043 ∧
    DropsAt (2 ^ (67.2 : ℝ)) (shiftBound 75) 0.0045 ∧ DropsAt (2 ^ (66.04 : ℝ)) (shiftBound 75) 0.01

end Glaze.Anchor

end
