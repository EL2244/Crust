import Common.Oracle
import Common.Dist
import MirroredPick.Statement.Prime
/-! # The mirrored pick: the missing residue

A mask of the mirrored pick is uniform on `P - 1` residues, so an opened value misses one residue, which reads the secret.
A further honest value `a` is added to each mask, and a hop passes to a game in which each
opening is uniform modulo `P`.

* `Moment` is the bound for one opening, at the order `β = 2^16`.
* `Residue` is the hop for `2^74` openings that a game asks for one after another.

**Model.** A game is any program. It names the masked value `D` and the distribution of `a`, and it gets the opening `v`
and `a`. The mask is then `v - D - a`, so the game knows it too. The value `a` is drawn at the opening, so it is independent
of `D` given all that went before. It may be a tuple, as the five further values of an exp mask are: it enters through a
map `val` to the residues, each of which has a chance of at most `1/A`.

**Left out.** That the games of the signer have this form (`Masks` shows that the mask of a step is uniform), and the weights in the new game. `Masses`, `Order`
and `Threshold` are stated in the new game and draw `a` by `further`. -/
noncomputable section
namespace MirroredPick
open Classical Common
open scoped ENNReal

variable {B α : Type} (val : B → ZMod P)

/-- The real opening of `D`: a mask uniform on `0, …, P - 2`, and the further value `a` from `μ`. -/
def old (D : ZMod P) (μ : PMF B) : PMF (ZMod P × B) := do
  let ρ ← interval 0 (P - 2)
  let a ← μ
  pure (D + ρ + val a, a)

/-- The value `a` once `v` is drawn: from `μ`, among the values that leave the mask a preimage, so that `v - D - a` is not
the residue `P - 1`. -/
def further (D : ZMod P) (μ : PMF B) (v : ZMod P) : PMF B := given μ fun a => v - D - val a ≠ -1

/-- The opening in the new game: `v` uniform modulo `P`, and then `a`. -/
def new (D : ZMod P) (μ : PMF B) : PMF (ZMod P × B) := do
  let v ← unif (ZMod P)
  let a ← further val D μ v
  pure (v, a)

/-- A request for an opening: the masked value, and a distribution of `a` under which no residue has a chance over `1/A`. -/
structure Opening (A : ℕ) where
  value : ZMod P
  law : PMF B
  spread : ∀ z, law.map val z ≤ (A : ℝ≥0∞)⁻¹

/-- The result of a game whose requests are answered by `answer`. -/
def play {A : ℕ} (answer : ZMod P → PMF B → PMF (ZMod P × B)) (game : Prog (Opening val A) (fun _ => ZMod P × B) α) :
    PMF α :=
  (lawWith (fun x (_ : Unit) => (answer x.value x.law).map (·, ())) game ()).map Prod.fst

/-- **One opening.** The mean of the old mass over the new one, to the power `β = 2^16` and under the new game, is at most
`1 + 0.51 β²/A(P - 1)`. -/
def Moment : Prop := ∀ A ≥ 2 ^ 34, ∀ (B : Type) (val : B → ZMod P) (x : Opening val A),
  renyi (2 ^ 16) (old val x.value x.law) (new val x.value x.law) ≤
    .ofReal (1 + (0.51 : ℝ) * (2 ^ 16) ^ 2 / (A * (P - 1)))

/-- The bound of the hop at a given `A`, for each game with at most `2^74` openings and each event. -/
def Hop (A : ℕ) : Prop := ∀ (B α : Type) (val : B → ZMod P) (game : Prog (Opening val A) (fun _ => ZMod P × B) α),
  game.Calls (fun _ => true) (2 ^ 74) → ∀ E : Set α,
    (play val (old val) game).toOuterMeasure E ≤
      .ofReal (Real.exp (1 / 2 ^ 16)) * (play val (new val) game).toOuterMeasure E ^ (1 - 1 / 2 ^ 16 : ℝ)

/-- **The hop.** For `A ≥ 2^34`, `Pr_old[E] ≤ e^(2^-16) Pr_new[E]^(1 - 2^-16)`. -/
def Residue : Prop := ∀ A ≥ 2 ^ 34, Hop A

end MirroredPick
