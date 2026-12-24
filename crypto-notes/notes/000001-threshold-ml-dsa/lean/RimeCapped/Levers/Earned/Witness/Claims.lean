import RimeCapped.Levers.Earned.Statement
import RimeCapped.Levers.Witness.Claims
/-! # Witnesses and controls for earned responses with levers

No session is played here. SignClaims plays sessions to a signature, RimeCapped/Levers/Witness plays one under two counts, and RimeEarned/Witness shows a wait and a response with no lever. -/
noncomputable section
namespace RimeCapped.Levers.Earned.Wit
open Classical Finset Function Relation Common Levers.Row
open Levers.Wit (flat guess)
open RimeEarned (Price Purse)

/-- The widest sound tests beside the programs Off, score and list of t: each passes just what the premises allow. -/
def widest {r : Ints} (t : Programs r) : Programs r :=
  { t with
    passes c := c + (r.row t).fixed ∈ Ball
    admits I c := (r.row t).Admissible I c
    check x s := (r.row t).excess (real x) ≤ 0 ∧ ∀ z < r.counts.length,
      #{i | ∀ y ∈ s i, (r.row t).Admissible y.1 y.2 ∧ (r.row t).level z < nu (ρ := r.row t) y.1 y.2 (real x)} ≤ r.counts.getD z 0 }
/-- **The rows are live.** Some programs exist. The widest tests are sound, with a share of fit challenges of at least 0.013, and some samplers meet the premise on
draws within the allowance of Figures and pass the key check with positive chance. -/
def RowsLive : Prop := ∀ r ∈ rows, Nonempty (Programs r) ∧ ∀ t : Programs r, (widest t).Sound ∧ 0.013 ≤ fitShare (r.row (widest t)) ∧
  (1 / 2 ^ 60 + 0 : ℝ) ≤ 1 / 2 ^ 59 ∧ ∃ D : Draws (r.row (widest t)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ 0 < D.passRate
/-- **The widest tests admit a pair.** The challenge flat + c° is fit, flat passes both filters of the specification on exact values (the peak pk/256 = 216 and sq), and it is admitted on the first m
places of each scored row. -/
def RowsAdmit : Prop := ∀ r ∈ rows, ∀ t : Programs r, let ρ := r.row (widest t)
  ρ.Fits (flat + ρ.fixed) ∧ (Peak (r.pk / 256) flat ∧ ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, auto flat i ^ 2 ≤ r.sq) ∧
    ∃ I : ρ.Places, (∀ p, p ∈ I.1 ↔ p.divNat ≠ 0 ∧ p.modNat.val < r.m) ∧ ρ.admits I flat
/-- **A known piece loses the game.** A caller that guesses the piece has both wins with at least the chance that the search gives it. It opens no session. -/
def Wins : Prop := ∀ (ρ : Row) pr (D : Draws ρ) (U : Type) (u : U) i cp w x msg, ((D.search 64).toOuterMeasure {r | ∃ l, r = some (x, l)}).toReal ≤
  chance pr D i cp w fun y => (guess D x msg y).via fun m => call (Request.base u m)
/-- **Respond waits, then answers.** On a written state with one flagged attempt, which is not shown reachable, its owner gets a wait at a credit under D and the response
on c' at D or more. -/
def Answers : Prop := ∀ (ρ : Row) (pr : Price) (D : Draws ρ) i a x (s : State ρ) f (ready : Fin ρ.K → Option (Ready ρ)) j v, ready j = some v →
  s.sessions = [.flagged f ready] → ∀ cr, 1 ≤ pr.cap → let p : Purse ρ.K Unit := ⟨[()], fun _ => ∅, fun _ => cr, 0⟩
    (cr < pr.D → party pr D i a x (.respond () 0 [j]) (s, p) = pure (.wait, s, p)) ∧
    (pr.D ≤ cr → ∃ s' p', party pr D i a x (.respond () 0 [j]) (s, p) = pure (.sent [v.y.1 + scale v.c (whole x).1], s', p'))
/-- **Half the price passes the count.** On credits alone, with no copy, at most 2^44 attempts give more than ⌊2^44/D⌋ responses at the price ⌊D/2⌋. -/
def Halved : Prop := ∀ r ∈ rows, ∃ w : RimeEarned.Credit.World Unit Unit, ReflTransGen (RimeEarned.Credit.Step r.K ⟨r.D / 2, r.C, 4⟩) ⟨0, 0, 0, 0⟩ w ∧
  w.att () ≤ 2 ^ 44 ∧ w.copies () = 0 ∧ 2 ^ 44 / r.D < w.res ()

end RimeCapped.Levers.Earned.Wit
