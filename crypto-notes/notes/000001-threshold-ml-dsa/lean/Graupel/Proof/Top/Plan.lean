import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.Claim
open Graupel.Proof
/-! # Graupel: the games between the real game and the game on single attempts, and the hops -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (moment : Moment) (C : Finset Party)

def Apart (l : List (HashInput E)) : Prop := ∀ x ∈ l, ∀ y ∈ l, F.hash x = F.hash y → x = y
/-- Coins are fresh draws, and the other keys of honest parties are random functions. -/
def freshly : (c : PrfCall) → Prog Cell Cell.Ans c.Ans
  | (_, .coins i s u x) => sample (PrfInput.dist (.coins i s u x))
  | c => call (Sum.inr c)
/-- The hashed inputs. -/
abbrev Seen (E : Evaluator) := List (HashInput E)
/-- The game with fresh coins, lost at a collision of the hash. If strict holds, it is also lost if the forged message
has the μ of another message on which an honest party ran W1. -/
def ideal (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) :=
  let ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
  .on Cell.dist ((fun y => (y.1, y.2, [])) <$> opening F T N C ora) (hosting F T N ora (listing F C ora freshly))
    fun f g => do
      let b ← verdict F T N moment ora f g.1
      let μ (m : Bytes) := digest (fun x => ora (.H x)) g.1.log.pub.pk m
      let own ← μ f.msg
      let others ← (g.1.log.events.filterMap fun
        | .step _ _ (.inl (.sign r)) (.openers ..) _ => if r.msg = f.msg then none else some r.msg | _ => none).mapM μ
      pure (b && decide (Apart F g.2 ∧ (strict → own ∉ others)))

/-- One statement for all evaluators, primitives, committees and adversaries. -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (_ : Finset Party), Adversary F T N → Prop) : Prop :=
  ∀ E F T N C A, T ≤ N → N ≤ 128 → #C < T → p E F T N C A
/-- The PRF, collisions of the hash, and repeated strings. -/
def Outer (moment : Moment) : Prop := Always fun _ F T N C A =>
  forge F T N moment C A ≤ advPrf F T N C A moment + advCollision F T N C A + 1 / 2 ^ 257 + (ideal F T N moment C false).chance A
/-- Two messages with one μ. -/
def Mus (moment : Moment) : Prop := Always fun _ F T N C A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (ideal F T N moment C false).chance A ≤ (ideal F T N moment C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
/-- The simulation. The game below is lost if the dealer's zero rows or lock rows have long errors. -/
def Mirrors : Prop := Always fun _ F T N C A =>
  (ideal F T N .opened C true).chance A ≤ (wideGame F T N C).chance ((toWide F T N C).run A) + 2 ^ (-1248 : ℝ)
/-- The adversary's limits pass through the layer. -/
def Through : Prop := Always fun _ F T N C A => ∀ (v : Gains) x e (M : ℕ), v.Bounds Move.isOracle A →
  Commit.Parts Move.isOracle A x e → Sends Move.isOracle A M → Sign.Positive v → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  Wide.Limits caps ((toWide F T N C).run A) (v.under (max · 1) (2 ^ 15 * (M + 2))) (fun k n => x (max k 1) (n + k * (2 ^ 15 * (M + 2))))
    (fun k n => e (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (113 * (M + 2))
/-- The hypothesis on the evaluator gives the ranges of the game below. -/
def Ranged : Prop := ∀ (E : Evaluator) T N C ε, T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  Two.Up.Held.Ranges caps (rosters E T N C) (ε + 2 ^ (-194 : ℝ)) 4096
def Joined : Prop := Outer .opened → Mus .opened → Mirrors → Through → Ranged → Unforgeable
end Graupel
