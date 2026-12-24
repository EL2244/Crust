import Graupel.Statement.LastMessage.Base
import Graupel.Turns.Whole.Proof.SignPlan
import Graupel.Turns.Whole.Proof.WidePlan
import Graupel.Turns.Whole.Statement.Claim
/-! # Graupel with tokens: the games between the real game and the game on single attempts, and the hops -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two.Whole.Wide
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

def Apart (l : List (Hashed E)) : Prop := ∀ x ∈ l, ∀ y ∈ l, F.hash x = F.hash y → x = y
/-- Coins and tokens are fresh draws, and the other keys of honest parties are random functions. -/
def freshly : (c : PairCall) → Prog Cell Cell.Ans c.Ans
  | (_, .inl (.coins i s u x)) => sample (PrfInput.dist (.coins i s u x))
  | (_, .inr (.token _ _ T _)) => sample (unif (Token T))
  | c => call (Sum.inr c)
/-- The hashed inputs. -/
abbrev Seen (E : Evaluator) := List (Hashed E)
/-- The messages that commands named. -/
def named (w : Log (scheme F Z)) : List Bytes := w.events.filterMap fun
  | .step _ _ (.inl (.sign r)) .. => some r.msg | .step _ _ (.inl (.other (.helping _ msg ..))) .. => some msg | _ => none
/-- The game with fresh coins, lost at a collision of the hash. If strict holds, it is also lost if the forged message
has the μ of another message that a command named. -/
def ideal (strict : Bool) : Game (Given E) (Moves F Z) (Forgery types) :=
  let ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
  .on Cell.dist ((fun y => (y.1, y.2, [])) <$> opening F Z C fun z => ora (.inl z))
    (hosting F Z (fun z _ u => (·, u) <$> ora z) fun r x s _ u =>
      (step Z s r x).serve (listing F C ora freshly s.secrets) u)
    fun f g => do
      let b ← (fun b => decide b) <$> (clean F Z f g.1).via ora
      let μ (m : Bytes) := digest (fun x => ora (.inl (.H x))) g.1.log.pub.pk m
      let own ← μ f.msg
      let others ← ((named F Z g.1.log).filter (· ≠ f.msg)).mapM μ
      pure (b && decide (Apart F g.2 ∧ (strict → own ∉ others)))
/-- The game on single attempts, won by any valid signature. -/
abbrev wideGame := Tokens.game (rosters E Z C) (links F Z C) caps 0 (fun a _ _ => a) LastMessage.valid

/-- One statement for all evaluators, primitives, sizes and adversaries. -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (_ : Finset Party), Adversary F Z (Forgery types) → Prop) :
    Prop := ∀ E F Z C A, Z.Fit → #C ≤ Z.f → p E F Z C A
/-- A forgery at either count is a clean forgery, or a member was barred. -/
def Split : Prop := Always fun _ F Z C A => ∀ moment,
  chance F Z (goal F Z moment) C A ≤ chance F Z (barred F Z) C A + chance F Z (clean F Z) C A
/-- The PRF, collisions of the hash, and repeated strings. -/
def Outer : Prop := Always fun _ F Z C A =>
  chance F Z (clean F Z) C A ≤ outer F Z C A + 1 / 2 ^ 257 + (ideal F Z C false).chance A
/-- Two messages with one μ. -/
def Mus : Prop := Always fun _ F Z C A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (ideal F Z C false).chance A ≤ (ideal F Z C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
/-- The simulation. The game below is lost if the dealer's zero rows or lock rows have long errors. -/
def Mirrors : Prop := Always fun _ F Z C A =>
  (ideal F Z C true).chance A ≤ (wideGame F Z C).chance (watched F Z C A) + 2 ^ (-1248 : ℝ)
/-- The adversary's limits pass through toWide and watch. -/
def Through : Prop := Always fun _ F Z C A => ∀ (v : Gains) x e (M : ℕ), v.Bounds Move.isOracle A →
  Commit.Parts Move.isOracle A x e → Sends Move.isOracle A M → Sign.Positive v → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  Tokens.Limits caps (watched F Z C A) (v.under (max · 1) (2 ^ 15 * (M + 2)))
    (fun k n => x (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (fun k n => e (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (113 * (M + 2))
/-- The hypothesis on the evaluator gives the ranges of the game below. -/
def Ranged : Prop := ∀ (E : Evaluator) (Z : Sizes) C ε, Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε →
  Two.Up.Tokens.Held.Ranges caps (rosters E Z C) (ε + 2 ^ (-194 : ℝ)) 4096
/-- The key-only forger's caller forges on no message whose lock it asked for, and on at most 55 hints. -/
def Silent : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) C A,
  LastMessage.Quiet (freshBlocks F Z C A none) ∧ ∀ i, Leaves Key.Hinted (freshBlocks F Z C A none i)
end Graupel.Turns.Whole
