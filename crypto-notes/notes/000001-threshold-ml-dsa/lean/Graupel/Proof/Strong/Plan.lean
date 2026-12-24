import Graupel.Proof.LastMessage.SignPlan
import Graupel.Proof.Top.Plan
import Graupel.Statement.Strong.Claim
open Graupel.LastMessage Graupel.OneMore Graupel.Reductions
/-! # Graupel: the games and hops of the proof of strong unforgeability at the last message -/
noncomputable section
namespace Graupel.Marked
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.OneMore (marking guard drop)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The real game, won by a signature with an unmarked hash. -/
def fresh (A : Adversary F T N) : ℝ := (model F T N).adv (.random Oracle.dist) C (unmarked F T N) A
/-- The game with fresh coins, as Graupel.ideal but for the verdict. -/
def ideal (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) :=
  let ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
  .on Cell.dist ((fun y => (y.1, y.2, [])) <$> opening F T N C ora) (hosting F T N ora (listing F C ora freshly))
    fun f g => do
      let ok ← (unmarked F T N f g.1).via ora
      let μ (m : Bytes) := digest (fun x => ora (.H x)) g.1.log.pub.pk m
      let own ← μ f.msg
      let others ← (g.1.log.events.filterMap fun
        | .step _ _ (.inl (.sign r)) (.openers ..) _ => if r.msg = f.msg then none else some r.msg | _ => none).mapM μ
      pure (decide ok && decide (Apart F g.2 ∧ (strict → own ∉ others)))
abbrev wideGame := Wide.game (rosters E T N C) (links F T N C) caps 0 (fun a _ _ => a) valid

/-! ## The upper hops -/
/-- Two signatures with one hash solve MSIS, or they show two inputs of the hash with equal first 48 bytes. -/
def Split : Prop := ∀ E (F : Primitives E) T N C (A : StrongAdversary F T N) (v : Gains) (M : ℕ), v.Bounds Move.isOracle A →
  Sends Move.isOracle A M → forgeStrong F T N C A ≤ advMsis F T N C 2 (both F T N A) +
    v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 384) + fresh F T N C (first F T N A)
def Outer : Prop := Always fun _ F T N C A =>
  fresh F T N C A ≤ advPrf F T N C A + advCollision F T N C A + 1 / 2 ^ 257 + (ideal F T N C false).chance A
def Mus : Prop := Always fun _ F T N C A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Mirrors : Prop := Always fun _ F T N C A =>
  (ideal F T N C true).chance A ≤ (wideGame F T N C).chance (watched F T N C A) + 2 ^ (-1248 : ℝ)
def Through : Prop := Always fun _ F T N C A => (∀ i, Leaves (fun o => ∀ f ∈ o, weight f.2.h ≤ 55) ((toWide F T N C).run A i)) ∧
  ∀ (v : Gains) x e (M : ℕ), v.Bounds Move.isOracle A →
  Proof.Commit.Parts Move.isOracle A x e → Sends Move.isOracle A M → Sign.Positive v → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  Wide.Limits caps (watched F T N C A) (v.under (max · 1) (2 ^ 15 * (M + 2))) (fun k n => x (max k 1) (n + k * (2 ^ 15 * (M + 2))))
    (fun k n => e (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (113 * (M + 2))

/-! ## The lower hops -/
/-- The hash that the parties picked is that of the point which the layer guard notes, so the layer drops nothing that
the layer marking let through. -/
def Agrees : Prop := Wide.Names → ∀ C H (E : Sign.Engine) (S : Up.Setup E) (R : Up.Held.Rosters S) (N : Wide.Links S)
  (A : Wide.Caller C S Sign.Output), R.Fits → (∀ i, Leaves (fun o => ∀ f ∈ o, weight f.2.h ≤ 55) (A i)) →
  let B := (Reductions.control R N C _).run ((marking R C).run A)
  (Proof.Up.Pad.ideal (Wide.pads R N)).chance ((Wide.middle R N C H (fun a _ _ => a) valid).run B) ≤
    (once Proof.Up.Draws.dist false).chance ((Wide.holders R C H (fun a _ _ => a) valid).run
      ((OneMore.guard C S).run ((toHanded R N C _).run B)))
/-- The layer drop lets through what the layer guard let through. -/
def Dropped : Prop := ∀ C H (E : Sign.Engine) (S : Up.Setup E) (R : Up.Held.Rosters S) B,
  let B' := toInner.run ((toCore E.toEngine).run (Up.Held.caller R C H ((OneMore.guard C S).run B)))
  (Sign.Blind.tried C E .real).chance B' ≤ (Sign.Blind.tried C E .real).chance ((drop C).run B')
/-- Gains and the count of messages pass through the layer guard. -/
def Guards : Prop := ∀ C (E : Sign.Engine) (S : Up.Setup E) B (v : Gains) (M n : ℕ), 34 * C.tries + 4 ≤ n →
  v.Bounds Up.Held.Ask.isOra B → Sends Up.Held.Ask.isOra B M →
  (v.under id n).Bounds Up.Held.Ask.isOra ((OneMore.guard C S).run B) ∧ Sends Up.Held.Ask.isOra ((OneMore.guard C S).run B) M
end Graupel.Marked
