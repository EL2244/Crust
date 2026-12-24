import Graupel.Proof.LastMessage.SignPlan
import Graupel.Proof.Top.Plan
import Graupel.Statement.OneMore.Reductions
open Common Graupel.Proof
/-! # Graupel: the games and hops of the proof of one-more unforgeability -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The real game, won by a packed list that is longer than the count. -/
def longer (A : Adversary F T N) : ℝ := (model F T N).adv (.random Oracle.dist) C (fun f g => pure (More F T N g.log f)) A
/-- The game with fresh coins, as Graupel.ideal but for the verdict. -/
def ideal (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) :=
  let ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
  .on Cell.dist ((fun y => (y.1, y.2, [])) <$> opening F T N C ora) (hosting F T N ora (listing F C ora freshly))
    fun f g => do
      let μ (m : Bytes) := digest (fun x => ora (.H x)) g.1.log.pub.pk m
      let own ← μ f.msg
      let others ← (g.1.log.events.filterMap fun
        | .step _ _ (.inl (.sign r)) (.openers ..) _ => if r.msg = f.msg then none else some r.msg | _ => none).mapM μ
      pure (decide (More F T N g.1.log f) && decide (Apart F g.2 ∧ (strict → own ∉ others)))
/-- The last step that asks only for an output. -/
def present {E : Proof.Sign.Engine} : Up.Held.Ends E Sign.Output := fun o _ _ => pure o.isSome
abbrev wideGame := Wide.game (rosters E T N C) (links F T N C) caps 0 (fun a _ _ => a) present

/-! ## The upper hops -/
/-- A packed list reads back. -/
def Unpacks : Prop := ∀ l : List (High × Sig), (∀ e ∈ l, e.2.ct.length = 48) → unpack (pack l) = l
/-- Two signatures with one commitment solve MSIS, and otherwise the list is packed. -/
def Split : Prop := ∀ E (F : Primitives E) T N C n (A : ManyAdversary F T N), (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
  forgeMore F T N C A ≤ advMsis F T N C n A + longer F T N C (packed F T N n A)
/-- The limits of the adversary pass through the layer packing. -/
def Packs : Prop := ∀ E (F : Primitives E) T N n (A : ManyAdversary F T N) (M : ℕ), Sends Move.isOracle A M →
  Sends Move.isOracle (packed F T N n A) M ∧ (packing F T N n).Profile Move.isOracle Move.isOracle id ∧
  (packing F T N n).Own Move.isOracle (onBelow Move.isOracle) A (7 * n)
def Outer : Prop := Always fun _ F T N C A =>
  longer F T N C A ≤ advPrf F T N C A + advCollision F T N C A + 1 / 2 ^ 257 + (ideal F T N C false).chance A
def Mus : Prop := Always fun _ F T N C A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Mirrors : Prop := Always fun _ F T N C A => (∀ x, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (A x)) →
  (ideal F T N C true).chance A ≤ (wideGame F T N C).chance (counted F T N C A) + 2 ^ (-1248 : ℝ)
def Through : Prop := Always fun _ F T N C A => ∀ (v : Gains) x e (M : ℕ), v.Bounds Move.isOracle A →
  Commit.Parts Move.isOracle A x e → Sends Move.isOracle A M → Sign.Positive v → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  Wide.Limits caps (counted F T N C A) (v.under (max · 1) (2 ^ 15 * (M + 2))) (fun k n => x (max k 1) (n + k * (2 ^ 15 * (M + 2))))
    (fun k n => e (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (113 * (M + 2))

/-! ## The lower hops -/
/-- The chosen signature is valid. -/
def Sifted : Prop := Unpacks → ∀ E (F : Primitives E) T N C n (A : ManyAdversary F T N),
  (Up.Held.signed caps engine present).chance (handed F T N C (packed F T N n A)) ≤
    (Sign.Blind.sign caps engine).chance (central F T N C (packed F T N n A))
/-- The layer drop lets the chosen signature through. -/
def Dropped : Prop := Unpacks → ∀ E (F : Primitives E) T N C n (A : ManyAdversary F T N),
  (Sign.Blind.tried caps engine .real).chance (Reductions.toInner.run (tableless F T N C (packed F T N n A))) ≤
    (Sign.Blind.tried caps engine .real).chance (freshBlocks F T N C (packed F T N n A))
/-- The calls of oracles that the forger's game makes in its own steps. -/
def own (C : Sign.Caps) : ℕ := 66 * C.tries + 6
/-- A valid signature at a point that no locked attempt picked gives a key-only forgery. -/
def Ending : Prop := 0.035 ≤ filterRate → ∀ (C : Sign.Caps) (E : Proof.Sign.Engine) B (v : Gains), C.bits = 400 →
  (∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) → v.Bounds Sign.Call.isOra ((drop C).run B) →
  (Sign.Blind.plain C E fun A => Stock.key.map (_root_.Common.image A)).chance ((drop C).run B) ≤
    LastMessage.unseen * (√(World.rom.nma65 true ((toForger C E).run ((drop C).run B)) + v.freshE 1 (own C) C.tries Sign.eCell) +
      v.freshX 1 (own C) C.tries Sign.eCell) ^ 2 +
      (max 0 (v.search 1 (Sign.own C) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))
end Graupel.OneMore
