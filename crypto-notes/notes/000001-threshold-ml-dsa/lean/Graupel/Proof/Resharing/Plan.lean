import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.Resharing.Claim
open Graupel.Proof
/-! # Graupel across resharing: the games between the real game and the game on single attempts, and the hops -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)

/-- A nonce that an honest party draws differs from all earlier such nonces, and from the entries of the lists of nonces
that were hashed before. -/
def Novel (l : Trace E L) : Prop := l.runs.Pairwise fun new old => ∀ u, new = .inr u →
  old ≠ .inr u ∧ ∀ tid v k, old = .inl (.run tid v) → v k ≠ some u
/-- The verdict, which is also lost if the forged message has the μ of another message on which an honest party ran W1. -/
def strictly (P : Trace E L → Prop) (f : Forgery (types L kem.EK)) (g : Players F) : Prog Oracles Oracles.Ans Bool := do
  let b ← verdict F moment P f g
  let μ (m : Bytes) : Prog Oracles Oracles.Ans Bytes := digest (fun x => call (Sum.inl (Oracle.H x))) g.log.pub.1.pk m
  let own ← μ f.msg
  let others ← (g.log.events.filterMap fun
    | .step _ _ (.inl (.sign r)) (.inl (.openers ..)) _ => if r.msg = f.msg then none else some r.msg | _ => none).mapM μ
  pure (b && decide (own ∉ others))
def Both (l : Trace E L) : Prop := Apart F l ∧ Novel l
/-- The players over the stores at a stage, lost unless P holds. -/
def staged (stage : ℕ) (P : Trace E L → Prop) : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  (players F C (verdict F moment P)).comp (named F C stage sound)
/-- The last game above the simulation. -/
def ideal : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  (players F C (strictly F moment (Both F))).comp (named F C 3 sound)

/-- One statement for all stores and all their callers. -/
def Stores (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (_ : Prims E L kem.CT) (_ : Finset (Seat L)),
    (Issued L kem → Prog (StoreCall L kem.CT) StoreCall.Ans Bool) → Prop) : Prop := ∀ E L kem F C B, p E L kem F C B
/-- One statement for all evaluators, primitives, lines and adversaries. -/
def Always (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (_ : Finset (Seat L)) (_ : Moment),
    Adversary F → Prop) : Prop := ∀ E L kem F C moment A, Fits C → p E L kem F C moment A

/-- The game as players over the real stores, collisions of the hash, repeated strings of runs, and the
numbers at the ends of keys. -/
def Layered : Prop := Always fun _ _ _ F C moment A => forge F moment C A ≤ collision F ((toCollision F C).run A ()) +
  1 / 2 ^ 321 + Game.chance (real F C fitting) (caller F C moment A)
/-- The keys of the set-up and the coin keys of new shares are uniform and independent. -/
def Lasting : Prop := Stores fun _ _ _ F C B =>
  Game.chance (real F C fitting) B ≤ (prfs F true).chance ((toPrf F C 1).run B) ∧
  (prfs F false).chance ((toPrf F C 1).run B) ≤ (prfs F true).chance ((toPrf F C 2).run B)
/-- The coins of capsules are fresh, and the secrets of capsules are uniform keys. -/
def Capsules : Prop := Stores fun _ L kem F C B =>
  (prfs F false).chance ((toPrf F C 2).run B) ≤ (kems L kem true).chance ((toKem F C).run B) ∧
  (kems L kem false).chance ((toKem F C).run B) ≤ (prfs F true).chance ((toPrf F C 4).run B)
/-- The pair keys of runs are uniform and independent, but for the two ends of one pair, and so are stored keys. -/
def Derived : Prop := Stores fun _ _ _ F C B =>
  (prfs F false).chance ((toPrf F C 4).run B) ≤ (prfs F true).chance ((toPrf F C 5).run B) ∧
  (prfs F false).chance ((toPrf F C 5).run B) ≤ (prfs F true).chance ((toPrf F C 6).run B) ∧
  (prfs F false).chance ((toPrf F C 6).run B) ≤ Game.chance (named F C 0 sound) B
/-- A tag that was not sent passes by chance alone. -/
def Tagged : Prop := Stores fun _ _ _ F C B => ∀ n : ℕ, (∀ x, Law.Calls (·.2 matches .test ..) (B x) n) →
  Game.chance (named F C 0 sound) B ≤ Game.chance (named F C 1 sound) B + n / 2 ^ 256
/-- A step tests at most 256 tags. -/
def Tests : Prop := Always fun _ _ _ F C moment A => ∀ M : ℕ, Sends Move.isOracle A M →
  ∀ x, Law.Calls (·.2 matches .test ..) (caller F C moment A x) (256 * (M + 2))
/-- Repeated strings, and nonces that were seen before. -/
def Fresh : Prop := Always fun _ _ _ F C moment A =>
  (staged F C moment 1 (Apart F)).chance A ≤ (staged F C moment 2 (Apart F)).chance A + 1 / 2 ^ 255 ∧
  (staged F C moment 2 (Apart F)).chance A ≤ (staged F C moment 2 (Both F)).chance A + 1 / 2 ^ 440
/-- The names of keys and their places match one to one. -/
def Placed : Prop := Always fun _ _ _ F C moment A =>
  (staged F C moment 2 (Both F)).chance A ≤ (staged F C moment 3 (Both F)).chance A
/-- Two messages with one μ. -/
def Mus : Prop := Always fun _ _ _ F C moment A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (staged F C moment 3 (Both F)).chance A ≤ (ideal F C moment).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
/-- The simulation. -/
def Mirrors : Prop := Always fun _ _ _ F C _ A =>
  (ideal F C .opened).chance A ≤ (wideGame F C).chance ((toWide F C).run A) + 2 ^ (-1248 : ℝ)
/-- The adversary's limits pass through the layer. -/
def Through : Prop := Always fun _ _ _ F C _ A => ∀ (v : Gains) x e (M : ℕ), v.Bounds Move.isOracle A →
  Commit.Parts Move.isOracle A x e → Sends Move.isOracle A M → Sign.Positive v → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  Wide.Limits caps ((toWide F C).run A) (v.under (max · 1) (2 ^ 15 * (M + 2)))
    (fun k n => x (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (fun k n => e (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (113 * (M + 2))
def Ranged : Prop := ∀ (E : Evaluator) (L : Line) (C : Finset (Seat L)) ε, Fits C → 0 ≤ ε → E.Correct ε →
  Two.Up.Held.Ranges caps (rosters E C) (ε + 2 ^ (-194 : ℝ)) 4096
def Joined : Prop := Layered → Lasting → Capsules → Derived → Tagged → Tests → Fresh → Placed → Mus → Mirrors → Through → Ranged →
  Unforgeable ∧ QuantumUnforgeable
end Graupel.Reshare
