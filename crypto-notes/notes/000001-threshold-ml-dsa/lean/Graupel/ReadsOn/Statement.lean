import Graupel.Statement.Corollaries
import Fips204.ReadsOn.Statement
/-! # Graupel where SampleInBall reads on

The bounds hold for every run that agrees with the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace Graupel.ReadsOn
open Common Finset _root_.ReadsOn

/-- The place of H among the game's oracles. -/
def hash : HashAt Oracle.dist :=
  ⟨(· matches .H _), fun | .H _, o => o | _, _ => 0, fun z e => by cases z <;> first | exact PMF.map_id _ | exact nomatch e⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- The run whose chance `forge` is. -/
abbrev run (moment : Moment) (C : Finset Party) (A : Adversary F T N) := (model F T N).game C (goal F T N moment) A
/-- The step, for qH oracle calls and M messages. An honest step calls H at most 1,792 times and the verifier 4 times. -/
def Step : Prop := ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (qH M : ℕ),
  Bounded F T N A qH M → _root_.ReadsOn.Within hash (run F T N moment C A) (forge F T N moment C A + (qH + 1792 * M + 4 : ℕ) / 2 ^ 425)
/-- The bound of `Graupel.FromLweAndLattices`. -/
def Lead : Prop := ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
    (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  _root_.ReadsOn.Within hash (run F T N moment C A) (bound (calls qH M) ε (advPrf F T N C A moment + advCollision F T N C A)
    (staying F T N C A moment + advLwe ((telling F T N C moment).run A ())) (factor moment * advLattices ((forging F T N C moment).run A)) +
    (qH + 1792 * M + 4 : ℕ) / 2 ^ 425)
open Classical Threshold in
/-- The same run as a game, which answers moves by `Model.answer`. -/
def game {E : Evaluator} (F : Primitives E) (T N : ℕ) (moment : Moment) (C : Finset Party) :
    Game (Given E) (Move.Reply (S := scheme F T N)) (Forgery types) := .on Oracle.dist
  ((fun d => ((d.1, fun i => if i ∈ C then some (d.2.1 i) else none), (⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ : Config (scheme F T N)))) <$>
    (scheme F T N).setup)
  (model F T N).answer fun a g => (fun b : Prop => decide b) <$> goal F T N moment a g
open Threshold in
/-- This game has the chance `forge`, and the bound of `Graupel.QuantumFromLweAndLattices` holds for each game that runs as it up to a short answer. -/
def Quantum : Prop := ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumAdversary F T N)
    (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  (game F T N moment C).chance A = forge F T N moment C A ∧
  WithinGames (game F T N moment C) hash Move.isOracle A
    (quantumBound (d * q + calls (q + h) M) ε (advPrf F T N C A moment + advCollision F T N C A)
      (staying F T N C A moment + advLwe ((telling F T N C moment).run A ())) (factor moment * advLattices ((forging F T N C moment).run A)) +
      (Gains.quantum q d h).search 1 (1792 * (M + 2)) (1 / 2 ^ 425))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ y o, o ∈ hash.short (.H y) ↔ o ∈ Fips204.LongBall.short
end Graupel.ReadsOn
