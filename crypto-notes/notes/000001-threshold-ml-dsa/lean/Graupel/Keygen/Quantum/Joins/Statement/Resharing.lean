import Graupel.Keygen.Quantum.Joins.Statement.Forms
import Graupel.Keygen.Joins.Statement.Resharing
/-! # Graupel with no dealer, across resharing, against quantum adversaries

This is the claim of Graupel.Keygen.Joins.Statement.Resharing, with its variant of the protocol (second ML-KEM keys for resharing), its counts,
terms and limits, but for calls in superposition, which here include the oracle for the weights of resharing. One point of the game differs. That
game draws the ML-KEM keys at the first move of the later game, and this one at the first move that is no call of an oracle. The claim Steps goes
from this later game to the game across resharing after the ideal key generation, and no claim ties the two games of all rounds.

The last sentence of Theorem 2 and section 7 of proofs/graupel-quantum.md speak of resharing as specified, which this variant is not. Here clash
and the terms of the links are paid for each session, under the power and both roots. The sizes at zero advantages are those of Forms, and not
the classical figures of the file above. IND-CCA at 2 ^ (-126), the price 4 d q / 2 ^ 256 of a search for coins, on the 2 ^ 40 capsules of 256 honest places gives 2 ^ (-85.6), and 2 ^ (-75.6) at
2 ^ 10 sessions, up to 2 ^ 64 calls in 2 ^ 64 layers (computed). Beside t - 1 corrupt members one refused command to reshare makes the key count
as lost, and no forgery counts after it. No witness signs or moves the key. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Threshold _root_.Graupel.Keygen.Joins
section
variable {O O' D α : Type} {RO : O → Type} {RO' : O' → Type}
/-- The later game draws its first state from μ at its first move that is not marked. It answers a marked move on no state of its own. -/
def readied (F : Later O RO D α) (μ : PMF F.S) : Later O RO D α := let G := F.drawn μ
  { G with answer x s := if F.isOracle x then (fun r => (r.1, s)) <$> F.answer x F.init else G.answer x s }
/-- The same call before another later game, where e names its moves. -/
def recast {F : Later O RO D α} {G : Later O' RO' D α} (e : (x : F.Q) → Prog (Keygen.Joins.Ideal.Call G) (Keygen.Joins.Ideal.Call.Ans G) (F.R x)) :
    (x : Keygen.Joins.Ideal.Call F) → Prog (Keygen.Joins.Ideal.Call G) (Keygen.Joins.Ideal.Call.Ans G) x.Ans
  | .later x => e x | .oracle z => .ask (.oracle z) .ret | .choose c => .ask (.choose c) .ret | .name d => .ask (.name d) .ret
  | .store i => .ask (.store i) .ret
end
namespace Moving
open Reshare Reshare.Joins
open Reshare.Strong (Win pointGoal Generated.course Generated.onReal)
open IdealKeygen (Correct)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (Λ : Links.Tools) (c : Count) {α : Type}
  (win : Win E L kem α) (out : α → α)
/-- **Signing and resharing as a later game**, and its oracle for weights. -/
def game : Later Reshare.Oracles Reshare.Oracles.Ans Λ.Hist α := readied (moving F C Λ c win out) ((keys L kem).map (Board.first F C))
abbrev weights : Routing Reshare.Oracles Reshare.Oracles.Ans := .beside fun z => Reshare.Oracles.dist (.inr z)
/-- The calls before the later game of Reshare.Joins, and before this game with its oracle for weights as an oracle of the game. -/
def back := recast (F := (game F C Λ c win out).over weights) (G := Reshare.Joins.later F C Λ c win out) fun x => .ask (.later x) .ret
def forth := recast (F := (game F C Λ c win out).over weights) (G := game F C Λ c win out) fun x => .ask (.later x) .ret
variable {F C Λ c win out} (B : Keygen.Joins.Ideal.Adversary ((game F C Λ c win out).over weights))
/-- The adversary in the game after the ideal key generation. -/
def lowered : Reshare.Given (rehashed F) → Reshare.Joins.Moves F α := staged fun t => (B t).via (back F C Λ c win out)
/-- The chance that a solver finds a collision of the two hashes, as in Reshare.Joins.clash. Its game calls the oracle for weights. -/
def clash : ℝ := Common.collision (.random Reshare.Oracles.dist)
  (fun y => pure (Sum.elim Λ.hash (fun x : Digest × ByParty Values => F.hash (.inr (.handle x.1 x.2))) y)) <|
  (fun r => match r.2.1, r.2.2 with
    | .storing _ d _, .inr b => (.inl (Channels.lastInput Λ.hash d.origin.1 d.origin.2),
        .inr ((b.made.find? fun x => F.hash (.inr (.handle x.1 x.2)) = Λ.digest d.origin).getD (0, fun _ => none)))
    | _, _ => (.inr (0, fun _ => none), .inr (0, fun _ => none))) <$>
  Keygen.Joins.Ideal.play (L.t 0) (L.n 0) (bad C 0) (game F C Λ c win out) (fun z => call (Sum.inl z)) seeds
    fun t => (B t).via (forth F C Λ c win out)
variable (F C c win out)
/-- The game meets the premise of Carries, and the step to the game after the ideal key generation holds for every program. -/
def Step : Prop := ∀ Λ, Answers (game F C Λ c win out) weights ∧ ∀ B : Keygen.Joins.Ideal.Adversary ((game F C Λ c win out).over weights),
  Keygen.Joins.Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B ≤ clash B + (Generated.course (rehashed F) C c.ideal.test).success win (lowered B)
/-- After all rounds of key generation on real messages, the chance of a win lies under the terms of key generation around clash and b. -/
def Secure (b : (Reshare.Given (rehashed F) → Reshare.Joins.Moves F α) → ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ R (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) loads,
  Within J loads (game F C J.late c win out) weights fun B q d h M => clash B + b (lowered B) q d h M
/-- **The step, for plain forgery and for lists by points.** -/
def Steps : Prop := Reshare.Joins.Always fun c _ _ _ F C => Step F C c plainGoal id ∧ ∀ n, Step F C c pointGoal (Keygen.Joins.first n)
/-- **Unforgeability across resharing, plain and by points**, for each choice of the terms on the generator, the key and ML-KEM. -/
def Unforgeable : Prop := Reshare.Joins.Always fun c E _ _ F C => ∀ x ∈ generatorTerms, ∀ y ∈ Graupel.keyTerms, ∀ z ∈ kemTerms C, ∀ ε : ℝ,
  0 ≤ ε → Correct E ε → Fits C → let F' := rehashed F
  Secure F C c plainGoal id (fun A q d h M => quantumBound (d * q + calls (q + h) M) ε
    (Reshare.Joins.links F (z (AfterKeygen.kemCaller F' C A)) ((AfterKeygen.toCollision F' C).run A ()) fun level =>
      (Reshare.toPrf F' C level).run (AfterKeygen.caller F' C A) ())
    (AfterKeygen.Solver.staying F' C A + x ((AfterKeygen.Solver.generator F' C).run A ()))
    (2 ^ (1.21 : ℝ) * y ((AfterKeygen.Solver.forger F' C).run A))) ∧
  ∀ n, Secure F C c pointGoal (Keygen.Joins.first n) fun A q d h M => let S := Generated.onReal F' C n
    S.terms A x y (Reshare.Joins.links F (z ((S.capsules C).run A)) (S.collision.run A ()) fun level => (S.prf C level).run A ())
      (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
end Moving
end Graupel.Keygen.Quantum.Joins
