import Refine.Graupel.Statement.Corollaries
import Refine.Graupel.Statement.Release
import Refine.Graupel.Statement.KmacGame
/-! # The term on the PRF, at KMACXOF256

The problem is kmacPrf of Statement/KmacGame: KMACXOF256 under independent keys, or a random function, on L bytes a call.
The reader is Uniform of specs/graupel.md, section 2, or it takes plain bytes for keys, openers and noise, and it reads no
byte past place 2 ^ 23. The problem draws 16,384 keys, and by reading the reductions name the 8,256 pairs i ≤ j of 128
parties. The claims are for the PRF standardPrf, which is the crate's own (Computes in Statement/Hash), and for L of 2 ^ 23
or more. The crate's inputs reach KMACXOF256 as distinct strings, so the step costs the sampler's distance alone. The claims
are for classical adversaries. The reduction asks for L bytes at each call, so for up to 2 ^ 37 (M + 2) bytes at
L = 2 ^ 23, and no claim counts this work or takes the step to one key. -/
noncomputable section
namespace Refine.Graupel.Kmac
open Finset Common Common.Threshold _root_.Graupel MeasureTheory
open Refine.Graupel.Hash (parts prfInput prfAnswer standardPrf)
/-- A program on the model's PRF, on the crate's strings. -/
def teller (L : ℕ) (B : Prog PrfCall PrfCall.Ans Bool) : Prog Strings (fun _ => Fin L → Fin 256) Bool :=
  B.via fun c => (fun v => prfAnswer c.2 (ext v)) <$> call (c.1, ascii (prfInput c.2).1, parts (prfInput c.2).2)
/-- For each program with n calls the step costs n 2 ^ (-373). So it serves each claim whose term is an advantage in the
game prf F. The claims on resharing and on tokens name other games. -/
def Step : Prop := ∀ (E : Evaluator) (F : Primitives E) B n L, F.prf = standardPrf → 2 ^ 23 ≤ L → Asks B n →
  advantage (prf F) B ≤ advantage (kmacPrf L) (teller L B) + n * (1 / 2 ^ 373) ∧ Asks (teller L B) n
/-- A bound with this term, for each deployment on the crate's PRF. chance is the chance of a forgery at each table, reduction
is the model's reduction to the PRF, and below and core are the terms on lattices and on the key. -/
def Holds (chance : (D : Deployment) → Finset Party → D.Attacker → Table' → ℝ)
    (reduction : (D : Deployment) → Finset Party → Adversary D.F D.T D.N → Prog PrfCall PrfCall.Ans Bool)
    (below core : (D : Deployment) → Finset Party → Adversary D.F D.T D.N → ℝ) : Prop :=
  ∀ (D : Deployment) L C ε (A : D.Attacker) (qH M : ℕ), D.F.prf = standardPrf → 2 ^ 23 ≤ L → #C < D.T → 0 ≤ ε → D.E.Correct ε →
  (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) → let B := D.relay A; let R := teller L (reduction D C B)
  Asks R (2 ^ 14 * (M + 2)) ∧ ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, chance D C A O ≤ g O) ∧ ∫ O, g O ∂tables ≤
    bound (calls qH M) ε (advantage (kmacPrf L) R + (2 ^ 14 * (M + 2) : ℕ) * (1 / 2 ^ 373) + advCollision D.F D.T D.N C B)
      (below D C B) (core D C B)
/-- The three classical bounds on the crate's calls that end in key-only forgery and the generator. -/
def Joined : Prop :=
  Holds (·.forgeAt .opened) (fun D C B => (toPrf D.F D.T D.N .opened C).run B ()) (fun D C B => advOpening D.F D.T D.N C B +
    advCircular D.F D.T D.N C B + advGenerator D.F D.T D.N C B + advLock D.F D.T D.N C B) (fun D C => advForgery D.F D.T D.N C) ∧
  Holds (·.forgeAt .answered) (fun D C B => (toPrf D.F D.T D.N .answered C).run B ()) (fun D C => LastMessage.machinery D.F D.T D.N C)
    (fun D C B => 2 ^ (1.21 : ℝ) * LastMessage.advForgery D.F D.T D.N C B) ∧
  Holds (·.forgeReleasedAt) (fun D C B => (Release.toPrf D.F D.T D.N C).run B ()) (fun D C => Release.machinery D.F D.T D.N C)
    fun D C B => 2 ^ (1.21 : ℝ) * Release.advForgery D.F D.T D.N C B
/-- Each bound of the form UnforgeableWith or AtReleaseWith, such as those of Corollaries and FromStandardAtRelease. -/
def JoinedWith : Prop := ∀ x y,
  (UnforgeableWith x y → ∀ moment, Holds (·.forgeAt moment) (fun D C B => (toPrf D.F D.T D.N moment C).run B ())
    (fun D C B => staying D.F D.T D.N C B moment + x ((telling D.F D.T D.N C moment).run B ()))
    fun D C B => factor moment * y ((forging D.F D.T D.N C moment).run B)) ∧
  (AtReleaseWith x y → Holds (·.forgeReleasedAt) (fun D C B => (Release.toPrf D.F D.T D.N C).run B ())
    (fun D C B => Release.advOpening D.F D.T D.N C B + Release.advCircular D.F D.T D.N C B +
      x ((Release.Solver.generator D.F D.T D.N C).run B ()) + Release.advLock D.F D.T D.N C B)
    fun D C B => 2 ^ (1.21 : ℝ) * y ((Release.Solver.forger D.F D.T D.N C).run B))
/-- The premises of Holds are met at the error 2 ^ (-130.91) by a forger that wins. The left side of Step can be near 1, by
one call and a search over all keys. Step fails without its premise on L. -/
def Controls : Prop :=
  (∃ (D : Deployment) (A : D.Attacker), D.F.prf = standardPrf ∧ 0 < D.T ∧ D.E.Correct (2 ^ (-130.91 : ℝ)) ∧
    (∀ v, (A v).Calls Move.isOracle 4 ∧ (A v).Calls (!Move.isOracle ·) 4) ∧ ∀ O, D.forgeReleasedAt ∅ A O = 1) ∧
  (∀ (E : Evaluator) (F : Primitives E), ∃ B, Asks B 1 ∧ 1 - 256 ^ 32 / 256 ^ 48 ≤ advantage (prf F) B) ∧
  ¬ ∀ (E : Evaluator) (F : Primitives E) B (n L : ℕ), F.prf = standardPrf → Asks B n →
    advantage (prf F) B ≤ advantage (kmacPrf L) (teller L B) + n * (1 / 2 ^ 373)
end Refine.Graupel.Kmac
