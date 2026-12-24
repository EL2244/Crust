import Refine.Graupel.Statement.Unforgeable
import Graupel.Statement.StandardSolvers
/-! # The bounds with two terms replaced, on the crate's calls

Graupel.Statement.Corollaries puts other problems in place of key-only forgery and of the generator. Each such classical
bound holds for an adversary against parties that run the crate's calls, with the solvers run on the relayed adversary.

The limits are those of Statement/Unforgeable. The oracles are a table drawn at random, and the premise Correct is on a
circuit that is not translated. Five terms stay: the PRF, the hash, ring-LWE under the opening key, circular security
and the lock's problem. The error ε stays too, so no bound is below it (about
2 ^ -130.9 for an evaluator that runs the transcribed circuit with exact products). At the last message the factor 2 ^ 1.21 falls
on the whole term that replaces key-only forgery, so on MLWE as well. SelfTargetMSIS is the form with two calls of the
hash. The LWE modulo 769 has dimension 767 and noise
from a ramp on 16 values, and the count of samples is part of that assumption.

Each solver runs the relayed adversary once, and with it the deployment's store, file, hash, PRF and evaluator and the
decoding of messages. Counts bounds the calls of the new solvers. No claim bounds their time. -/
noncomputable section
namespace Refine.Graupel
open Common Common.Threshold _root_.Graupel Finset MeasureTheory

/-- The form of Unforgeable, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (D : Deployment) (moment : Moment) (C : Finset Party) (ε : ℝ) (A : D.Attacker) (qH M : ℕ),
  #C < D.T → 0 ≤ ε → D.E.Correct ε → (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  let B := D.relay A
  ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, D.forgeAt moment C A O ≤ g O) ∧ ∫ O, g O ∂tables ≤
    bound (calls qH M) ε (advPrf D.F D.T D.N C B moment + advCollision D.F D.T D.N C B)
      (staying D.F D.T D.N C B moment + x ((telling D.F D.T D.N C moment).run B ()))
      (factor moment * y ((forging D.F D.T D.N C moment).run B))
/-- The forger against chosen-message security of the stock scheme. It asks for 2 ^ 38 signatures on random messages that
begin with pre, finds t₀ with S, and runs the key-only forger B. S is any correct solver of six systems of 2 ^ 47 linear
inequalities in 256 unknowns, and its time is not counted. -/
abbrev stockForger (pre : Bytes) (S : LowBits.Solver) (B : Ladder.KeyOnly .rom) : LowBits.Forger .rom (Bytes × Sig) :=
  LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B)
/-- Its chance, and 2 ^ -199 for failing to find t₀ or forging on a probed message. The stock scheme is ML-DSA-65 on ideal draws (A uniform and apart
from H, ideal masks and secrets) at its internal interface, where each string M' counts as a message. Its signer gives
up after L passes. -/
def advStock (L : ℕ) (pre : Bytes) (S : LowBits.Solver) (B : Ladder.KeyOnly .rom) : ℝ :=
  World.rom.euf65 false L (stockForger pre S B) + 1 / 2 ^ 199
/-- Each bound of this form on the model holds on the crate's calls. So MLWE and SelfTargetMSIS, or the stock scheme with
814 ≤ L ≤ 2 ^ 64, may stand for the forger's chance, and LWE modulo 769 for the generator, alone or together. -/
def Corollaries : Prop := (∀ x y, _root_.Graupel.UnforgeableWith x y → UnforgeableWith x y) ∧
  UnforgeableWith (advantage generator) advLattices ∧ UnforgeableWith advLwe (World.rom.nma65 true) ∧
  UnforgeableWith advLwe advLattices ∧ ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 →
    UnforgeableWith (advantage generator) (advStock L pre S) ∧ UnforgeableWith advLwe (advStock L pre S)
/-- The calls of the solvers on the relayed adversary: hashes for MLWE and SelfTargetMSIS, samples for each solver of LWE,
and hashes and signing requests for the forger against the stock scheme. They are the programs that the bounds name, by
Hop.Composes and Standard.Layers. -/
def Counts : Prop := ∀ (D : Deployment) (moment : Moment) (C : Finset Party) (A : D.Attacker) (qH M : ℕ),
  (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  let B := D.relay A; let forger := forging D.F D.T D.N C moment; let n := qH + 2 ^ 23 * (M + 2)
  (∀ k, Asks ((forger.comp Standard.toMlwe).run B k) n ∧ Asks ((forger.comp Standard.toStmsis).run B k) n) ∧
  (∀ r, Asks (((telling D.F D.T D.N C moment).comp (Standard.toLwe r)).run B ()) (2 ^ 75)) ∧
  ∀ pre S k, Law.Calls Sum.isLeft (stockForger pre S (forger.run B) k) (n + 2 ^ 38) ∧
    Law.Calls Sum.isRight (stockForger pre S (forger.run B) k) (2 ^ 38)
end Refine.Graupel
