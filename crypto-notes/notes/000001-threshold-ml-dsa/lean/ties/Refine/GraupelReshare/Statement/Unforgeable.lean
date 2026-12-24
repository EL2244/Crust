import Refine.GraupelReshare.Statement.Game
import Graupel.Statement.Resharing.LastMessage
import Graupel.Reshare.Statement.Corollaries
/-! # Unforgeability across resharing, on the calls of both crates

The classical bounds of Graupel.Reshare, for an adversary against the machines of Statement/Game. The reductions are
those of the model, run on the relayed adversary. The oracles are a table drawn at random, and each bound is on the mean
over tables, so it says nothing of one table, such as that of SHAKE. A dealer makes the first key, the committees are
fixed at the start, corruption is static, the set-up makes the ML-KEM keys of corrupt machines too, old shares are not
erased, and the game caps blocks, attempts and requests. Dealt shares carry the mark, the machines never mark a stored share, and it is their
caller's duty to refuse a line in which an ML-KEM key stands twice.

Fits counts corrupt machines of the dealer's committee at all 128 places, and asks for sizes at every number, also past
the last committee. The thresholds of later committees lie in the goal. Correct is on the evaluator that the engine
computes, whose circuit is not translated. An evaluator that passes no block meets it, so no rate of signing or of
resharing follows, and no witness moves the key between honest machines up to a signature. No bound is below the error
ε (about 2 ^ -130.9 for an evaluator that runs the transcribed circuit with exact products), and the term on failures of ML-KEM grows with the count of
capsules. The term on collisions is that of SHA3-512 only with one more step, on runs of resharing that end with the
table's hash as their handle, which Statement/Sha takes. The solvers run the deployment's store, file, hash, PRF and evaluator,
parse messages and draw 128 ML-KEM keys for each committee, in time that no claim bounds. -/
noncomputable section
namespace Refine.GraupelReshare
open Common Common.Threshold _root_.Graupel Graupel.Reshare MeasureTheory

/-- The model's bound at each moment, for an adversary B on the model's game. -/
def boundAt {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ) (qH M : ℕ)
    (B : Reshare.Adversary F) : Moment → ℝ
  | .opened => bound (calls qH M) ε (outer F C .opened B) (Reshare.machinery F C B) (Reshare.core F C B)
  | .answered => bound (calls qH M) ε (outer F C .answered B) (Reshare.LastMessage.machinery F C B)
      (2 ^ (1.21 : ℝ) * Reshare.LastMessage.core F C B)
/-- The chance of a forgery lies below g, and the mean of g over tables keeps the bound. A message counts as signed when
its honest signers have opened their commitments, or when they have sent their last message, on an accepted attempt or
not. -/
def Unforgeable : Prop := ∀ (D : Deployment) (moment : Moment) (C : Finset (Seat D.L)) (ε : ℝ) (A : D.Attacker) (qH M : ℕ),
  Fits C → 0 ≤ ε → D.E.Correct ε → (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  ∃ g : Tables → ℝ, Integrable g tables ∧ (∀ W, D.forgeAt moment C A W ≤ g W) ∧
    ∫ W, g W ∂tables ≤ boundAt (kem := D.M.kem) D.F C ε qH M (D.relay A) moment
/-- The same with chosen-ciphertext security of ML-KEM, LWE modulo 769, MLWE and SelfTargetMSIS, where the relayed
adversary keeps the caps on capsules. The limits are those of Graupel/Statement/Resharing/FromCca: the cap that holds for all
adversaries loses 2 ^ 40 at 256 honest members, no rate is proved for ML-KEM-1024, and the bound is void from a spread of 2 ^ (-80) on. -/
def FromCcaAndLattices : Prop := ∀ (D : Deployment) (moment : Moment) (C : Finset (Seat D.L)) (ε : ℝ) (ρ : Rates D.M.kem)
  (cap : Seat D.L → ℕ) (A : D.Attacker) (qH M : ℕ), Fits C → 0 ≤ ε → D.E.Correct ε →
  (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  let B := D.relay A
  Keeps (kem := D.M.kem) D.F C moment B cap → ∃ g : Tables → ℝ, Integrable g tables ∧ (∀ W, D.forgeAt moment C A W ≤ g W) ∧
    ∫ W, g W ∂tables ≤ bound (calls qH M) ε (outerCca (kem := D.M.kem) D.F C moment B ρ cap)
      (Reshare.staying (kem := D.M.kem) D.F C B moment + advLwe ((Reshare.telling (kem := D.M.kem) D.F C moment).run B ()))
      (factor moment * advLattices ((Reshare.forging (kem := D.M.kem) D.F C moment).run B))
end Refine.GraupelReshare
