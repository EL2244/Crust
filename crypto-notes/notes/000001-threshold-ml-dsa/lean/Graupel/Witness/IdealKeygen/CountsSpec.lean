import Graupel.Statement.IdealKeygen.Written
import Graupel.Witness.IdealKeygen.Spec
/-! # Graupel after the ideal key generation: the further games can be played and won

The forger with unbounded time of Witness.RunSpec wins each further game after a fixed choice and a fixed change, and it reads
the public key alone. At the first online round with the real PRF, an opening excuses its message. Control.MetBlind
gives an evaluator inside the premises of Tied and Written that runs the circuit. No control plays an honest run in the game
with random functions, so none shows that an opening or an answer excuses a message there, or that its three counts differ.
Written.Ties places the games with the real PRF under that game, on uniform seeds. No claim shows that an honest run gives a
signature, or that the premise on the seed of the table is needed. -/
noncomputable section
namespace Graupel.IdealKeygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (breaker requested Honestly)
/-- At the first online round, the forger wins exactly if the keys pass the test on errors. -/
def OpenedWon : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) c d msg, #C < T →
  Opened.forge F T N C (fun y => after F T N c d (breaker F T N y.1.pk msg)) = passes c d
/-- Let all blocks pass. The honest parties run up to the first online round. The forger's signature does not count once all
signers have opened, and it counts if one has not. -/
def OpenedCounts : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ c d,
  let A (l : Finset Party) : Adversary F T N := fun y => after F T N c d do
    let _ ← requested F T N y.1.pk t I msg l.toList; breaker F T N y.1.pk msg
  Opened.forge F T N C (A t.signers) = 0 ∧ ∀ j ∈ t.signers, Opened.forge F T N C (A (t.signers.erase j)) = passes c d
/-- For each law of the seed and each test, the forger wins on tied seeds outside a chance of 2 ^ (-993). -/
def TiedWon : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) seeds test centre msg, #C < T → ∃ c d, c.centre = centre ∧
  1 - 2 ^ (-993 : ℝ) ≤ forgeTied seeds F T N C test fun y => after F T N c d (breaker F T N y.1.pk msg)
/-- For each coin and each count, it wins the game with random functions outside the same chance. -/
def WrittenWon : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) Ω (coin : Written.Coin Ω) count centre msg, #C < T →
  ∃ c d, c.centre = centre ∧ 1 - 2 ^ (-993 : ℝ) ≤ Written.forge coin F T N C count fun y => after F T N c d (breaker F T N y.2.1.pk msg)
/-- Some evaluator passes every block, does not read the seed and meets the premise. It is no program: it finds keys by search. -/
def EveryBlind : Prop := ∃ E : Evaluator, (∀ b, E.passes b) ∧ Blind E ∧ Correct E (2 ^ (-990 : ℝ))
def OtherCounts : Prop := OpenedWon ∧ OpenedCounts ∧ TiedWon ∧ WrittenWon ∧ EveryBlind
end Graupel.IdealKeygen.Control
