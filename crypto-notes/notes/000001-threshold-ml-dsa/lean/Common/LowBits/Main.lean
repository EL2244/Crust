import Common.Regularity.Main
import Common.LowBits.Proof.Divisor
import Common.LowBits.Proof.Ratio
import Common.LowBits.Proof.Cone
import Common.LowBits.Proof.Count
import Common.LowBits.Proof.Attempt
import Common.LowBits.Proof.Pinned
import Common.LowBits.Proof.Game
import Common.LowBits.Proof.GameHashes
import Common.LowBits.Proof.Typical
import Common.LowBits.Proof.AnyKeys
import Common.LowBits.Proof.Keys
import Common.LowBits.Proof.BallMoment
import Common.LowBits.Proof.Signs
import Common.LowBits.Witness.Typical
import Common.LowBits.Witness.Solver
/-! # The claims on the low part of the public vector -/
namespace Common.LowBits.Main
open Regularity.Main

theorem fits : AlwaysFits := alwaysFits sound
theorem cuts : AttemptCut := attemptCut pieces envY envF meanFine.1 noZeroDivisor ratio
theorem pins : Pinned := pinned cuts meanFine.1 coneBound
theorem signs : FixedChallenge := fixedChallenge pieces envY envF

theorem forFixedHash : ForFixedHash := LowBits.forFixedHash fits pins meanFine.1
theorem forRandomOracle : ForRandomOracle := LowBits.forRandomOracle fits pins meanFine
theorem forTypicalKeys : ForTypicalKeys := LowBits.forTypicalKeys fits pins
theorem forStockKeys : ForStockKeys := LowBits.forStockKeys fits pins mostKeysLight ballMoment ballZero signs
theorem rare : Rare := LowBits.rare mostKeysLight
theorem forAnyMatrix : ForAnyMatrix := LowBits.forAnyMatrix fits pins ballMoment ballZero signs
theorem forAnyKeys : ForAnyKeys := LowBits.forAnyKeys fits pins ballMoment ballZero signs
theorem keyOnly : KeyOnly := LowBits.keyOnly
theorem asks : Asks := LowBits.asks
theorem hashes : Hashes := LowBits.hashes
theorem keeps : Keeps := LowBits.keeps
theorem count : Count := LowBits.count
theorem total : Total := LowBits.total count
theorem solver : Nonempty Solver ∧ Witness.Demands := ⟨⟨someSolver⟩, Witness.demands⟩
theorem witnesses : Witness.TypicalKey ∧ Witness.Sharp := ⟨Witness.typicalKey signs, Witness.sharp cuts⟩
end Common.LowBits.Main
