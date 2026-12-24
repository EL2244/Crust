import EarnedProperties.Statement
import EarnedProperties.Proof.FallsTop
import EarnedProperties.Proof.SetsTop
import EarnedProperties.Proof.CountsTop
/-! # The top theorems on falls, copies and the ledger -/
namespace EarnedProperties.Main
/-- Which parties stay outside the fallen ones. -/
theorem rationed : Fixed.Rationed ∧ Sets.Rationed := ⟨Fixed.rationed, Sets.rationed⟩
/-- The union over parties, for one signer set. -/
theorem toStatic : Fixed.ToStatic := Fixed.toStatic_holds
/-- The union over sets, for any signer set. -/
theorem toStaticAny : Sets.ToStatic := Sets.toStatic_holds
/-- Theorem A1 in kind 1. -/
theorem guess : Fixed.Guess := Fixed.guess
/-- Theorem A1 (a) in kind 2. -/
theorem guessAny : Sets.Guess := Sets.guess
/-- The bound for one signer set, with a key check and with none. -/
theorem unforgeable : Fixed.Unforgeable ∧ Fixed.NoCheck := ⟨Fixed.unforgeable, Fixed.noCheck⟩
/-- The bound for any signer set, with a key check and with none. -/
theorem unforgeableAny : Sets.Unforgeable ∧ Sets.NoCheck := ⟨Sets.unforgeable, Sets.noCheck⟩
/-- The bound in numbers for any signer set. -/
theorem figures : Sets.Figures := Sets.figures
/-- Lemma C1. -/
theorem copies : CountFixed ∧ CountAny := ⟨countFixed, countAny⟩
/-- The trace of the charges. -/
theorem charges : Charges := EarnedProperties.charges
/-- Proposition 5 (b) of proofs/rime-earned.md. -/
theorem notWorth : NotWorth := EarnedProperties.notWorth
/-- Proposition 5 (b) in the games under two counts. -/
theorem inRuns : InRuns := EarnedProperties.inRuns
/-- Proposition 5 (b) in numbers. -/
theorem atLength : AtLength := EarnedProperties.atLength
end EarnedProperties.Main
