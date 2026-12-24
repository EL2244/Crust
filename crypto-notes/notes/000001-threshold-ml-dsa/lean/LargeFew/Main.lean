import LargeFew.Statement
import LargeFew.Proof.Ideal.Whole
import LargeFew.Proof.Use.Strong
import LargeFew.Proof.Use.Once
import LargeFew.Proof.Guess.Game
import LargeFew.Proof.Guess.Figures
import LargeFew.Proof.Wire.Join
import LargeFew.Proof.Wire.Coins
import LargeFew.Proof.Wire.Fresh
import LargeFew.Proof.Wire.Locks
import LargeFew.Proof.Wire.Rules
import LargeFew.Proof.Wire.Tie

/-! # Frazil for large groups with few signers: the theorems -/
namespace LargeFew.Main

theorem oneUse : OneUse := LargeFew.oneUse
theorem approved : Approved := LargeFew.approved
theorem unforgeable : Unforgeable := Ideal.unforgeable_of oneUse stepKeeps
theorem inNumbers : InNumbers := Ideal.inNumbers unforgeable
theorem forgerCalls : ForgerCalls := Ideal.forgerCalls
theorem toLattices : ToLattices := Ideal.toLattices inNumbers
theorem rarelyGuessed : RarelyGuessed := Guess.rarelyGuessed
theorem tail : Tail := Guess.tail
theorem figures : Figures := Guess.figures
theorem translates : Wire.Translates :=
  Wire.translates_of Wire.stepCoins Wire.stepFresh Wire.stepLocks Wire.partToss Wire.partSum Wire.partKits
theorem translatorCalls : Wire.TranslatorCalls := Wire.translatorCalls
theorem unforgeableOnMessages : Wire.UnforgeableOnMessages := Wire.unforgeableOnMessages translates unforgeable inNumbers
theorem latticesOnMessages : Wire.LatticesOnMessages := Wire.latticesOnMessages translates forgerCalls toLattices
theorem shows : Wire.Shows := Wire.shows
theorem ties : Wire.Ties := Wire.ties
theorem numbersShown : Wire.NumbersShown := Wire.numbersShown_of unforgeableOnMessages
theorem layerNumbers : Wire.LayerNumbers := Wire.layerNumbers

end LargeFew.Main
