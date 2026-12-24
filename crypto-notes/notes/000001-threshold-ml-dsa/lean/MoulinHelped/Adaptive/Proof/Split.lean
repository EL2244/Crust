import MoulinHelped.Adaptive.Proof.SplitBack
import MoulinHelped.Adaptive.Proof.SplitBaseGrown
import MoulinHelped.Adaptive.Proof.SplitBaseMirror
import MoulinHelped.Adaptive.Proof.SplitBlind
import MoulinHelped.Adaptive.Proof.SplitDraw
import MoulinHelped.Adaptive.Proof.SplitFill
import MoulinHelped.Adaptive.Proof.SplitFree
import MoulinHelped.Adaptive.Proof.SplitLater
import MoulinHelped.Adaptive.Proof.SplitMember
import MoulinHelped.Adaptive.Proof.SplitMemberGuess
import MoulinHelped.Adaptive.Proof.SplitMix
import MoulinHelped.Adaptive.Proof.SplitNice
import MoulinHelped.Adaptive.Proof.SplitPass
import MoulinHelped.Adaptive.Proof.SplitRare
import MoulinHelped.Adaptive.Proof.SplitRareTop
import MoulinHelped.Adaptive.Proof.SplitToll
import MoulinHelped.Adaptive.Proof.SplitTop
import MoulinHelped.Adaptive.Proof.WrapBoth
/-! # A false share seldom passes the tag test -/
namespace MoulinHelped.Adaptive
open Rift
theorem Rift.mixes [Bad] : Mixes :=
  mixes_of (laters_of blinds' (draws' logs) visible logs grown) (frees_of blinds' visible logs grown) (passes_of logs) visible grown
/-- Shares of standing parties seldom disagree at any time of the game. -/
theorem splitsEver : SplitsEver := splitsEver_of wrapsBoth (fun _ _ => id) shows Rift.mirrors Rift.backs Rift.caps narrows fells fills
  Rift.tolls Rift.nices (wholes_of Rift.mixes lasts' guesses) (rates_of Rift.mixes rare)
theorem splits : Splits := Liar.splits_of_ever splitsEver
end MoulinHelped.Adaptive
