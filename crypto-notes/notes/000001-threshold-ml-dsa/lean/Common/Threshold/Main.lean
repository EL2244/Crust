import Common.Threshold.Proof.Hierarchy
import Common.Threshold.Proof.Guess
import Common.Threshold.Proof.Copies
import Common.Threshold.Proof.Adaptive
import Common.Threshold.Proof.Unanchored
import Common.Threshold.Proof.History
/-! # The theorems on the game itself -/
namespace Common.Threshold

/-- The notions form one hierarchy: by level, and from approval to release, to one mark, to the strong form. -/
theorem hierarchy : Hierarchy := Proof.hierarchy

/-- Adaptive from static corruption, under a trusted dealer and with no step that announces a key: an adversary that corrupts at most `n` machines wins no more
often than the reductions that guess the final corrupt set win together against static corruption. -/
theorem guessing : Guessing := Proof.guessing

/-- Level 1 from level 0, as in Theorem 3.1 of Bellare, Tessaro and Zhu: for one dealt committee that never moves its key,
a win at level 1 is at most the sum, over the guessed sets `D` that make `T - 1` corrupt parties, of wins at level 0. -/
theorem levelUp : LevelUp := Proof.levelUp

/-- One key to many: a static attack on independent copies of a scheme is at most the sum of the attacks on each copy, if
the set-up makes no oracle call and operators give each machine commands of its own copy alone. -/
theorem copies : Copies := Proof.copies

/-- Adaptive from static with no dealer and no ideal resource, for keys that a machine announced which is never corrupted. -/
theorem guessingSpared : GuessingSpared := Proof.guessingSpared

/-- A control: with no dealer and no restriction on keys, the guess of the corrupt set fails. -/
theorem guessing_needs_anchor : ¬ GuessingUnanchored := Unanchored.fails

/-- For one committee of `N` parties whose cards are indices, with no resharing and no ideal resource: adaptive level 0
against `f < T` corruptions, counted at approval or at release, from static level 0 against `f` corruptions by `N.choose f` terms, for keys that are dealt or
that a never-corrupted machine announced, and
adaptive level 1 from static level 0 against `T - 1` corruptions by `N.choose (T - 1)` terms, for keys that are dealt
or that a never-corrupted machine announced which never approves the message (counted at approval) or never releases for
it (counted at release). -/
theorem adaptiveOne : AdaptiveOne := Proof.adaptiveOne

/-- If the corrupt parties and the parties that announced the key number `T` or more, a win at level 1 has the anchor
that `adaptiveOne` asks for, outside mobile corruption. -/
theorem anchorOfEnough : AnchorOfEnough := Proof.anchorOfEnough

/-- A control: cards that are long-term public keys meet neither premise on cards of `adaptiveOne`. -/
theorem keyCardsFail : KeyCardsFail := Proof.keyCardsFail

/-- With a dealer and no step that announces a key, the restriction to anchored keys costs nothing. -/
theorem dealtAnchored : DealtAnchored := Proof.dealtAnchored

/-- The reduction that guesses a set makes the adversary's oracle calls and those of the steps that it runs, and no more. -/
theorem guessCost : GuessCost := Proof.guessCost

/-- Under static corruption, machines that never erase lose nothing. -/
theorem keepingStatic : KeepingStatic := Proof.keepingStatic

/-- For one committee whose cards are indices, with no resharing and no ideal resource, level 1 against adaptive corruption
that shows the whole history follows from static level 0 against `T - 1` corruptions by `N.choose (T - 1)` terms, for
keys that are dealt or that a never-corrupted machine announced which never approves the message (counted at approval)
or never releases for it (counted at release). -/
theorem adaptiveHistory : AdaptiveHistory := Proof.adaptiveHistory

end Common.Threshold
