import Common.Threshold
/-! # From level 4 to level 3 in a scheme with tokens

`Hierarchy` has this step at release only for schemes with no tokens, and `Steps.FourWithoutThree` shows a play with tokens
in which it fails. It holds under one rule: a party releases only for requests that echo its own token, or none for it
(Zhu, 2025, 8.1 and 8.3; Lemma 4 of proofs/levels.md). -/
noncomputable section
namespace Common.Threshold
open Classical Finset

/-- If at the end of each path of the play each party has released only for requests that echo a token which it issued or
echo none for it, then a win at level 3 is a win at level 4, at release and per mark. -/
def TokensTested : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (E : Env O RO)
  (C : Finset τ.Id) (A : Adversary S (Forgery τ)),
  Leaves (fun x => ∀ c r, x.2.log.Answered c r → x.2.log.Echoed c r) (M.play C A) →
  M.adv E C (M.unanswered 3) A ≤ M.adv E C (M.unanswered 4) A ∧ M.adv E C (M.unreleased 3) A ≤ M.adv E C (M.unreleased 4) A
end Common.Threshold
