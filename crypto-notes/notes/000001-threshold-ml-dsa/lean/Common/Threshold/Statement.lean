import Common.Threshold
import Common.Hardness
/-! # What is proved about the game itself

* The notions form a hierarchy: a scheme that meets a higher level meets each lower one (at release, from level 4 to
  level 3 this is proved only for a scheme with no tokens), counting at release says more
  than counting at approval, counting per mark says more still, and the strong form says most.
* Witnesses show that the notions can be met and can fail (`Threshold/Witness`). -/
noncomputable section
namespace Common.Threshold
open Classical Finset

/-- A scheme whose requests echo no token. -/
def Scheme.NoTokens {τ O RO} (S : Scheme τ O RO) : Prop := ∀ aux c, S.echo aux c = none

/-- A win at a lower level is a win at a higher one, for each way of counting, when no committee bears `T` corrupt
parties. At release, where the levels read the exact sets of Bellare, Tessaro and Zhu, the step between levels 3 and 4 is proved only for
a scheme whose requests echo no token. Counting at release wins whenever counting at approval does, counting per mark whenever counting at release does,
and the strong form whenever counting per mark does. -/
def Hierarchy : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (E : Env O RO)
  (C : Finset τ.Id) (A : Adversary S (Forgery τ)) (K : Marking S), (∀ c B, M.tolerates c B → #B < c.T) →
  (∀ l l', l ≤ l' → M.adv E C (M.unapproved l) A ≤ M.adv E C (M.unapproved l') A) ∧
  (∀ l l', l ≤ l' → (l = 3 → l' = 4 → S.NoTokens) →
    M.adv E C (M.unanswered l) A ≤ M.adv E C (M.unanswered l') A ∧
    M.adv E C (M.unreleased l) A ≤ M.adv E C (M.unreleased l') A) ∧
  ∀ l, M.adv E C (M.unapproved l) A ≤ M.adv E C (M.unanswered l) A ∧
    M.adv E C (M.unanswered l) A ≤ M.adv E C (M.unreleased l) A ∧
    M.adv E C (M.unreleased l) A ≤ M.adv E C (M.strong K l) ((fun f => (f, f.sig)) <$> A ·)
end Common.Threshold
