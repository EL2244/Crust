import Common.Threshold.Refused.Statement.Deaf
import Common.Threshold.Statement.VotesForge
/-! # Lists and votes of ordinary signatures when a refused command to reshare counts for nothing

Neither scheme moves a key, and each party answers a command to reshare with no reply. The bounds of ListUnforgeable,
ListUnforgeableRandom and VotesUnforgeable hold for the stricter win, at the adversary behind the sieve.

The forecast is always true, so it costs nothing. Nothing is left of the loss by commands: by Plain, at the end of each
play a key is protected exactly if it was born and the model bears the corrupt parties of its committee.

As written the sieve reads its log at each message, about M ^ 2 / 2 entries for M messages. Counters and a table of runs make
this one look-up beside the model's rule,
and the reductions below run the same test on a log of their own. It keeps each count of moves (Refused.counts).
The relay of voteModel asks that a run has started, and a refused command starts one, so its rule forbids more on the
shorter log. The votes on the relay are served by the swap of Statement/Deaf instead, with SwapPlain in the place of Plain.
The reduction for votes and the sieve evaluate the rule, so that claim has content for cheap rules alone. -/
noncomputable section
namespace Common.Threshold.Refused.Lists
open Classical Finset Function Common Common.Threshold.Witness
/-- **The list meets the stricter form of the highest level**, at each fixed oracle and in the random oracle model. -/
def ListUnforgeable : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig]
  (code : Statement N → Bytes) (C : Finset (Fin N)) (A : Adversary (list (Γ := Γ) code) (Forgery (ListTypes N Γ))),
  Injective code → (∀ pk m s, NoDraw (Γ.verify pk m s)) → let M := listModel (Γ := Γ) code
  ((list (Γ := Γ) code).NeverReshares none ∧ M.Foretold { no := none } C) ∧ FixedAndRandom fun E =>
    M.adv E C ((M.unanswered 4).heeded none) A ≤ ∑ j ∈ univ \ C, Γ.euf E (toEuf code C ((M.sieve { no := none } C).run A) j)
/-- **The votes meet the stricter form of level 1**, for each policy and each rule on steps that forbids no more on the
shorter log. -/
def VotesUnforgeable : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig]
  (code : Ballot N → Bytes) (π : Policy N Γ) (C : Finset (Fin N)) (A : Adversary (votes code π) (Forgery (VoteTypes N Γ))),
  Injective code → DetVerifier Γ → ∀ rule, (∀ w i run x, rule w i run x → rule (w.heeded none) i run x) →
  let M : Model (votes code π) := ruled rule
  ((votes code π).NeverReshares none ∧ M.Foretold { no := none } C) ∧ FixedAndRandom fun E =>
    M.adv E C ((M.unanswered 1).heeded none) A ≤ ∑ j ∈ univ \ C, Γ.euf E (votesToEuf M C ((M.sieve { no := none } C).run A) j)
/-- **The votes on the relay meet the stricter form of level 1**, at the adversary behind the swap. This is the model of
MldsaVotesMeet, whose goals on stalls and aborts are in Refused/Aborts. -/
def VotesOnRelay : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig]
  (code : Ballot N → Bytes) (π : Policy N Γ) (C : Finset (Fin N)) (A : Adversary (votes code π) (Forgery (VoteTypes N Γ))),
  Injective code → DetVerifier Γ → let M := voteModel code π
  M.Deaf ∧ FixedAndRandom fun E =>
    M.adv E C (M.unanswered 1).voided A ≤ ∑ j ∈ univ \ C, Γ.euf E (votesToEuf M C ((votes code π).swap.run A) j)
end Common.Threshold.Refused.Lists
