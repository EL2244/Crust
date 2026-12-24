import Common.Threshold.Statement.GiveUp
import Common.Threshold.Statement.Blame
/-! # The list of votes meets level 1 of unforgeability, and fails level 2

The goals of a session say nothing of forgery: over a verifier that accepts everything, a coordinator meets them with no
vote (`EagerMeets`). So the scheme of `Statement/Votes` needs a claim of unforgeability too. A valid signature holds `T` valid votes of
members. If fewer than `T` members are corrupt or released for the message, one of these votes is a forgery of an honest
party's own signature. This gives level 1, under static corruption of at most `T - 1` members of each committee, from
EUF-CMA of one key with a loss of the number of honest parties. A ballot names neither the signers nor the session, so
votes for different requests add up, and level 2 fails. The list of `Statement/Lists` signs the signers too, and meets
level 4. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function

variable {Q α : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {code : Ballot N → Bytes} {π : Policy N Γ}

/-- A program on the oracles, as part of a forger that may also call the signing oracle. -/
def beside (p : Prog Q R α) : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α :=
  p.via fun x => call (R := Two R fun _ => Option Γ.Sig) (.inl x)
/-- How the reduction answers a move. When party `j` is to sign, it calls the signing oracle. Else it answers as the game
does, and never reads the secret key of party `j`. -/
def answerAt (M : Model (votes code π)) (j : Fin N) : (x : Move (votes code π)) → Config (votes code π) →
    Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (x.Reply × Config (votes code π))
  | .step i run (.inl (.sign r)), g =>
    if i = j ∧ i ∈ r.signers ∧ Sound r ∧ ¬ g.log.Corrupt i ∧ M.allows g.log i run (.inl (.sign r)) ∧
        ∀ t, ¬ g.log.Started i run t then do
      let s ← call (R := Two R fun _ => Option Γ.Sig) (.inr (code (ballotOf r)))
      let o := s.map fun s => (r.aux, i, ballotOf r, s)
      pure (some (o, [.release ()]), { g with log := g.log.add (.step i run (.inl (.sign r)) o [.release ()]) })
    else beside (M.answer (.step i run (.inl (.sign r))) g)
  | x, g => beside (M.answer x g)
/-- The reduction to EUF-CMA of `Γ` at party `j`. It draws a pair of keys for each machine, puts the challenge key in the
place of party `j`'s public key, runs the adversary once, and forges on the ballot with party `j`'s vote. It decides the
model's rule on steps from its own log, and no count below covers that work. So a bound has content only for a rule that
is cheap to decide, as the relay's rule and the rule that allows each step are. -/
def votesToEuf [Nonempty Γ.Sig] (M : Model (votes code π)) (C : Finset (Fin N))
    (A : Adversary (votes code π) (Forgery (VoteTypes N Γ))) (j : Fin N) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let ks ← beside (each N fun _ => Γ.keygen)
  let pub := update (fun i => (ks i).1) j pk
  let desk (i : Fin N) : Desk N Γ := ⟨pub, (ks i).2, fun _ => none, fun _ _ _ => none⟩
  let (f, _) ← (A (pub, fun i => if i ∈ C then some (desk i) else none)).serve (answerAt M j)
    ⟨⟨pub, C.toList.map .corrupt⟩, desk, ()⟩
  pure (code (f.origin.key, f.msg), (f.sig j).getD (Classical.arbitrary _))
/-- Static corruption of `T - 1` members of each committee, with any rule on the steps that may run. The rule that allows
each step gives the strongest adversary, and `voteModel` is the case of its own rule. -/
def ruled (rule : Log (votes code π) → Fin N → ℕ → Command (VoteTypes N Γ) ⊕ Option (Vote N Γ) → Prop) :
    Model (votes code π) := { Model.static (fun c => c.T - 1) with allows := rule }

/-- **The votes meet level 1.** For a one-to-one code of ballots, a verifier that draws nothing, each policy and each rule on
steps, the chance of a forgery at level 1 counted at release is at most the sum over the honest parties of the advantages
of forging `Γ`. A signer that gave up counts as having released, as in `ListUnforgeable`. By `Hierarchy` the bound covers
counting at approval and level 0. -/
def VotesUnforgeable : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig]
  (code : Ballot N → Bytes) (π : Policy N Γ) (C : Finset (Fin N)) (A : Adversary (votes code π) (Forgery (VoteTypes N Γ))),
  Injective code → DetVerifier Γ → voteModel code π = ruled (voteModel code π).allows ∧ ∀ rule,
  let M : Model (votes code π) := ruled rule
  FixedAndRandom fun E => M.adv E C (M.unanswered 1) A ≤ ∑ j ∈ univ \ C, Γ.euf E (votesToEuf M C A j)
/-- The cost of the reduction: at most `q` calls of the signing oracle, and `h + c (N + s)` calls of the other oracles. -/
def VotesToEufCost : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig]
  (code : Ballot N → Bytes) (π : Policy N Γ) (M : Model (votes code π)) (C : Finset (Fin N))
  (A : Adversary (votes code π) (Forgery (VoteTypes N Γ))) (j : Fin N) (q s h c : ℕ), Costs Γ c → Counted A q s h → ∀ pk,
  (votesToEuf M C A j pk).Calls Sum.isRight q ∧ (votesToEuf M C A j pk).Calls Sum.isLeft (h + c * (N + s))

/-- Party 0 approves one request and party 1 another, on one key and one message. The adversary joins the two votes. -/
def mix (code : Ballot 2 → Bytes) (m : Bytes) : Adversary (votes (Γ := Γ) code fair) (Forgery (VoteTypes 2 Γ)) := fun _ => do
  let y₀ ← call (R := Move.Reply) (Move.step (S := votes (Γ := Γ) code fair) 0 0 (.inl (.sign (pairRequest m 0))))
  let y₁ ← call (R := Move.Reply) (Move.step (S := votes (Γ := Γ) code fair) 1 0 (.inl (.sign (pairRequest m 1))))
  pure ⟨(pairRequest m 0).share, m, fun i => ((if i = 0 then y₀ else y₁).bind (·.1)).map (·.2.2.2)⟩
/-- **A control.** At 2 of 2 with nobody corrupt, two votes for two different requests form a valid signature. So the votes
lose each level from 2 on, counted at approval or at release, with chance at least `1 - 2 δ`, where `δ` bounds the chance
that one signature on the ballot fails under a fresh key. -/
def VotesFailLevelTwo : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (code : Ballot 2 → Bytes) (m : Bytes)
  (δ : ℝ) (level : Fin 5), 2 ≤ level → DetVerifier Γ →
  let M := voteModel (Γ := Γ) code fair
  FixedAndRandom fun E => SignsExceptIn Γ E (code ((2, univ), m)) δ →
    1 - 2 * δ ≤ M.adv E ∅ (M.unapproved level) (mix code m) ∧ 1 - 2 * δ ≤ M.adv E ∅ (M.unanswered level) (mix code m)
/-- A coordinator that notes a fixed signature at once, reads no vote and never blames. -/
def eager : Policy N alwaysSigns := fun _ _ _ => [.signature fun _ => some ()]
/-- **A control.** Over the scheme whose verifier accepts everything, the eager coordinator meets the claims of robustness and
blame with error 0. So these goals alone do not show that anyone signed. -/
def EagerMeets : Prop := ∀ (N : ℕ) (code : Ballot N → Bytes) (C : Finset (Fin N)),
  let M := voteRules (Γ := alwaysSigns) code eager; let W := voteWire (Γ := alwaysSigns) code eager
  M.Robust W .closed C 1 0 ∧ M.Blames W .closed C 1 0
end Common.Threshold.Witness
