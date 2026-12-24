import Common.Threshold.Statement.Votes
/-! # What local blame protects: statements

The goal `Model.framed` protects a party that was never corrupt and that could serve the request when it was blamed:
it held the key and had approved that very request. A party whose approval has not yet reached the log may be blamed,
and the network decides when a tick comes. So a blame by an honest coordinator shows that the party was corrupt, had not
approved the request by the time of the blame, or gave up (`GivingUpLoses`). It does not show that the party was corrupt,
and a reader who drops blamed parties may drop honest ones. The first claim shows this for the honest coordinator of the list of votes, and the second that the
same early tick makes it give up in a run that no goal of a session counts. The third is the control that shows that the
goal of framing can be won: a coordinator that blames a fixed party frames it once that party has approved. The fourth is
the like control for public blame: a judge that accepts every proof loses the goal of slander. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Ballot N → Bytes)

/-- Two moves: start the coordinator that the request names, and tick at once, before any signer approves. -/
def earlyTick (r : Request (VoteTypes N Γ)) :
    Adversary (votes (Γ := Γ) code fair) (Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) := fun _ => do
  let _ ← call (R := Move.Reply) (Move.step (S := votes (Γ := Γ) code fair) r.aux.1 r.aux.2 (.inl (.coordinate r)))
  let _ ← call (R := Move.Reply) (Move.step (S := votes (Γ := Γ) code fair) r.aux.1 r.aux.2 (.inr none))
  pure (⟨r.share, r.aux.1, r.aux.2⟩, r)
/-- Nobody is corrupt, and the coordinator has blamed each signer, none of which had approved the request. -/
def blamedUnapproved : Goal (votes (Γ := Γ) code fair) (Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) :=
  fun (p, r) g => pure ((∀ i, ¬ g.log.Corrupt i) ∧
    ∀ c ∈ r.signers, g.log.Noted p.i p.run (.blame c ()) ∧ ¬ g.log.Approved c r)

/-- **The honest coordinator blames parties that had not approved.** With nobody corrupt, the adversary that starts the
coordinator and ticks at once makes it blame every signer with chance 1, at any oracles. No signer had approved, so this
is no win of `Model.framed`. -/
def EarlyTickBlames : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (E : Env Q R) (r : Request (VoteTypes N Γ)), Drivable ∅ r →
  (voteModel (Γ := Γ) code fair).adv E ∅ (blamedUnapproved code) (earlyTick code r) = 1

/-- Nobody is corrupt, and the coordinator has given up and noted no signature. -/
def gaveUp : Goal (votes (Γ := Γ) code fair) (Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) :=
  fun (p, _) g => pure ((∀ i, ¬ g.log.Corrupt i) ∧ g.log.Noted p.i p.run .abort ∧ ∀ s, ¬ g.log.Noted p.i p.run (.signature s))
/-- **An early tick gives an abort that no goal counts.** With nobody corrupt, the same two moves make the honest
coordinator give up with no signature, with chance 1. The session was not live at its first tick, so it counts neither as
stalled nor as unexplained. -/
def EarlyTickAborts : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (E : Env Q R) (r : Request (VoteTypes N Γ)), Drivable ∅ r →
  let M := voteModel (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair
  M.adv E ∅ (gaveUp code) (earlyTick code r) = 1 ∧ M.adv E ∅ (M.stalled W 1) (earlyTick code r) = 0 ∧
    M.adv E ∅ (M.unexplained W 1) (earlyTick code r) = 0

/-- A scheme with no oracle whose signer always signs and whose verifier accepts everything. -/
abbrev alwaysSigns : SigScheme Empty fun _ => Unit :=
  ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
/-- A key of threshold 1 over parties 0 and 1, whose only signer is party 0, coordinated by run 0 of machine 0. -/
def oneSigner : Request (VoteTypes 2 alwaysSigns) := ⟨⟨(1, univ), ⟨1, univ, ()⟩⟩, {0}, [], (0, 0)⟩
/-- Party 1 approves the request, which does not name it as a signer, so it sends no vote. Then the coordinator starts,
and the network ticks. The adversary names party 1 as the one framed. -/
def frameApprover (code : Ballot 2 → Bytes) : Adversary (votes (Γ := alwaysSigns) code (scapegoat 1))
    ((Session (VoteTypes 2 alwaysSigns) × Request (VoteTypes 2 alwaysSigns)) × Fin 2 × Unit) := fun _ =>
  call (R := Move.Reply) (Move.step (S := votes (Γ := alwaysSigns) code (scapegoat 1)) 1 0 (.inl (.sign oneSigner))) >>=
    fun _ => call (R := Move.Reply)
      (Move.step (S := votes (Γ := alwaysSigns) code (scapegoat 1)) 0 0 (.inl (.coordinate oneSigner))) >>=
    fun _ => call (R := Move.Reply) (Move.step (S := votes (Γ := alwaysSigns) code (scapegoat 1)) 0 0 (.inr none)) >>=
    fun _ => pure ((⟨oneSigner.share, 0, 0⟩, oneSigner), 1, ())

/-- **A control on blame.** With nobody corrupt, the coordinator that blames party 1 whenever it gives up frames party 1,
which had approved the request, with chance 1. So `Model.framed` can be won. -/
def ScapegoatFrames : Prop := ∀ code : Ballot 2 → Bytes,
  (voteModel (Γ := alwaysSigns) code (scapegoat 1)).adv .closed ∅ (voteModel code (scapegoat 1)).framed
    (frameApprover code) = 1
/-- The adversary that does nothing and names party 1 as the one against whom a proof is shown. -/
def accuse (code : Ballot 2 → Bytes) : Adversary (votes (Γ := alwaysSigns) code fair)
    (Request (VoteTypes 2 alwaysSigns) × Fin 2 × Unit) := fun _ => pure (oneSigner, 1, ())
/-- **A control on public blame.** With nobody corrupt, a judge that accepts every proof is shown one against party 1,
which was never corrupt, with chance 1. So `Model.slandered` can be won. -/
def CredulousJudgeLoses : Prop := ∀ code : Ballot 2 → Bytes,
  (voteModel (Γ := alwaysSigns) code fair).adv .closed ∅
    ((voteModel (Γ := alwaysSigns) code fair).slandered ⟨fun _ _ _ _ => pure True⟩) (accuse code) = 1
end Common.Threshold.Witness
