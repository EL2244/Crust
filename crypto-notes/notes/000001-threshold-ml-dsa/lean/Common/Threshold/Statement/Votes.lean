import Common.Threshold.Abort
import Common.Threshold.Statement.Lists
/-! # The goals of a session can be met, and can fail

A list of *votes* with a coordinator. Each party signs the key and the message with its own key and sends the vote to
the coordinator that the request names. Any `T` valid votes of members form a signature. The coordinator keeps each vote
that verifies, and a *policy* says what it notes. The honest policy notes the signature once `T` signers have voted, and
at a tick it blames each signer with no valid vote.

**Claims.** With no premise, the wire is faithful and delivery ends (`VotesWire`). If the verifier draws nothing, each
abort is explained (`VotesExplain`). If the signer also never gives up, no adversary stalls a session or frames a party
(`VotesMeet`). ML-DSA's signer does give up, and `Statement/GiveUp` has the form that reaches it. Two printed networks
reach a signature except with chance `#signers · δ`, where `δ` is the chance that one signature fails under a fresh key
(`VotesReach`; `Statement/Mldsa` prints the numbers for ML-DSA-65). The same scheme meets level 1 of unforgeability and
fails level 2 (`Statement/VotesForge`). Three coordinators lose: one that hangs, one that blames a scapegoat, and one that
keeps votes without the check.

**Limits.**
* Corruption is static. All keys come from an honest set-up, those of corrupt parties too, and cards are indices.
* Robustness and the completeness of blame read a session at its first tick, and count it only if each honest signer
  had approved the request by then. Framing counts a party only if it had approved before its first blame. The network
  decides when the tick comes: with nobody corrupt, a tick before the approvals makes the honest coordinator give up and
  blame honest parties, and no goal counts that run (`Statement/Blame`).
* An abort is not final. A tick leaves the coordinator's state as it was, so later votes still give a signature in the
  run that gave up and blamed.
* The coordinator sends nothing, so no message tells the signers of the request, and the round is the one leg from the
  signers to the coordinator. A tick waits for the honest votes of all sessions.
* Robustness needs `T` honest signers. At 67 of 100 it covers at most 33 corrupt members, and `T - 1` corrupt members
  need a committee of `2 T - 1`. Blame covers `T - 1` corrupt members in any committee. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function

variable {Q : Type} {R : Q → Type}

/-- A key is a threshold and a set of members, and a signature holds at most one vote of each party. The rest of a
request names the machine and the run that coordinate it. -/
abbrev VoteTypes (N : ℕ) (Γ : SigScheme Q R) : Types where
  Id := Fin N
  Card := Fin N
  Pub := Fin N → Γ.PK
  Key := ℕ × Finset (Fin N)
  Msg := Bytes
  Sig := Fin N → Option Γ.Sig
  Label := Unit
  Aux := Fin N × ℕ
variable {N : ℕ} {Γ : SigScheme Q R}

/-- What a vote signs: the key and the message. -/
abbrev Ballot (N : ℕ) := (ℕ × Finset (Fin N)) × Bytes
/-- A vote: the voter, what it signs, and its signature. -/
abbrev Vote (N : ℕ) (Γ : SigScheme Q R) := Fin N × Ballot N × Γ.Sig
def ballotOf (r : Request (VoteTypes N Γ)) : Ballot N := (r.share.key, r.msg)
/-- The request names the committee of its key, and signers within it. Parties and coordinators ignore other requests. -/
def Sound (r : Request (VoteTypes N Γ)) : Prop :=
  r.share.com = ⟨r.share.key.1, r.share.key.2, ()⟩ ∧ r.signers ⊆ r.share.key.2
/-- A machine's keys, the requests that its runs coordinate, and the valid votes that its runs received. -/
structure Desk (N : ℕ) (Γ : SigScheme Q R) where
  (pub : Fin N → Γ.PK) (sk : Γ.SK) (request : ℕ → Option (Request (VoteTypes N Γ)))
  (votes : ℕ → Ballot N → Fin N → Option Γ.Sig)
/-- What a coordinator notes, given whether the input was a tick, its request and the valid votes for it. -/
abbrev Policy (N : ℕ) (Γ : SigScheme Q R) :=
  Bool → Request (VoteTypes N Γ) → (Fin N → Option Γ.Sig) → List (Note (VoteTypes N Γ))
def Desk.notes (π : Policy N Γ) (d : Desk N Γ) (run : ℕ) (tick : Bool) : List (Note (VoteTypes N Γ)) :=
  match d.request run with
  | some r => if Sound r then π tick r (d.votes run (ballotOf r)) else []
  | none => []
def Desk.take (d : Desk N Γ) (run : ℕ) (v : Vote N Γ) : Desk N Γ :=
  { d with votes := fun k b c => if k = run ∧ b = v.2.1 ∧ c = v.1 then some v.2.2 else d.votes k b c }

/-- The list of votes under the policy `π`. An input is a vote, or `none` for the tick. An output is a vote with the
machine and the run to which it goes. A signer notes its release also when it gave up and sent nothing, as the game of
EUF-CMA counts a message as asked whether or not a signature came. -/
abbrev votes (code : Ballot N → Bytes) (π : Policy N Γ) : Scheme (VoteTypes N Γ) Q R where
  In := Option (Vote N Γ)
  Out := Option ((Fin N × ℕ) × Vote N Γ)
  State := Desk N Γ
  setup := (fun ks => (fun i => (ks i).1, fun i => ⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩, ())) <$>
    each N fun _ => Γ.keygen
  card _ i := i
  given _ h := h.com = ⟨h.key.1, h.key.2, ()⟩
  coins := .pure ()
  step i run x _ d := match x with
    | .inl (.sign r) => if i ∈ r.signers ∧ Sound r then
        (fun s => ((s.map fun s => (r.aux, i, ballotOf r, s), [.release ()]), d)) <$>
          onOracles (Γ.sign d.sk (code (ballotOf r)))
      else pure ((none, []), d)
    | .inl (.coordinate r) =>
      let d' := { d with request := update d.request run (some r) }
      pure ((none, d'.notes π run false), d')
    | .inl _ => pure ((none, []), d)
    | .inr (some v) => (fun ok : Prop => let d' := if ok then d.take run v else d; ((none, d'.notes π run false), d')) <$>
        onOracles (Γ.verify (d.pub v.1) (code v.2.1) v.2.2)
    | .inr none => pure ((none, d.notes π run true), d)
  ideal _ _ x _ := x.elim
  verify pub k m sig := do
    let ok ← each N fun c => (sig c).elim (pure False) (Γ.verify (pub c) (code (k, m)))
    pure (k.1 ≤ #{c ∈ k.2 | ok c})

variable (code : Ballot N → Bytes) (π : Policy N Γ)
/-- A vote travels to the run that its request names, and comes from the machine that cast it. -/
def voteWire : Wire (votes code π) where
  route j _ o := (o.map fun m => (m.1.1, m.1.2, some (j, m.2.2))).toList
  sender x := x.map (·.1)
  tick := none
/-- Static corruption of `T - 1` parties. Operators start a coordinator only where the request names it. -/
def voteRules : Model (votes code π) :=
  { Model.static (fun c => c.T - 1) with allows := fun _ i run x => ∀ r, x = .inl (.coordinate r) → r.aux = (i, run) }
/-- The same, on the relay. -/
def voteModel : Model (votes code π) := Model.over (voteWire code π) (voteRules code π)

/-- The honest policy: the signature once `T` signers have voted, and else, at a tick, a blame of each signer with no
valid vote. -/
def fair : Policy N Γ := fun tick r got =>
  if r.share.key.1 ≤ #{c ∈ r.signers | (got c).isSome} then [.signature got]
  else if tick then .abort :: ({c ∈ r.signers | got c = none} : Finset (Fin N)).toList.map (.blame · ()) else []
/-- A coordinator that hangs: it never notes anything. -/
def hanging : Policy N Γ := fun _ _ _ => []
/-- A coordinator that blames the fixed party `x` whenever it gives up. -/
def scapegoat (x : Fin N) : Policy N Γ := fun tick r got =>
  if r.share.key.1 ≤ #{c ∈ r.signers | (got c).isSome} then [.signature got]
  else if tick then [.abort, .blame x ()] else []

/-- One signer approves the request, and the network carries its vote. -/
def carry (r : Request (VoteTypes N Γ)) (j : Fin N) : Prog (Move (votes code π)) Move.Reply Unit := do
  let y ← call (R := Move.Reply) (Move.step (S := votes code π) j (r.aux.2 + 1) (.inl (.sign r)))
  match y.bind (·.1) with
  | some m => (fun _ => ()) <$> call (R := Move.Reply) (Move.step (S := votes code π) m.1.1 m.1.2 (.inr (some m.2)))
  | none => pure ()
def carryAll (r : Request (VoteTypes N Γ)) : List (Fin N) → Prog (Move (votes code π)) Move.Reply Unit
  | [] => pure ()
  | j :: l => carry code π r j >>= fun _ => carryAll r l
/-- The network of the controls: it starts the coordinator, carries the vote of each signer outside `C`, leaves the
signers in `C` silent, and ticks once. -/
def network (C : Finset (Fin N)) (r : Request (VoteTypes N Γ)) :
    Adversary (votes code π) (Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) := fun _ => do
  let _ ← call (R := Move.Reply) (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inl (.coordinate r)))
  carryAll code π r (r.signers \ C).toList
  let _ ← call (R := Move.Reply) (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inr none))
  pure (⟨r.share, r.aux.1, r.aux.2⟩, r)

/-- The network runs the code of a corrupt signer honestly: it signs with the key that it holds, and carries the vote. -/
def cast (r : Request (VoteTypes N Γ)) (st : Fin N → Option (Desk N Γ)) (j : Fin N) :
    Prog (Move (votes code π)) Move.Reply Unit :=
  match st j with
  | some d => do
    let s ← (Γ.sign d.sk (code (ballotOf r))).via fun o => call (R := Move.Reply) (Move.oracle (S := votes code π) o)
    match s with
    | some s => (fun _ => ()) <$> call (R := Move.Reply)
                  (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inr (some (j, ballotOf r, s))))
    | none => pure ()
  | none => pure ()
def castAll (r : Request (VoteTypes N Γ)) (st : Fin N → Option (Desk N Γ)) :
    List (Fin N) → Prog (Move (votes code π)) Move.Reply Unit
  | [] => pure ()
  | j :: l => cast code π r st j >>= fun _ => castAll r st l
/-- The network of the claim of liveness: it starts the coordinator, carries the vote of each signer outside `C`, casts and
carries the vote of each signer in `C`, and ticks once. -/
def helping (C : Finset (Fin N)) (r : Request (VoteTypes N Γ)) :
    Adversary (votes code π) (Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) := fun x => do
  let _ ← call (R := Move.Reply) (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inl (.coordinate r)))
  carryAll code π r (r.signers \ C).toList
  castAll code π r x.2 (r.signers ∩ C).toList
  let _ ← call (R := Move.Reply) (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inr none))
  pure (⟨r.share, r.aux.1, r.aux.2⟩, r)

/-- The verifier of `Γ` draws nothing, so that at fixed oracles a vote is valid or not. ML-DSA's verifier only hashes. -/
def DetVerifier (Γ : SigScheme Q R) : Prop := ∀ pk m s, NoDraw (Γ.verify pk m s)
/-- `P` holds at each fixed oracle, and in the random oracle model if the answers range over countable types. -/
def FixedAndRandom (P : Env Q R → Prop) : Prop :=
  (∀ g, P (.fixed g)) ∧ ((∀ z, Countable (R z)) → ∀ ν, P (.random ν))
/-- A session that the network can drive: a sound request with at least `T` signers, an honest coordinator, and fewer than
`T` corrupt members. -/
def Drivable (C : Finset (Fin N)) (r : Request (VoteTypes N Γ)) : Prop :=
  Sound r ∧ r.share.key.1 ≤ #r.signers ∧ r.aux.1 ∉ C ∧ #(r.share.key.2 ∩ C) < r.share.key.1

/-- **The wire is faithful, and delivery ends.** For each signature scheme and each policy, the wire names the true sender
of each message. Only a step that signs sends a message, so a delivery sends nothing, and a tick waits only for the votes
cast so far. A tick leaves the coordinator's state as it was. -/
def VotesWire : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes) (π : Policy N Γ),
  let S := votes code π; let W := voteWire code π
  (∀ pub, W.Faithful pub) ∧
    (∀ i run x d, (∀ r, x ≠ .inl (.sign r)) → Leaves (fun y => W.route i run y.1.1 = []) (S.step i run x () d)) ∧
    ∀ i run d, Leaves (fun y => y.2 = d) (S.step i run (.inr W.tick) () d)
/-- **Each abort is explained.** Let the verifier draw nothing. Under the honest policy, a live session that has no valid
signature at its first tick has blamed a signer, whatever the signer of `Γ` does. So this holds for ML-DSA-65. The blamed
signer may be an honest one that gave up. -/
def VotesExplain : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (C : Finset (Fin N)), DetVerifier Γ →
  let M := voteModel (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair
  FixedAndRandom fun E => ∀ A, M.adv E C (M.unexplained W 1) A = 0
/-- **The votes meet the goals.** At fixed oracles, let the signer always sign and the verifier draw nothing. Under the
honest policy, no adversary stalls a session past its first tick, frames a party or leaves an abort unexplained, within
the limits in the header. ML-DSA-65 never meets the premise (`MldsaNeverSigns`). -/
def VotesMeet : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (g : (x : Q) → R x) (C : Finset (Fin N)), Signs Γ g → DetVerifier Γ →
  let M := voteRules (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair
  M.Robust W (.fixed g) C 1 0 ∧ M.Blames W (.fixed g) C 1 0
/-- **The votes sign.** Let the verifier draw nothing, and let the signer give no valid signature on the request's ballot
with chance at most `δ` under a fresh key (under a loop bound, ML-DSA's signer can give up). With any corrupt
set that the committee bears, up to `T - 1` members, the network that runs the code of the corrupt signers honestly reaches
a valid signature except with chance `#signers · δ`. If `T` signers are honest, the network that leaves the corrupt ones
silent reaches it too, with the same error. The request is fixed before the keys and the oracles, and no other session
runs. Each scheme meets the premise at `δ = 1`, and the claim says something only where `#signers · δ < 1`. -/
def VotesReach : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (g : (x : Q) → R x) (C : Finset (Fin N)) (r : Request (VoteTypes N Γ)) (δ : ℝ), DetVerifier Γ →
  SignsExcept Γ g (code (ballotOf r)) δ → Drivable C r →
  (voteModel (Γ := Γ) code fair).Reaches (.fixed g) C (helping code fair C r) (#r.signers * δ) ∧
  (r.share.key.1 ≤ #(r.signers \ C) →
    (voteModel (Γ := Γ) code fair).Reaches (.fixed g) C (network code fair C r) (#r.signers * δ))
/-- **The votes sign in the random oracle model.** The same, with oracles whose answers are drawn independently from
countable sets, where `δ` bounds the signer's chance to fail on the request's ballot under a fresh key and random oracles. -/
def VotesReachRandom : Prop := ∀ (Q : Type) (R : Q → Type) [∀ z, Countable (R z)] (N : ℕ) (Γ : SigScheme Q R)
  (code : Ballot N → Bytes) (ν : (z : Q) → PMF (R z)) (C : Finset (Fin N)) (r : Request (VoteTypes N Γ)) (δ : ℝ),
  DetVerifier Γ → SignsExceptIn Γ (.random ν) (code (ballotOf r)) δ → Drivable C r →
  (voteModel (Γ := Γ) code fair).Reaches (.random ν) C (helping code fair C r) (#r.signers * δ) ∧
  (r.share.key.1 ≤ #(r.signers \ C) →
    (voteModel (Γ := Γ) code fair).Reaches (.random ν) C (network code fair C r) (#r.signers * δ))
/-- **A control.** With nobody corrupt, a coordinator that hangs is stalled, and leaves its session unexplained, with
chance 1. So it meets neither claim with an error below 1. -/
def HangingLoses : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (g : (x : Q) → R x) (r : Request (VoteTypes N Γ)), DetVerifier Γ → Drivable ∅ r →
  let M := voteModel (Γ := Γ) code hanging; let W := voteWire (Γ := Γ) code hanging
  M.adv (.fixed g) ∅ (M.stalled W 1) (network code hanging ∅ r) = 1 ∧
    M.adv (.fixed g) ∅ (M.unexplained W 1) (network code hanging ∅ r) = 1 ∧
    ∀ ε < 1, ¬ (voteRules code hanging).Robust W (.fixed g) ∅ 1 ε ∧ ¬ (voteRules code hanging).Blames W (.fixed g) ∅ 1 ε
/-- **A control.** When silent corrupt signers block a session, a coordinator that blames a party outside the signers
leaves it unexplained with chance 1. So it meets no claim of blame with an error below 1. The premises need three
machines or more. With two, `ScapegoatFrames` is the control on this coordinator, over a toy scheme. -/
def ScapegoatLoses : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (g : (x : Q) → R x) (C : Finset (Fin N)) (r : Request (VoteTypes N Γ)) (x : Fin N), DetVerifier Γ → Drivable C r →
  #(r.signers \ C) < r.share.key.1 → x ∉ r.signers →
  let M := voteModel (Γ := Γ) code (scapegoat x); let W := voteWire (Γ := Γ) code (scapegoat x)
  M.adv (.fixed g) C (M.unexplained W 1) (network code (scapegoat x) C r) = 1 ∧
    ∀ ε < 1, ¬ (voteRules code (scapegoat x)).Blames W (.fixed g) C 1 ε

/-- The votes with a *trusting* coordinator, which keeps each vote without the check. -/
abbrev trusting : Scheme (VoteTypes N Γ) Q R :=
  { votes code π with
    step := fun i run x c d => match x with
      | .inr (some v) => pure ((none, (d.take run v).notes π run false), d.take run v)
      | x => (votes code π).step i run x c d }
/-- The wire and the model of the votes, for the trusting coordinator. -/
def trustWire : Wire (trusting code π) := ⟨(voteWire code π).route, (voteWire code π).sender, none⟩
def trustModel : Model (trusting code π) := Model.over (trustWire code π)
  { Model.static (fun c => c.T - 1) with allows := fun _ i run x => ∀ r, x = .inl (.coordinate r) → r.aux = (i, run) }
/-- A request at 2 of 2 that names both members as signers, and run `k` of machine 0 as its coordinator. -/
def pairRequest (m : Bytes) (k : ℕ) : Request (VoteTypes 2 Γ) := ⟨⟨(2, univ), ⟨2, univ, ()⟩⟩, univ, m, (0, k)⟩
/-- Party 1 is corrupt and sends `s` as its vote. Party 0 approves, the network carries its vote, and ticks. -/
def badVote (code : Ballot 2 → Bytes) (m : Bytes) (s : Γ.Sig) :
    Adversary (trusting (Γ := Γ) code fair) (Session (VoteTypes 2 Γ) × Request (VoteTypes 2 Γ)) := fun _ => do
  let step (run) (x) := call (R := Move.Reply) (Move.step (S := trusting (Γ := Γ) code fair) 0 run x)
  let _ ← step 0 (.inl (.coordinate (pairRequest m 0)))
  let _ ← step 0 (.inr (some (1, ((2, univ), m), s)))
  let y ← step 1 (.inl (.sign (pairRequest m 0)))
  let _ ← (y.bind (·.1)).elim (pure none) fun v => step 0 (.inr (some v.2))
  let _ ← step 0 (.inr none)
  pure (⟨(pairRequest m 0).share, 0, 0⟩, pairRequest m 0)
/-- **A control on the check of votes.** Let the verifier refuse `s` on the ballot under each key, and let one signature on
the ballot fail with chance at most `δ` under a fresh key. A corrupt signer that sends `s` makes the trusting coordinator
note a signature that does not verify and blame nobody, so the session is unexplained with chance at least `1 - δ`. With
the check that chance is 0 (`VotesExplain`). -/
def TrustingLoses : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (code : Ballot 2 → Bytes) (m : Bytes)
  (s : Γ.Sig) (δ : ℝ), (∀ pk, Leaves Not (Γ.verify pk (code ((2, univ), m)) s)) →
  let M := trustModel (Γ := Γ) code fair
  FixedAndRandom fun E => SignsExceptIn Γ E (code ((2, univ), m)) δ →
    1 - δ ≤ M.adv E {1} (M.unexplained (trustWire code fair) 1) (badVote code m s)
/-- **What the check does not serve.** With a signer that always signs, no adversary stalls the trusting coordinator. On
the relay a bad vote fills only the place of its corrupt sender, and `T` valid votes beside it still form a signature. So
the check serves the completeness of blame. -/
def TrustingNotStalled : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes)
  (g : (x : Q) → R x) (C : Finset (Fin N)), Signs Γ g →
  let M := trustModel (Γ := Γ) code fair
  ∀ A, M.adv (.fixed g) C (M.stalled (trustWire code fair) 1) A = 0

/-- The premises can be met: a scheme that always signs, and so fails with chance 0, and whose verifier refuses some
signature on each message; and at 2 of 3 a session with nobody corrupt, one with two honest signers beside a corrupt
member, and one with one honest and one corrupt signer, which silence blocks. -/
def PremisesMet : Prop := ∃ (Γ : SigScheme Empty fun _ => Unit) (r r' : Request (VoteTypes 3 Γ)),
  Signs Γ (fun _ => ()) ∧ DetVerifier Γ ∧ (∀ m, SignsExcept Γ (fun _ => ()) m 0) ∧
    (∀ m, ∃ s, ∀ pk, Leaves Not (Γ.verify pk m s)) ∧ Drivable ∅ r ∧
    (Drivable {2} r ∧ r.share.key.1 ≤ #(r.signers \ {2})) ∧
    Drivable {1} r' ∧ #(r'.signers \ {1}) < r'.share.key.1 ∧ (2 : Fin 3) ∉ r'.signers
end Common.Threshold.Witness
