import Refine.Freshet.Statement.Prepare.Bounds
/-!
# What a finalization excludes, in the game from Hello on

A finalization that passes is a win of the game, or for each kind of vote N - 2f honest parties voted for its message, each in a session where it has no
vote of that kind against the message (Backed). A vote against a message is a notarize or finalize vote on another message of its view, or a plain vote in
its view. Only 2f parties are left, so a certificate of T votes of one kind against the message holds a vote of one of these parties. This vote is forged,
or was cast in another session, or was cast without the crate's calls. The chance of a conflict is at most that of one win, which Prepare.Bounds bounds. For
up to 39 parties, two sessions of 16 keys of 1,024 views, 2^127 calls and 2^64 requests, SecureAtRows gives about 2^15 (eM + eS) + 2^-78, beside failed links and forged
identity keys (computed).

**Duties of the host.**
* The crate keeps the marks of votes by session. Across sessions under one note a party sends no votes of one kind on different messages of a view (Once).
  The claims ask this for the message of the finalization alone. Prepare.Attempts shows a run that keeps it, and that it is needed.
* Before each plain vote the host calls pass or pass_final on each holding that serves the view, and casts no vote if a call refuses. After a vouch it makes
  these calls for the views in which the party voted plain before. The game does not see this duty, and no claim reads it.
* Nullify votes have no kind in the game, and their rules are the chain's. The move sign refuses joins, and notarize votes and vouches under the note of a
  session. It signs each other string and leaves no record. So T true signatures on a nullify vote, or on a plain vote with no call of pass, can stand beside a finalization that is no win.

**Limits.**
* The game notes a plain vote when a call of pass or pass_final on a holding is not refused, by its kind and view and without its message. So each such call counts as
  a vote against the message, also if it only closes the view or the plain vote is on the same message. A process with no holding notes none. A host that keeps its
  duties can still break Unpassed with no plain vote cast, if pass succeeds on one holding and is refused on another, and then only Backed speaks. The game has no
  plain certificates, no claim reads their signatures, and no claim sets a plain finalization against a notarization of the locks.
* A notarization on too few votes is a win only if an honest party then sends its finalize vote. Beside a finalization, each other one holds a signature
  that no vote explains (OtherNotarization), and Prepare.Signer bounds this chance by forgeries of identity keys. With no finalization, only Across speaks
  of two notarizations, and it counts true votes.
* The adversary drives the votes, and the bounds are on a conflict in a run that keeps Once. A host that refuses a request against Once can be played as an
  adversary that leaves the request out, since replies show the votes. This step is not in Lean.
* A party may send a notarize vote on one message and a finalize vote on another of the view. The claims count each kind apart.
* Nothing is claimed on messages of different views or under different notes, and the limits of Prepare.Game hold, with the term for failed links, which Prepare.Linked bounds apart from these claims.
-/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical MeasureTheory
open Refine.Nilas.Code (value)
open _root_.Freshet.Dealing (Point)
section
variable [Lock] {Y : Setting}

/-- Both messages name one view under the note of a session. -/
def SameView (Y : Setting) (M M' : Bytes) : Prop := ∃ κ v, let τ := (shapeOf (Y.sh κ)).terms []; τ.viewOf M = .ok v ∧ τ.viewOf M' = .ok v
/-- In session κ party i sent a vote of this kind on another message of the view of M. -/
def State.Other (s : State Y) (κ : Fin Y.U) (i : Party Y) (final : Bool) (M : Bytes) : Prop := ∃ M' ≠ M, SameView Y M M' ∧ (κ, i, final, M') ∈ s.votes
/-- In session κ party i noted a plain vote of this kind in the view of M. -/
def State.Passed (s : State Y) (κ : Fin Y.U) (i : Party Y) (final : Bool) (M : Bytes) : Prop :=
  (∃ v, ((shapeOf (Y.sh κ)).terms []).viewOf M = .ok v) ∧ (κ, i, final, Y.view M) ∈ s.plains
def State.Against (s : State Y) (κ : Fin Y.U) (i : Party Y) (final : Bool) (M : Bytes) : Prop := s.Other κ i final M ∨ s.Passed κ i final M
/-- The host's duty across sessions, for M: a party that sent a vote on M in one session sent none of that kind on another message of the view in another. -/
def State.Once (s : State Y) (M : Bytes) : Prop := ∀ κ κ' i final, κ ≠ κ' → (κ, i, final, M) ∈ s.votes → ¬ s.Other κ' i final M
/-- A party that sent a vote on M in one session noted no plain vote of that kind in the view in another. -/
def State.Unpassed (s : State Y) (M : Bytes) : Prop := ∀ κ κ' i final, κ ≠ κ' → (κ, i, final, M) ∈ s.votes → ¬ s.Passed κ' i final M
/-- For each kind, a set S of N - 2f honest parties voted for M, each in a session where it has no vote of that kind against M. Each set of T parties meets S. -/
def State.Backs (s : State Y) (M : Bytes) : Prop := ∀ final, ∃ S : Finset (Party Y), Y.s.n - 2 * Y.s.f ≤ S.card ∧
  (∀ Q : Finset (Party Y), Y.s.t ≤ Q.card → ∃ i ∈ Q, i ∈ S) ∧ ∀ i ∈ S, i ∉ Y.C ∧ ∃ κ, (κ, i, final, M) ∈ s.votes ∧ ¬ s.Against κ i final M
/-- N - 2f honest parties sent a vote of this kind on M, in any sessions. -/
def State.Many (s : State Y) (final : Bool) (M : Bytes) : Prop :=
  Y.s.n - 2 * Y.s.f ≤ (Finset.univ.filter fun i => i ∉ Y.C ∧ ∃ κ, (κ, i, final, M) ∈ s.votes).card
/-- N - 2f honest parties have votes of one kind against M, in any sessions. -/
def State.Opposed (s : State Y) (M : Bytes) : Prop :=
  ∃ final, Y.s.n - 2 * Y.s.f ≤ (Finset.univ.filter fun i => i ∉ Y.C ∧ ∃ κ, s.Against κ i final M).card
/-- The card passes under the note of a session, and the finalization passes on it. -/
def Final (T : Y.Table) (a : Rho × Mat) (o : Code.Output) (s : State Y) : Prop := Short o.card.val ∧ ∃ grp ∈ s.group, ∃ c,
  value (@card.Carded.check (Y.X (based Y a)) grp.setting grp.members o.count o.card) = some (.Ok c) ∧
    (∃ κ, (cardedOf c).terms.note = (shapeOf (Y.sh κ)).note) ∧ (cardedOf c).Takes (Accepts T a) (bytes o.M.val) (bytes o.fin.val)
/-- The crate's test takes the notarization x on M, on the hashes of O and the verifier of the identity keys. -/
def Notarized (O : Oracles) (s : State Y) (M x : Slice U8) : Prop := Short M.val ∧ Refine.RangeKeys.Code.Lengths O.toRange ∧
  (∀ w t, O.score w t < 2 ^ 32) ∧ O.verify = Y.O.verify ∧
    ∃ grp ∈ s.group, ∃ c, value (@notarization.Claim.check (Y.X O) grp.setting grp.members M x) = some (.Ok c)
/-- The string that party i must have signed for the notarization x on M, and its signature in x. -/
def signedIn (i : Party Y) (O : Oracles) (M x : Bytes) : Bytes × Bytes := let list := x.drop Y.s.claimLen
  (((readClaim O Y.s M (x.take Y.s.claimLen)).toOption.map fun c =>
      Nilas.formatted [] (Members.message ⟨.ofFn Y.frame, [], []⟩ (i + 1) (c.body O (i + 1)))).getD [],
    signature Y.s list (((signers Y.s Y.s.t list).getD []).idxOf (i.val + 1)))
/-- x lists an honest party as a signer that sent a notarize vote for M in no session. Its signature in x passes under its key on the string that the test
forms from x, and the move sign refuses this string. -/
def Unvoted (k : Pairs Y) (s : State Y) (O : Oracles) (M x : Bytes) : Prop := ∃ i ∉ Y.C, i.val + 1 ∈ (signers Y.s Y.s.t (x.drop Y.s.claimLen)).getD [] ∧
  (∀ κ, (κ, i, false, M) ∉ s.votes) ∧ let y := signedIn i O M x; Reserved i y.1 ∧ Y.O.verify 65 (k i).1 y.1 y.2 = true
/-- A run of the game ends in s. -/
def Ends (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (s : State Y) : Prop := ∃ (α : Type) (p : Prog (Move Y) Move.Reply α) (x : α),
  (x, s) ∈ (Common.fixed (fun _ => ()) (p.serve (host T a k) .start)).support

/-- An adversary with any kind of output. -/
abbrev Giving (Y : Setting) (α : Type) := (Rho × Mat) × (Party Y → Bytes) → Prog (Move Y) Move.Reply α
/-- The mean over tables drawn whole from the laws of the model. -/
def overTables (f : Y.Table → ENNReal) : ENNReal :=
  letI : ∀ z : Point Y.G, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ T, f T ∂Measure.infinitePi fun z => (Point.law z).toMeasure
/-- The chance of an event at the end of a run, with the draws of game and chance. -/
def odds {α : Type} (B : Giving Y α) (E : Y.Table → Rho × Mat → α → State Y → Prop) : ENNReal :=
  overTables fun T => Common.fixed (fun _ => ()) (do
    let a ← sample (unif (Rho × Mat)); let k ← each Y.s.n fun _ => sample Y.keygen
    let r ← (B (a, fun i => (k i).1)).serve (host T a k) .start
    pure (E T a r.1 r.2) : Play Prop) True
/-- The finalize vote that a reply shows. -/
def heard : (x : Move Y) → x.Reply → List (Party Y × Bytes)
  | .ask _ l (.finalize M _), r => match r.1 with | some (.ok _) => [(l, bytes M.val)] | _ => []
  | _, _ => []
/-- **The reduction for a conflict.** It makes the moves of an adversary with two outputs and keeps the list L of finalize votes. It gives the first output
if fewer than N - 2f parties voted for its message, and else the second. -/
def pick : Prog (Move Y) Move.Reply (Code.Output × Code.Output) → List (Party Y × Bytes) → Prog (Move Y) Move.Reply Code.Output
  | .ret o, L => .ret (if (Finset.univ.filter fun i => (i, bytes o.1.M.val) ∈ L).card < Y.s.n - 2 * Y.s.f then o.1 else o.2)
  | .draw p f, L => .draw p fun b => pick (f b) L
  | .ask x f, L => .ask x fun r => pick (f r) (heard x r ++ L)
end

/-- **Two quorums of one kind meet.** This is a count on any state. If no party voted twice, two messages of one view do not both have N - 2f honest votes of
one kind in a session. -/
def OneBlock : Prop := ∀ [Lock] (Y : Setting) (s : State Y) (κ : Fin Y.U) (final : Bool) (M M' : Bytes), Y.Ok → ¬ s.Twice → Y.view M = Y.view M' →
  ¬ s.Few κ final M → ¬ s.Few κ final M' → M = M'
/-- **The same across sessions**, if the duty holds for one of the messages. So two notarizations of one view do not both stand on true votes. -/
def Across : Prop := ∀ [Lock] (Y : Setting) (s : State Y) (final : Bool) (M M' : Bytes), Y.Ok → ¬ s.Twice → s.Once M → SameView Y M M' →
  s.Many final M → s.Many final M' → M = M'
/-- **A finalization stands on votes of both kinds.** At the end of each run, a finalization that passes is a win, or votes back its message. -/
def Backed : Prop := ∀ [Lock] (Y : Setting) (T : Y.Table) a k s, Y.Ok → Ends T a k s → ∀ o, Final T a o s → Forged T a o s ∨ s.Backs (bytes o.M.val)
/-- **A finalization stands unopposed.** Let the duty hold for its message, and let no voter for it note a plain vote in another session. Then it is a win, or
fewer than N - 2f honest parties have notarize votes against its message, and fewer than N - 2f have finalize votes against it. -/
def Unopposed : Prop := ∀ [Lock] (Y : Setting) (T : Y.Table) a k s, Y.Ok → Ends T a k s → ∀ o, s.Once (bytes o.M.val) → s.Unpassed (bytes o.M.val) →
  Final T a o s → Forged T a o s ∨ ¬ s.Opposed (bytes o.M.val)
/-- **One finalization in a view.** Let the duty hold for the first message. Two finalizations that pass in one view are on one message, or one of them is a
win. Their cards may come from different sessions. -/
def OneFinal : Prop := ∀ [Lock] (Y : Setting) (T : Y.Table) a k s, Y.Ok → Ends T a k s → ∀ o o', s.Once (bytes o.M.val) → Final T a o s → Final T a o' s →
  SameView Y (bytes o.M.val) (bytes o'.M.val) → bytes o.M.val = bytes o'.M.val ∨ Forged T a o s ∨ Forged T a o' s
/-- **A finalization against a notarization.** Let a finalization pass with the duty kept for its message, and let the crate's test take a notarization on
another message of its view, on any hashes. Then the finalization is a win, or the notarization holds a signature of an honest party that no vote explains. -/
def OtherNotarization : Prop := ∀ [Lock] (Y : Setting) (T : Y.Table) a k s, Y.Ok → Ends T a k s → ∀ o O M x, s.Once (bytes o.M.val) → Final T a o s →
  Notarized O s M x → SameView Y (bytes o.M.val) (bytes M.val) →
    bytes o.M.val = bytes M.val ∨ Forged T a o s ∨ Unvoted k s O (bytes M.val) (bytes x.val)
/-- **A conflict costs one win.** A finalization that is not backed, or opposed under the premises of Unopposed, passes at most as often as its adversary wins.
With the duty kept, two finalizations on different messages of one view pass at most as often as pick wins, which makes the same moves. -/
def Conflict : Prop := ∀ [Lock] (Y : Setting), Y.Ok →
  (∀ A : Adversary Y, odds A (fun T a o s => let M := bytes o.M.val
    Final T a o s ∧ (¬ s.Backs M ∨ s.Once M ∧ s.Unpassed M ∧ s.Opposed M)) ≤ chance A (·.1)) ∧
  ∀ B : Giving Y (Code.Output × Code.Output),
    odds B (fun T a o s => s.Once (bytes o.1.M.val) ∧ Final T a o.1 s ∧ Final T a o.2 s ∧ SameView Y (bytes o.1.M.val) (bytes o.2.M.val) ∧
      bytes o.1.M.val ≠ bytes o.2.M.val) ≤ chance (fun i => pick (B i) []) (·.1) ∧
    ∀ q n u, Counted (fun i => Prod.fst <$> B i) q n u → Counted (fun i => pick (B i) []) q n u

end Refine.Freshet.Whole
