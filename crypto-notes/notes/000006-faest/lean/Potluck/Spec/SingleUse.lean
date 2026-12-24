import Potluck.Spec.Protocol
import Faest.Spec.Statement
/-!
# Three ways to meet the single-use requirement

Each session may use a different one. The propositions are proved in `Potluck/Threshold/SingleUse.lean`, and hold
on every run of every forger (`Prog.Always`).
-/
namespace Faest
namespace Group
variable (G : Group)

/-- The honest Round-1 answers of session `sid` (a) all have one value of `what`; or the signers keep records and the
answers (b) all name one quorum, or (c) all name a quorum of at least `(|S| + t) / 2` signers. -/
def Coordinated {β : Type} (what : Vote G → β) (s : State G) (sid : Sid G) : Prop :=
  let votes := s.votes.filter (·.req.sid = sid)
  (∀ v ∈ votes, ∀ w ∈ votes, what v = what w) ∨
  G.records = true ∧ ((∀ v ∈ votes, ∀ w ∈ votes, v.req.Q = w.req.Q) ∨
    ∀ v ∈ votes, sid.signers.length + G.t ≤ 2 * (G.members v.req.Q).length)

/-- For each session, `ok` approves (b) one quorum only, or (c) only quorums of at least `(|S| + t) / 2` signers. -/
def Policy (ok : Sid G → G.Quorum → Bool) : Prop := ∀ sid,
  (∀ Q Q', ok sid Q → ok sid Q' → Q = Q') ∨ ∀ Q, ok sid Q → sid.signers.length + G.t ≤ 2 * (G.members Q).length

end Group

/-- With (a) read as "one digest", whatever the hash functions answer. -/
def SingleUseDigests : Prop := ∀ (G : Group) (A : G.Forger), G.f < G.t →
  (G.play A).Always fun (_, _, s) => (∀ sid, G.Coordinated (·.req.mu) s sid) → G.singleUse s = true

/-- With (a) read as "one message", for every fixed hash function. -/
def SingleUseMessages : Prop := ∀ (G : Group) (A : G.Forger) (H : Query → G.C.Ans), G.f < G.t →
  ((G.play A).lift (S := G.C.O) (S' := Sig.empty) fun q => .pure (H q)).Always fun (_, _, s) =>
    (∀ sid, G.Coordinated (·.msg) s sid) → G.singleUse s = true

/-- With records, nothing is asked of the caller if every session that is used has exactly `t` signers. -/
def SingleUseExact : Prop := ∀ (G : Group) (A : G.Forger), G.f < G.t → G.records = true →
  (G.play A).Always fun (_, _, s) => (∀ v ∈ s.votes, v.req.sid.signers.length = G.t) → G.singleUse s = true

end Faest
