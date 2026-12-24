import Selection.Spec.Threshold
/-! # Callers that enforce single use (`cor:rules` of the paper) -/
namespace Selection.Protocol
open Faest
open Faest.Prog hiding pure bind
variable (G : Protocol)

inductive Rule (G : Protocol) where
  /-- all callers read and write one trusted log -/
  | log
  /-- the quorum is fixed in advance -/
  | fixed (Q : G.Quorum)
  /-- only quorums with `2 |Q| ≥ m + t` -/
  | large

/-- What the callers do in a session. -/
structure Duty (G : Protocol) where
  rule : Rule G
  /-- whether a caller records each request that it approves, as in the paper, or only those that its signer then answers -/
  early : Bool

/-- The digests recorded so far. -/
abbrev Records := List (Sid G × G.Party × G.Digest)

def approves (rule : Rule G) (records : G.Records) (sid : Sid G) (i : G.Party) (Q : G.Quorum) (Y : G.Digest) : Bool :=
  let own := records.all fun e => e.1 = sid ∧ e.2.1 = i → e.2.2 = Y
  match rule with
  | .log => records.all fun e => e.1 = sid → e.2.2 = Y
  | .fixed Q₀ => own && Q = Q₀
  | .large => own && sid.signers.length + G.t ≤ 2 * (G.members Q).length

/-- The test, the record and the signer's answer are one step. A refusal is shown to the adversary. -/
def callers (rule : Sid G → Duty G) (pk : G.S.PK) : (q : Call G) → G.Records → Prog G.Api (G.Api.R q × G.Records)
  | .round1 sid i Q msg known, records => do
    let Y ← (G.S.others (G.digest pk msg)).lift (S := G.S.All) fun q => ask (S := G.Api) (.fn q)
    if G.approves (rule sid).rule records sid i Q Y then
      .query (.round1 sid i Q msg known) fun r =>
        pure (r, if (rule sid).early || r.isSome then (sid, i, Y) :: records else records)
    else pure (none, records)
  | q, records => .query q fun r => pure (r, records)

def behind (rule : Sid G → Duty G) (A : G.Forger) : G.Forger := fun pk => do
  pure (← (A pk).simulate (G.callers rule pk) []).1

end Selection.Protocol
