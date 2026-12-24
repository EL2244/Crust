import Sylvanite.Spec.Uc.Functionality
/-!
A filter between the environment and the parties. Clients load keys only under the references of
honestly generated keys, which they name. If `responses`, a response reaches a client only if an honest server gave
it for that reference, tag and prefix, also after a compromise: then only the key leaks, and the
server and the channel stay honest. Requests and public keys are not authenticated. A dropped
message reaches no party: the call shows and changes nothing, and a dropped load gets no number.
Authentication that is checked only after Finalize is not modelled.
-/
namespace Sylvanite.Final.Uc
open Model
variable {Q Leak α : Type} {R : Q → Type} (S : Scheme Q R Leak) {M : Model Q R} {free : Q → Prop}

/-- The references of honest and of held keys; reference, tag and prefix of each session, and of
each response that an honest server gave. -/
structure Channel where
  refs : List (Option Bytes) := []
  held : List (Option Bytes) := []
  sessions : List (Option (Bytes × Bytes × Bytes)) := []
  sent : List ((Bytes × Bytes × Bytes) × Bytes) := []

/-- The answer to a call that the channel drops. -/
def Channel.drop (responses : Bool) (c : Channel) : ∀ q : Call free, Option (q.Ans R Leak)
  | .cli (.load (.full _ ref)) => if ref.isSome ∧ ref ∈ c.refs then none else some ([], none)
  | .cli (.load (.short _ ref)) => if some ref ∈ c.refs then none else some ([], none)
  | .cli (.finish j resp) =>
    if !responses || c.sessions[j]?.join.any fun e => (e, resp) ∈ c.sent then none else some ([], none)
  | _ => none

def Channel.note (c : Channel) : ∀ q : Call free, q.Ans R Leak → Channel
  | .key _, r => { c with refs := c.refs ++ [r.2.map Prod.snd] }
  | .eval i t req, r => { c with
      sent := (c.refs[i]?.join.bind fun ref => r.2.map ((ref, t, S.reqId req), ·)).toList ++ c.sent }
  | .cli (.load _), r => { c with held := c.held ++ [r.2] }
  | .cli (.start k t _), r => { c with sessions := c.sessions ++
      [c.held[k]?.join.bind fun ref => r.2.map fun req => (ref, t, S.reqId req)] }
  | _, _ => c

def Channel.step (responses : Bool) (q : Call free) (c : Channel) :
    Env M free Leak (q.Ans R Leak × Channel) :=
  match c.drop responses q with
  | some r => pure (r, c)
  | none => (fun r => (r, c.note S q r)) <$> call (RG := Call.Ans R Leak) q

def authentic (responses : Bool) (Z : Env M free Leak α) : Env M free Leak α :=
  Prod.fst <$> wrap (Channel.step S responses) Z {}

end Sylvanite.Final.Uc
