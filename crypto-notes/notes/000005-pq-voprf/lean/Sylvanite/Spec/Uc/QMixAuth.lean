import Sylvanite.Spec.Uc.QAuth
/-!
A filter for clients that load any key. A response reaches a session under the reference of an
honestly generated key only if the server that made the key gave it for the session's tag and
prefix. This holds however the client got the key, so a relay that offers another server's key over
its own channel is excluded, and also after a compromise: only the key leaks, and the server and
the channel stay honest. A dropped response shows and changes nothing; authentication that is
checked only after Finalize is not modelled. Everything else passes.
-/
namespace Sylvanite.Final.Uc
open Model
variable {Q Leak α : Type} {R : Q → Type} (S : Scheme Q R Leak) {M : Model Q R} {free : Q → Prop}

def Channel.blocks (c : Channel) : Call free → Bool
  | .cli (.finish j resp) => c.sessions[j]?.join.any fun e => some e.1 ∈ c.refs ∧ (e, resp) ∉ c.sent
  | _ => false

def Channel.guard : ∀ q : Call free, Channel → Env M free Leak (q.Ans R Leak × Channel)
  | .cli (.finish j resp), c => if c.blocks (free := free) (.cli (.finish j resp)) then pure (([], none), c)
      else (·, c) <$> call (RG := Call.Ans R Leak) (.cli (.finish j resp))
  | q, c => (fun r => (r, c.note S q r)) <$> call (RG := Call.Ans R Leak) q

def guarded (Z : Env M free Leak α) : Env M free Leak α := Prod.fst <$> wrap (Channel.guard S) Z {}

end Sylvanite.Final.Uc
