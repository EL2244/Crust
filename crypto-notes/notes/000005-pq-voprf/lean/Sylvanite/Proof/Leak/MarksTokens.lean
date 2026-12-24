import Sylvanite.Spec.Lemmas.Traced.MarksTokens
import Meta.Decl
import Meta.Instrument
import Sylvanite.Proof.Leak.Passwords
import Sylvanite.Proof.Leak.TokensOprf
import Sylvanite.Proof.Leak.Bridge
import Sylvanite.Proof.Leak.Marks
import Sylvanite.Proof.Impl.Tokens.Record
/-!
Simp lemmas for what the token layer declassifies: `pubs` of `Tr.call`, of `Tr.pre`, and of `Tr.seq` over an `ok`
value.
-/
open Aeneas Aeneas.Std Result sylvanite_tokens sylvanite_core.Shipped

namespace Sylvanite.LeakCode.Tokens
open Impl Leak Leak.Of.sylvanite_tokens Classical

@[simp] theorem pubs_call (t) : pubs (Tr.call t) = pubs t := by simp [Tr.call, pubs]
@[simp] theorem pubs_pre (p t) : pubs (Tr.pre p t) = pubs p ++ pubs t := pubs_append _ _
@[simp] theorem pubs_seq {α} (t) (a : α) (u) : pubs (Tr.seq t (ok a) u) = pubs t ++ pubs (u a) := by simp [Tr.seq]
end Sylvanite.LeakCode.Tokens
