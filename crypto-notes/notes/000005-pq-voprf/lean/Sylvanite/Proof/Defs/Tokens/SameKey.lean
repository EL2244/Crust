import Sylvanite.Spec.Tokens.Stored
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.Machine
import Sylvanite.Spec.Tokens.Lists
/-! Clients that are given consistent lists (`Keys.Common`) blind under the same key. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Runs
open machine Impl Impl.Tok

variable (c : ℕ → accept.Config) (l : (objects c).Log)

/-- At some point object `i` is in the state `o`. -/
def Visits (i : ℕ) (o : Run) : Prop := ∃ r, r <:+ l ∧ after (c i) ((objects c).moves r i) = some o

/-- At some point object `i` calls Blind, and its state is then `o`. -/
def Blinds (i : ℕ) (o : Run) : Prop := Visits c l i o ∧ ∃ xs tag, o.act = .Blind xs tag

/-- An object of type `k` that accepts a list only at a reading at which `Read` allows it. -/
structure User (k : U16) (Read : directory.Directory → ℕ → Prop) (i : ℕ) : Prop where
  ok : accept.config_ok (c i) = .ok true
  kind : (c i).kind.value = k
  given : ∀ o d, Visits c l i o → Uses (c i) o d → Read d.listed o.now.val

/-- `e` is in `S`, and it is the key that the object holds and names in every input. -/
def Under (S : directory.Entry → Prop) (o : Run) (e : directory.Entry) : Prop :=
  S e ∧ held o.hist = some (bytesV e.key.val) ∧ ∀ ids, asked o.act = .blind ids → ∀ x ∈ ids, x = sha256 (bytesV e.key.val)

/-- With consistent lists, two calls of Blind by clients of one type, in periods that start at the same reading, are
under the same key if the tokens of the first end more than `lag` after the second reading. Equal periods of at least
`lag` give this. -/
def SameKey : Prop :=
  ∀ w lag k Read S c l i o c' l' i' o', Keys.Common w lag k Read S → User c l k Read i → User c' l' k Read i' →
    Blinds c l i o → Blinds c' l' i' o' → begun (c i) o = begun (c' i') o' → o'.now.val + lag < till (c i) o →
    ∃ e, Under S o e ∧ Under S o' e

end Sylvanite.Tok.Runs
