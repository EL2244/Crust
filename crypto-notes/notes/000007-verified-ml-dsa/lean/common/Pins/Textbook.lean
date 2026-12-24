import Signer.Stmt
import Fips.Sign
/-! Unforgeability under chosen messages for Algorithms 6 to 8, as in a textbook: one key, an oracle for hashes and one for signatures. -/
namespace MlDsa.Textbook
open Skel Signer
open Problems (Y bytesOf unifT)

/-- A query is a point of the oracles, or a message with a value of rnd. -/
abbrev Adv := Bytes → Prog (XQ ⊕ Octets × Seed) (Y ⊕ Bytes) (Octets × Octets)
def answer (sk : Bytes) (L : List (Bytes × Bytes)) : XQ ⊕ Octets × Seed → Orc ((Y ⊕ Bytes) × List (Bytes × Bytes))
  | .inl p => .ask p fun y => .ret (.inl y, L)
  | .inr (M, rnd) => (Fips.sign sk M.nat (bytesOf rnd)).map fun σ => (.inr (σ.getD []), (M.nat, σ.getD []) :: L)
noncomputable def game (strong : Bool) (A : Adv) : Orc Bool := .coin (unifT Seed) fun ξ => do
  let some (pk, sk) ← Fips.keyGen (bytesOf ξ) | return false
  let ((M, σ), L) ← (A pk).via (answer sk) []
  return (← Fips.verify pk M.nat σ.nat) = some true ∧ ∀ e ∈ L, e.1 = M.nat → strong ∧ e.2 ≠ σ.nat
noncomputable def succ (strong : Bool) (A : Adv) : Rat := ((game strong A).run (lazy (FinSum.univ Y)) []).Pr (·.1)
/-- Costs: queries to the oracles, signing queries, and messages of more than 2^31 bytes. -/
def hashes : XQ ⊕ Octets × Seed → Nat := Sum.elim (fun _ => 1) fun _ => 0
def signs : XQ ⊕ Octets × Seed → Nat := Sum.elim (fun _ => 0) fun _ => 1
def long : XQ ⊕ Octets × Seed → Nat := Sum.elim (fun _ => 0) fun m => if m.1.length ≤ 2 ^ 31 then 0 else 1

/-- The public part of the reply in an answer. -/
def said : Ans → Bytes
  | .seen l => (l.findSome? fun | .reply a _ => some a | _ => none).getD []
  | .y _ => []
/-- The same adversary in the game on calls: it names x with each command and reads only the replies. -/
def plays {X : Type} (x : X) (quick : Bool) (A : Adv) : Prog (Cmd × X) Ans Forgery :=
  .ask (.make, x) fun a => ((A (said a)).via (fun (_ : Unit) q => match q with
    | .inl p => .ask (.xof p, x) fun | .y y => .ret (.inl y, ()) | _ => Prog.fail
    | .inr (M, rnd) => .ask (.sign 0 quick false M rnd, x) fun a => .ret (.inr (said a), ())) ()).map fun o => (0, o.1)
end MlDsa.Textbook
