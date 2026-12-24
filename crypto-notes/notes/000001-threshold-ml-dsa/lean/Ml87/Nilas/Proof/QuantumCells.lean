import Ml87.Nilas.Statement.Quantum
import Ml87.Nilas.Proof.LowCalls
import Ml87.Nilas.Proof.Runs
import Ml87.ShortLived.Proof.QuantumLayer
-- A copy of `Nilas.Proof.QuantumCells` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Routines that answer calls of the oracles -/
noncomputable section
namespace Nilas.Layers
open Common Common.Hop Quantum ShortLived ShortLived.Layers Nilas.Plan Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out}

/-! ## Answers to calls -/
/-- An answer to each call of an oracle. Other moves are not read. -/
def onPoint {Q : Type} {R : Q → Type} (f : (x : Point I.PK P.b) → Prog Q R x.Ans) : (x : Move P I) → Prog Q R x.Reply
  | .point x => f x
  | .offer .. => pure (.error .state) | .open .. => pure (.error .state) | .commit _ => pure (.error .state)
  | .finish .. => pure (.error .state) | .reveal .. => pure (.error .state) | .answer .. => pure (.error .state)
  | .other .. => pure none | .corrupt _ => pure none
theorem ends_one {Q G : Type} {R : Q → Type} [AddCommGroup G] {o : Q → Bool} {enc : (x : Q) → R x → G} {x : Q} (h : o x)
    (f : R x → G) : Ends o enc (.ask x fun r => .ret (f r)) 2 :=
  ⟨h, (if_neg (by decide)).mpr ⟨one_lt_two, fun _ => trivial⟩⟩
theorem ends_two {Q G : Type} {R : Q → Type} [AddCommGroup G] {o : Q → Bool} {enc : (x : Q) → R x → G} {x : Q} (h : o x)
    {y : R x → Q} (h' : ∀ r, o (y r)) : Ends o enc (.ask x fun r => .ask (y r) fun s => .ret (enc _ s)) 2 :=
  ⟨h, (if_neg (by decide)).mpr ⟨one_lt_two, fun r => ⟨h' r, (if_pos rfl).mpr ⟨0, fun _ => by rw [zero_add]⟩⟩⟩⟩

variable (a : Rho × Mat)
variable (u : ℕ)
variable {u} {m : ℕ∞} {g : State P I}
end Nilas.Layers
