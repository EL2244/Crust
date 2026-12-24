import Moulin.Statement.Pick
import Common.Tools.Calls
/-! # The pick makes 32 calls of the hash -/
noncomputable section
namespace MoulinUnaided
open Common Moulin Prog.Calls

theorem calls_pick {Q : Type} {R : Q → Type} {c : Q → Bool} {hash : Bytes → Prog Q R Out} {a : ℕ} (h : ∀ x, (hash x).Calls c a)
    (A : Mat) (mu : Bytes) (w : Digits) : (pick hash A mu w).Calls c (32 * a) :=
  bind_le (Prog.Calls.each fun _ => (h _).map) (fun _ => bind (Prog.Calls.each fun _ => (h _).map) fun _ => pure _ 0) (by omega)
end MoulinUnaided
