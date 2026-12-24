import MoulinMajority.Model.Bytes.UniformApprovals
/-! # The solver against ML-KEM in the combined claim, with a count that is linear in the messages

The last step of this solver makes a tag and a check for each two stored shares of one name. These calls reach one point
of Prf for each pair key. The same program, whose three lower layers repeat no call of a private oracle in the last step,
makes one such call for each pair key, beside at most 2,049 further calls and one for each report.

The claim is on the solver for many keys alone. Algorithms has the solver for one key and one ciphertext too. Only
the count of calls falls, from 2^161 to 2^120 at 2^73 messages: the program is the same, its look-ups and comparisons stay
quadratic, up to 2^161 steps as written, and the table keeps a whole answer of 2^25 bytes for each pair key, with no cap.
The calls in the game on ML-KEM are not marked here, and KemQueries counts them on the classical run. Counted has a program
with linear steps. -/
open MoulinMajority.ManyKeys MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.UniformRelay.Approved
open Classical Function Shared.Games Moulin.Proof Common
open MoulinMajority.OnBytes (End Play meeting front probed tested)
open Common (Layer)
open Common.Hop (Flat)
variable {G : Setup} {I Q α I' Q' β Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- Answers a repeated call of a private oracle from the answers T that it has got. -/
def memo : (y : Q' ⊕ Z) → Tab V → Prog (Q' ⊕ Z) (Two R' V) (Two R' V y × Tab V)
  | .inl x, T => .ask (.inl x) fun r => .ret (r, T)
  | .inr z, T => (T z).elim (.ask (.inr z) fun v => .ret (v, update T z (some v))) fun v => .ret (v, T)
/-- The layer L, whose last step repeats no call of a private oracle. -/
def noRepeat (L : Layer I R α I' R' β) : Layer I R α I' R' β :=
  { L with last := fun a s => Prod.fst <$> (L.last a s).serve memo fun _ => none }
/-- The layers of the solver. -/
abbrev kemOnce (k : Kit G) (level n : ℕ) := (meeting k (coordinator (G := G) n) OnBytes.Aim).comp ((Approvals.approvalLayer k fun o : End G => tested o.1).comp
  (noRepeat ((probed k level).comp ((safe k false).comp (toMany k)))))
/-- The solver is the run of these layers, which make at most 2^47 (N + 2) calls of their own for N messages. -/
def KemLinear : Prop := ∀ (G : Setup) (k : Kit G) (level n : ℕ), k.Ok → let L := kemOnce k level n
  (∀ A, (toMany k).run ((safe k false).run ((probed k level).run (front k n A))) = L.run A) ∧
  Counted L Play.isOra (fun _ => false) (fun _ => ()) (fun _ _ => True) (fun N => 2 ^ 47 * (N + 2)) ∧ Flat L.ν ∧ ∀ z, L.V z ∈ kinds
end MoulinMajority.UniformRelay.Approved
