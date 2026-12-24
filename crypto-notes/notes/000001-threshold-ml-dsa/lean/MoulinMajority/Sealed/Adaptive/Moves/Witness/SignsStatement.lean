import MoulinMajority.Sealed.Adaptive.Moves.Witness
import MoulinMajority.Sealed.OnBytes.Moves.Witness.SignsStatement
import MoulinMajority.Adaptive.Witness.Copy
/-! # A run on bytes that makes a key, moves it and signs, across falls

In the proof the run is that of `Sealed/OnBytes/Moves/Witness/SignsStatement`, carried over by `Same`. Three machines make a key, three others receive it, prepare a plain batch and sign an approved message. All six say bytes in
the steps 0 to 4 of the resharing, and the first store of the new sharing in the record comes after these steps of all machines that have not fallen by then. One machine of each committee may fall, before any move. From then on the
network runs its code on what the fall showed. All three signers are needed, so after the fall of a signer the signature is formed from words that the network makes itself.

*Limits.* The witness is one list of moves at one table, with hedges and spare keys 0 and a KEM that never fails. A fallen machine keeps to its code. The caps of this setup are too small for `Fits` at the counts that the bounds ask, so the run
lies outside the premises of the bounds. The replies are fixed strings, which the claim does not tie to the words sent. In the proof the KEM shows its secrets, the approved string is empty, and the matrix A, the key, the nonce, the tags and most hashes
are 0, so the words of a fallen signer need no shown secret, and validity reads little more than the size of the words of round 6. H is constant, so the signature is valid on each message, and the last clause tests the goal
and not the layer. Some streams come from a chosen spare table. No packed batch occurs. No claim shows that honest runs sign at random tables, or at larger committees. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions hiding Given
open Shared.Games Moulin.Proof
variable {G : Setup} (T : Site) (K : MoulinMajority.Kem)

/-- Two committees of three machines at threshold 3, so that f = 1, with the caps of the static run. -/
abbrev six : Setup := ⟨3 * 2, 64, 1, 1, 1, 32, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32⟩
/-- The network makes the moves of the list, which it numbers from n on. Machine i falls before move F i. This gives the words, each with its machine. -/
def relaying (F : Party G → Option ℕ) : ℕ → List (Party G × (Command (types G Unit) ⊕ Bid)) → Net T K G (List (Party G × Said G))
  | _, [] => pure []
  | n, x :: l => do
    falls T K F n
    let w ← (.ask (.step x.1 0 x.2) fun y => .ret (y.elim {} (·.1)) : Net T K G (Said G))
    ((x.1, w) :: ·) <$> relaying F (n + 1) l
/-- Among the words w, machine i said the bytes y in its step number n on the task t under the identifier rid. -/
def Heard (w : List (Party G × Said G)) (i : Party G) (t : Task G) (rid : Dig) (n : ℕ) (y : Bytes) : Prop := ∃ u, (i, u) ∈ w ∧ u.mark = some (t, rid, n) ∧ u.word = .octets y
/-- Whichever machine of each committee falls, and before whatever move, the run ends within the budget, the caps and the trust. The new sharing comes from the move, in which all six machines speak.
Its sessions are the key generation, the resharing and the batch. The machines that stand keep
points of two lines with one value at 0. The signature is formed from the words of rounds 2 and 6 of the phase, and is valid on the approved message, which is excused. On another message it wins the goal on forgery.
A signer that falls before move k shows a live process of the batch after nine steps. -/
def SignsAfterMove : Prop := ∃ (T : Site) (K : MoulinMajority.Kem) (o : Tables six) (x : _) (l : List _) (key key' : MoulinMajority.KeyInfo) (msg msg' : Bytes) (rid : Dig) (σ : Sig) (a a' : ℕ → Vals) (k : ℕ),
  six.Fit ∧ T.Even K ∧ K.fail = 0 ∧ key.committee = 0 ∧ key'.committee = 1 ∧ (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ a 0 = a' 0 ∧ k < l.length ∧
  ∀ F, six.Bears {i | (F i).isSome} → ∃ w z, (w, z) ∈ outcomes o (Prod.fst <$> (relaying T K F 0 l).serve (acting T K) fun _ => none) (opening T K 0 0 x) ∧
    let c := (asRead z).log; let t : Task six := .batch (six.members 1) key'.up 4
    (∃ r, Handover c key.up key'.up r ∧ ∀ i, ∀ n < 5, ∃ y, Heard w i (handed six key.up) r n y) ∧
    (∀ i, z.log.Corrupt i ↔ ∃ n ∈ F i, n < l.length) ∧ (∀ i ∈ six.members 1, F i = some k → ∃ b ∈ (z.state i).2.procs 2, b.proc.t = t ∧ b.proc.live ∧ b.proc.age = 9) ∧
    Budget c ∧ Capped c ∧ ¬ Twice (asRead z) ∧ Stored c key.up ∧ Stored c key'.up ∧ (∀ t' r, Ran c t' r → t' = born six ∨ t' = handed six key.up ∨ t' = t) ∧
    (∀ i ∈ six.members 0 \ fallen z, Keeps (asRead z) i key.up (· = curve 1 a (six.point i))) ∧ (∀ i ∈ six.members 1 \ fallen z, Keeps (asRead z) i key'.up (· = curve 1 a' (six.point i))) ∧
    (∃ w₂ w₆, (∀ i ∈ six.members 1, Heard w i t rid 20 (w₂ i) ∧ Heard w i t rid 24 (w₆ i)) ∧
      fixed (fun y => o (.inl y)) (MoulinMajority.Sealed.OnBytes.Moves.Making.finish (G := six.static ∅) (.batch (six.members 1) key' 4) key' msg w₂ w₆) = .pure (some σ)) ∧
    Excused c key.up msg ∧ fixed o ((onBytes T K six).verify z.log.pub (key.rho, high key.t) msg σ) = .pure True ∧ fixed o (judge T K forged (key'.up, msg', σ) z) = .pure True
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
