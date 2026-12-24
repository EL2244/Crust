import Refine.MoulinSealedBound.AdaptiveMoves.Witness
import MoulinMajority.Sealed.Adaptive.Moves.Witness.SignsStatement
import MoulinMajority.Sealed.Adaptive.Moves.Witness.ShownStatement
/-! # A run of the code that signs after a move, and a KEM that shows its secrets

Both claims carry a witness on bytes to the code, and they keep its limits (`Sealed/Adaptive/Moves/Witness/SignsStatement` and `ShownStatement`).

*SignsAfterMove.* Three machines make a key, three others receive it, prepare a plain batch and sign an approved message. All six say bytes in the steps 0 to 4 of the resharing, and the first store of the new sharing in the record
comes after these calls of all machines that have not fallen by then. One machine of each committee may fall, before any call. Each call of the code returns, and the words of rounds 2 and 6 at the signers that
stand are words of the code. The words of a fallen signer come from the network, which runs the steps of the game on bytes on the memory that the fall shows. The run is one list of calls at one table, with hedges and spare keys 0 and a stand-in KEM that never fails. Its caps
are too small for the premises of the bounds. The replies are fixed strings, which the claim does not tie to the words sent. In the proof the matrix, the key, the nonce, the tags and most hashes are 0 and H is constant, so the signature is valid on each message, and the
last clause tests the goal and not the code. No packed batch, copy or key file occurs.

*KemShown* is a control. Under a KEM whose Decaps ignores its key, the network drives a key generation on the code with no fall, reads the secrets of all pairs from the ciphertexts of round 1, and computes the key by the steps of the game on bytes. It names one path for each
chosen table and bounds no chance. The key is fixed before the table, where a constant guess wins too, so the claim is on what this network computes. That the term for the KEM is needed follows by reading. -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Net Ready born handed bornParts hashAt Apart Chosen Unfailing Shifted six relaying acting Heard Shows spying Handover)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals curve)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table Task)
open MoulinMajority.Adaptive.Sessions (types)
open Refine.Moulin (Tables)
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup} {K : MoulinMajority.Kem}

/-- The code of machine i said the bytes y in its call number n on the task t under the identifier rid. -/
def Spoke (w : World K G) (i : Party G) (t : Task G) (rid : Dig) (n : ℕ) (y : Bytes) : Prop := ∃ run x u, .step i run x u [] ∈ w.log.events ∧ u.mark = some (t, rid, n) ∧ u.word = .octets y
/-- Whichever machine of each committee falls, and before whatever call, each call returns and the run ends within the budget, the caps and the trust. The new sharing comes from the move, in which all six machines speak. Its sessions are the key generation, the resharing and the batch.
The code of each machine that stands has stored
a point of one of two lines with one value at 0. The signature is formed from the words of rounds 2 and 6 of the phase, and is valid on the approved message, which is excused. On another message it wins the goal on forgery. At the fall of a signer before call k the
caller holds the process of the batch after nine steps. -/
def SignsAfterMove : Prop := System.Platform.numBits = 64 →
  ∃ (T : Site) (X : Tables) (e : _) (x : _) (l : List _) (key key' : MoulinMajority.KeyInfo) (msg msg' : Bytes) (rid : Dig) (σ : Sig) (a a' : ℕ → Vals) (k : ℕ),
  Suits T six X.K ∧ X.K.fail = 0 ∧ key.committee = 0 ∧ key'.committee = 1 ∧ (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ a 0 = a' 0 ∧ k < l.length ∧
  ∀ F, six.Bears {i | (F i).isSome} → ∃ u w, (u, w) ∈ outcomes T X e ((Prod.fst <$> (relaying T X.K F 0 l).serve (acting T X.K) fun _ => none).via lower) (opening X.K 0 0 x) ∧
    let t : Task six := .batch (six.members 1) key'.up 4
    w.broke = false ∧ (∃ r, Handover w.log key.up key'.up r ∧ ∀ i, ∀ n < 5, ∃ y, Heard u i (handed six key.up) r n y) ∧
    (∀ i, w.log.Corrupt i ↔ ∃ n ∈ F i, n < l.length) ∧ (∀ i ∈ six.members 1, F i = some k → ∃ s ∈ (w.bench i).procs 2, (label s).2 = (9, false)) ∧
    Budget w.log ∧ Capped w.log ∧ Stored w.log key.up ∧ Stored w.log key'.up ∧ (∀ t' r, Ran w.log t' r → t' = born six ∨ t' = handed six key.up ∨ t' = t) ∧
    (∀ i ∈ six.members 0 \ w.fallen, (key.up, curve 1 a (six.point i)) ∈ (kept (w.bench i)).map (·.2)) ∧ (∀ i ∈ six.members 1 \ w.fallen, (key'.up, curve 1 a' (six.point i)) ∈ (kept (w.bench i)).map (·.2)) ∧
    (∃ w₂ w₆, (∀ i ∈ six.members 1, (Heard u i t rid 20 (w₂ i) ∧ Heard u i t rid 24 (w₆ i)) ∧ (i ∉ w.fallen → Spoke w i t rid 20 (w₂ i) ∧ Spoke w i t rid 24 (w₆ i))) ∧
      fixed X.ora (MoulinMajority.Sealed.OnBytes.Moves.Making.finish (G := six.static ∅) (.batch (six.members 1) key' 4) key' msg w₂ w₆) = .pure (some σ)) ∧
    Excused w.log key.up msg ∧ fixed (spared X e) ((onBytes T X.K six).verify w.log.pub (key.rho, high key.t) msg σ) = .pure True ∧
    fixed (spared X e) ((forged (key'.up, msg', σ) w.read).via (T.oracle (fun _ => []) fun _ => [])) = .pure True
/-- The stand-in shows its secrets and suits the code. Under each KEM that does both, at the chosen tables, each call returns and the network names the key with no fall, within the budget, the caps and the trust. -/
def KemShown : Prop := (System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem), Ready G ∧ Suits T G K ∧ Shows K) ∧
  ∀ G, Ready G → ∀ g s B, InRange s → bits (G.params 0).row s = (true, true) → ∃ (A : Table G) (key : KeyInfo), Shifted B A ∧ ∀ (T : Site) (X : Tables), Suits T G X.K → Shows X.K →
    ∀ e S h x, let o := spared X e; Chosen T X.K o h x g A → Apart T X.K o x → Unfailing X.K (born G) o h x (bornParts G (hashAt T X.K o x 0)) →
      ∃ w, (.key key s, w) ∈ outcomes T X e ((spying T X.K).via lower) (opening X.K S h x) ∧ w.broke = false ∧ w.fallen = ∅ ∧
        fixed o ((exposed (.key key s) w.read).via (T.oracle (fun _ => []) fun _ => [])) = .pure True
end Refine.MoulinSealedBound.AdaptiveMoves
