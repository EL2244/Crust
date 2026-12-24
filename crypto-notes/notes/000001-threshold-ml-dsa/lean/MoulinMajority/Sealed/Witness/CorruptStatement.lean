import MoulinMajority.Sealed.Witness
import MoulinMajority.Witness.Spec.NonzeroKey
/-! # A witness for the sealed layer beside a corrupt signer

The network of `Sealed/Witness` carries a plain batch and an online phase among four parties to a valid signature within the budget, while
one signer is corrupt and the network runs the code of that machine itself. `Tested` holds the signature to the values that the signers send.

Limits. The witness chooses H, ExpandA, the hash of the tie weights, the streams of pairs and the dithers, so it bounds no chance from below. The corrupt signer follows
the code, on shares that the claim hands to it. The network names the audited candidates and hands in the word of reply 4. It does not
compute the public part of the nonce, but is handed a short pair that it adds to w and z. The claim does not ask that the word and the pair
be true, or that the signers hold shares of the short s of `Tested`, and a chosen nonce can cancel c s1 in value.

The proof's run is the one of `Witness/NonzeroKeyBeside`, with the true public part. The threshold is 3, and the corrupt party neither deals
nor rounds, so the three honest parties sign alone and fix
its entries. Pair keys, hedges and the streams with the corrupt party are 0, and the chosen streams do not depend on run keys. Each party
holds s1 mod q whole, the key opens mod P, the nonce is short, no hint is used, H is constant but for three points, and the matrix is a
multiple of the identity on five rows, so t1 shows s1. No copy, packed batch, handed tag or disclosure occurs, and the caps of `Fits` are not shown. -/
noncomputable section
namespace MoulinMajority.Sealed
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} (D : Form G V)

/-- As finish, with the pair x added to w and z in the place of the public part of the nonce. -/
def finishAt (t : Task G) (key : KeyInfo) (msg : Bytes) (x : Pair) (w₂ w₆ : Party G → Word G) : X (Option Sig) :=
  let line (w : Party G → Word G) := fit G.point t.parties t.f fun i => (w i).body.toCoordinator
  if (∀ i, w₆ i matches .clear ..) ∧ (line w₂).isSome ∧ (line w₆).isSome then do
    let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) msg
    let wt := enc' 14 fun k : Fin (6 * 256) => ((line w₂).getD 0 0 k).2 + Common.image A x k
    pure ((← pickOffset t.row hash A mu wt).map fun p =>
      Correct.assemble (key.pk A) wt p ((fun k : Fin (5 * 256) => ((line w₆).getD 0 0 k).2) + Correct.offset p.k + modq x.1))
  else pure none
/-- As onward, with finishAt in the last step. -/
def onwardAt (dec : Bytes → Inner G) (key : KeyInfo) (K N : ℕ) (extra : ℕ → Broadcast G) (r : Request (types G V)) (shown : Pair)
    (x : Dig × (Party G → Word G)) : Net D (Option Sig) := do
  let t : Task G := .batch univ key K
  let x ← relays D dec t extra (N - 1) 1 x
  let _ ← relay D dec t true {} x >>= relay D dec t false {}
  let _ ← each G.n fun i => tell D i 1 (.inl (.sign r))
  let w₂ ← toAll D 0 (fun _ => .sign 0 r) >>= pass D t false
  let w₆ ← pass D t true w₂ >>= pass D t false >>= pass D t false >>= pass D t false
  (finishAt t key r.msg shown w₂ w₆).via fun z => .ask (.oracle (.inl z)) .ret
/-- A batch of all machines with its online phase. -/
def networkAt (dec : Bytes → Inner G) (key : KeyInfo) (K N : ℕ) (extra : ℕ → Broadcast G) (r : Request (types G V)) (shown : Pair) :
    Net D (Option Sig) := do
  let (th, u, h) ← greet D (.batch univ key K)
  onwardAt D dec key K N extra r shown (th, ← toAll D 0 fun _ => .first u fun _ => h)
/-- The network runs the code of the corrupt machine c itself, on the store s. It keeps the processes and the numbers of the runs started. -/
def acting (c : Party G) (s : Store G) : (x : Threshold.Move (layered D)) → Desk G V × List ℕ → Net D (x.Reply × Desk G V × List ℕ)
  | .step i run x, d => if i ≠ c then .ask (.step i run x) fun y => .ret (y, d) else if x.isLeft ∧ run ∈ d.2 then pure (none, d) else
      (fun y => (some (y.1, []), y.2, if x.isLeft then run :: d.2 else d.2)) <$>
        ((d.1.step c D s.1 x).via (Want.real c s.2.1 s.2.2)).via fun z => .ask (.oracle z) .ret
  | x, d => .ask x fun y => .ret (y, d)
/-- Tests on the signature. H gives its hash c~ at one input of μ and w₁ alone, and each other such input gives a challenge that fails the
filter, so by hand a signer that answers has the challenge c of the signature. The vector c t1 2^13 passes 2^21 at some place, so by hand
the values of rounds 2 and 6 must make up for it, whatever short x is. Verify refuses the signature on each other message. For a short s
with the image t, it also refuses the response less c s1, less x, or less both. -/
def Tested (g : (z : Ora) → z.Ans) (key : KeyInfo) (msg : Bytes) (x : Pair) (σ : Sig) : Prop :=
  let A := g (.a key.rho); let c := sampleInBall (g (.h σ.ct))
  (∃! y : Bytes, y.length = 832 ∧ take 48 (g (.h y)) = σ.ct) ∧
    (∀ y : Bytes, y.length = 832 → take 48 (g (.h y)) ≠ σ.ct → ¬ Moulin.Proof.Filter (sampleInBall (g (.h (take 48 (g (.h y))))))) ∧ 2 ^ 21 < size (centred (scale c (scaleUp (high key.t)))) ∧
    (∀ m ≠ msg, Correct.Refused g (key.pk A) m σ.ct σ.z) ∧ ∃ s : Pair, Common.image A s = key.t ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
      ∀ l ≠ [], l.Sublist [modq x.1, scale c (modq s.1)] → Correct.Refused g (key.pk A) msg σ.ct (σ.z - l.sum)
/-- The network signs beside a corrupt signer that follows the code on the shares `given`, whatever the values of tags, hashes and streams
under seals are. The committee has as many corrupt parties as it bears, and the pair `shown` is short. -/
def SignsBesideCorrupt : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (o : _) (key : KeyInfo) (N : ℕ) (extra : _) (r : Request (types G Unit))
  (shown : Pair) (c : Party G) (given : Sessions.Shares G), G.Ok ∧ G.n = 4 ∧ G.corrupt = {c} ∧ G.f key.committee = 1 ∧ c ∈ r.signers ∧
  size shown.1 ≤ 3 ∧ size shown.2 ≤ 1 ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧ D.wire.Undoes dec ∧ ∀ o', Alike o o' →
  ∃ y ∈ (fixed o' ((model D).play G.corrupt fun x => (x.2 c).elim (pure none) fun s => Prod.fst <$>
      (networkAt D dec key 4 N extra r shown).serve (acting D c (given, s.1.2)) ({}, []))).support, Signed D o' key r y ∧
    ∀ σ ∈ y.1, Tested (fun z => o' (.inl z)) key r.msg shown σ
end MoulinMajority.Sealed
