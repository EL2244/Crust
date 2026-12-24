import Refine.RimeOpen.Statement.Judge
import Refine.RimeOpen.Statement.Keys
/-! # The coordinator convicts no honest signer

This claim speaks of the translated calls inside the crate's face alone, at all streams of the hashes. It is read with Statement/Judge, since a
coordinator that names nobody would meet it too. A signer and the coordinator hold the same view and public values of a key.
The adversary chooses the fresh bytes, the salts, the message, the audits and the values of all other signers. The caller
has three duties, which these calls do not enforce:
* The signer gets the request that the coordinator makes for it, and the coordinator gets the reply to that request,
  unchanged and in turn. These calls bind no reply to its request, so a reply of another session convicts its sender.
  Statement/Face says how the public calls take over these duties, but for bytes that stand under the head that is due.
* A signer with no reply is named silent before the next call, or its value is the empty string. The calls begin and split_reply take no session, so there its value is the empty string.
* In the order for two signers, revealed gets the seed of the pad that request_pair got (it gives the result of pair_request, by Host.Notes).
Rime.noFraming covers replays in the model, for the order of three rounds, on typed oracles and with a hash of the request
in each reply. Its bound is not carried to the code. A suspect can be honest, and no clause bounds that.
The claim covers OpenSession alone. It says nothing of the party that key generation names on its signed entry. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type} [rime.Ext]
variable (x : session.Signer) (y : group.Group) (i : Fin ℓ.n) (S : SignerSet (G φ κ))

/-- An offer of x with its handle, from Offer or from a Commit on an earlier offer. -/
inductive Offered : open.OpenOffer → Bytes → Prop
  | first {f o m} : open.Signer.open_offer x f = ok (.Ok (o, m)) → Offered o (bytes m.val)
  | next {o h b f c o' m} : Offered o h → open.Signer.open_commit x o b f = ok (.Ok (c, o', m)) →
      Offered o' ((bytes m.val).drop (m.length - 64))
/-- The string of v at the place of party j among the signers. -/
abbrev slot (v : List (alloc.vec.Vec U8)) (j : Fin ℓ.n) : Bytes := entry v (listOf S.1) j
def Begins (hds : Slice (alloc.vec.Vec U8)) (r : Res (OpenSession × alloc.vec.Vec (alloc.vec.Vec U8))) : Prop :=
  ∃ s salts, s.val = setNo S.1 ∧ (∀ h ∈ hds.val, Room h.val.length) ∧ OpenSession.begin y s hds salts = ok r
def Asks (z z' : OpenSession) (b : Slice U8) : Prop := ∃ ctx msg aud req, Room (msg : Slice U8).length ∧
  OpenSession.reveal z y ctx msg aud = ok (.Ok req, z') ∧ bytes b.val = slot S req.val i
/-- Two signers: the coordinator joins the value own to the request, and x answers both Reveal and Sign with out. -/
def Answers (z z' : OpenSession) (c : open.OpenCommitted) (own : Slice U8) (out : alloc.vec.Vec U8) : Prop :=
  ∃ b l b' q other id s e e', Asks y i S z z' b ∧ Room b.length ∧ OpenSession.pair_request z' y l b own = ok (.Ok b') ∧
    open.Signer.read_open_pair x c b'.deref = ok (.Ok (q, other)) ∧ open.Signer.open_reveal_and_sign x q id s e e' other.deref = ok (.Ok out)
/-- A call out of turn, with another count of values, or with a context above 255 bytes. -/
def Declines (z z' : OpenSession) : Prop := (∃ v, OpenSession.committed z y v = ok (.Err .Refused, z') ∨
    OpenSession.revealed z y v = ok (.Err .Refused, z') ∨ OpenSession.signed z y v = ok (.Err .Refused, z')) ∨
  ∃ ctx msg aud, Room (msg : Slice U8).length ∧ OpenSession.reveal z y ctx msg aud = ok (.Err .Refused, z')
/-- What the signer holds, and the reply that is on its way. In the order for two signers both replies come at once, after
the value own of the signer beside the coordinator. -/
inductive Owes
  | commit (c : open.OpenCommitted) (m : Bytes) | idle (c : open.OpenCommitted) | reveal (w : open.OpenRevealed) (m : Bytes)
  | both (own m m' : Bytes) | sign (m : Bytes)
/-- A session in which x is party i and has answered each request so far. -/
inductive Seated : OpenSession → Owes → Prop
  | begin {o h hds z req b f c o' m} : Offered x o h → Begins y S hds (.Ok (z, req)) → bytes (b : Slice U8).val = slot S req.val i →
      open.Signer.open_commit x o b f = ok (.Ok (c, o', m)) → Seated z (.commit c (bytes m.val))
  | silent {z w q z'} : Seated z w → OpenSession.silent z q = ok z' → Seated z' w
  | refused {z w z'} : Seated z w → Declines y z z' → Seated z' w
  | committed {z c m v out z'} : Seated z (.commit c m) → slot S v.val i = m → OpenSession.committed z y v = ok (.Ok out, z') →
      Seated z' (.idle c)
  | reveal {z c z' b q id s e e' w m} : Seated z (.idle c) → Asks y i S z z' b → open.Signer.read_open_reveal x c b = ok (.Ok q) →
      open.Signer.open_reveal x q id s e e' = ok (.Ok (w, m)) → Seated z' (.reveal w (bytes m.val))
  | revealed {z w m v req z' b m'} : Seated z (.reveal w m) → slot S v.val i = m → OpenSession.revealed z y v = ok (.Ok req, z') →
      bytes (b : Slice U8).val = slot S req.val i → open.Signer.open_sign x w b = ok (.Ok m') → Seated z' (.sign (bytes m'.val))
  | pair {z c z' own out j m m'} : Seated z (.idle c) → Answers x y i S z z' c own out →
      OpenSession.split_reply j out.deref = ok (.Ok (m, m')) → Seated z' (.both (bytes own.val) (bytes m.val) (bytes m'.val))
  | paired {z own m m' v req z'} : Seated z (.both own m m') → slot S v.val i = m → (∀ j ∈ S.1, j ≠ i → (slot S v.val j).take 48 = own.take 48) →
      OpenSession.revealed z y v = ok (.Ok req, z') → Seated z' (.sign m')
/-- A session after any calls. The flag says that party i was named silent. -/
inductive Begun : OpenSession → Bool → Prop
  | begin {hds z req} : Begins y S hds (.Ok (z, req)) → Begun z false
  | silent {z a q z'} : Begun z a → OpenSession.silent z q = ok z' → Begun z' (a || q.val.testBit i.val)
  | committed {z a v r z'} : Begun z a → OpenSession.committed z y v = ok (r, z') → Begun z' a
  | reveal {z a ctx msg aud r z'} : Begun z a → Room (msg : Slice U8).length → OpenSession.reveal z y ctx msg aud = ok (r, z') → Begun z' a
  | revealed {z a v r z'} : Begun z a → OpenSession.revealed z y v = ok (r, z') → Begun z' a
  | signed {z a v r z'} : Begun z a → OpenSession.signed z y v = ok (r, z') → Begun z' a
def Spared (r : Res α) (j : Fin ℓ.n) : Prop := ¬ Refuses r (.party (j.val + 1))
/-- No call convicts party i on its own handle or reply, on silence or on the value of another. The clauses on two signers have content
at the lines with two signers alone. -/
structure Fair : Prop where
  begin : ∀ o h hds r, Offered x o h → slot S hds.val i = h → Begins y S hds r → Spared r i
  committed : ∀ z c m v, Seated x y i S z (.commit c m) → slot S v.val i = m → OpenSession.committed z y v ⦃ r _ => Spared r i ⦄
  revealed : ∀ z w m v, Seated x y i S z (.reveal w m) → slot S v.val i = m → OpenSession.revealed z y v ⦃ r _ => Spared r i ⦄
  paired : ∀ z own m m' v, Seated x y i S z (.both own m m') → slot S v.val i = m → OpenSession.revealed z y v ⦃ r _ => Spared r i ⦄
  beside : ∀ z w m l (b own : Slice U8), Seated x y i S z (.reveal w m) → bytes own.val = m → Room b.length → l.val = i.val + 1 →
    OpenSession.pair_request z y l b own ⦃ r => Spared r i ⦄
  split : ∀ z c z' own out j, Seated x y i S z (.idle c) → Answers x y i S z z' c own out → OpenSession.split_reply j out.deref ⦃ r => Spared r i ⦄
  signed : ∀ z m v, Seated x y i S z (.sign m) → slot S v.val i = m → OpenSession.signed z y v ⦃ r _ => Spared r i ⦄
  silent : ∀ z v, Begun y i S z true → OpenSession.committed z y v ⦃ r _ => Spared r i ⦄ ∧
    OpenSession.revealed z y v ⦃ r _ => Spared r i ⦄ ∧ OpenSession.signed z y v ⦃ r _ => Spared r i ⦄ ∧
    ∀ l (b own : Slice U8), Room b.length → OpenSession.pair_request z y l b own ⦃ r => Spared r i ⦄
  empty : (∀ hds r, slot S hds.val i = [] → Begins y S hds r → Spared r i) ∧
    (∀ z a v, Begun y i S z a → slot S v.val i = [] → OpenSession.committed z y v ⦃ r _ => Spared r i ⦄ ∧
      OpenSession.revealed z y v ⦃ r _ => Spared r i ⦄ ∧ OpenSession.signed z y v ⦃ r _ => Spared r i ⦄) ∧
    ∀ l (b : Slice U8), b.val = [] → OpenSession.split_reply l b ⦃ r => Spared r i ⦄ ∧
      ∀ z a (q : Slice U8), Begun y i S z a → Room q.length → OpenSession.pair_request z y l q b ⦃ r => Spared r i ⦄
  others : ∀ (l : U16) (b own : Slice U8), l.val ≠ i.val + 1 → OpenSession.split_reply l b ⦃ r => Spared r i ⦄ ∧
    ∀ z a, Begun y i S z a → Room b.length → OpenSession.pair_request z y l b own ⦃ r => Spared r i ⦄
/-- For each line, where each signature that ML-DSA-87 returns verifies. -/
def Fairness : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ), Computes φ O →
  (∀ k c m r s, φ.sign k c m r = some s → φ.verify (φ.pub k) c m s) →
  ∀ (p : Description (G φ κ)) (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    ∀ s (b b' : Slice U8) r r' x y (i : Fin ℓ.n) j, IsRecord p (bytes b.val) r → IsRecord p (bytes b'.val) r' →
      r.view = r'.view → r.publicValues = r'.publicValues → session.Signer.recover s d b = ok (.Ok x) →
      group.group d b' = ok (.Ok y) ∨ session.Signer.group x = ok y → session.Signer.party x = ok j → j.val = i.val + 1 →
      ∀ S : SignerSet (G φ κ), Fair x y i S
end Rime.Tie.OpenTie
