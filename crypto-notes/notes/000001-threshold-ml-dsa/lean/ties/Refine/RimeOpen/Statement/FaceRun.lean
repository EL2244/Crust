import Refine.RimeOpen.Statement.Face
/-! # Runs of the public coordinator convict no honest signer

This claim speaks of the public calls alone, at all streams of the hashes, over any number of batches on one coordinator. Party i runs the public signer x on
the key of the coordinator. The adversary chooses the list, the order of the calls, names, salts, fresh bytes, messages, audits, approvals and the bytes of all
other links. Party i answers a request of the coordinator or leaves it unanswered, and it can lose its state at any time. The premises of Fairness hold,
messages and replies to Offer leave room, and all calls on the key take one value of the group. One more premise is left to the host and the hash: bytes from
the link of party i that answer the due request (by the call answers) are the reply that x gave to this request, at the call that is judged and at each earlier
call of its batch that passed. It fails where two heads meet, where another party can write on this link, or where x answers from the state of another batch
with the same handle (a copied state, or fresh bytes used twice). After such bytes pass a call, the claim is silent until the batch ends. No claim derives this
premise from an authenticated link or gives its chance.

The claim is read with Statement/Face, which fixes answers, the heads and each result, since a coordinator that refuses each call or names nobody would meet
it too. It covers the coordinator's results alone. A suspect can be honest and also goes to the end of
the list, and no clause bounds that. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.open_link (OpenSigner OpenCoordinator)
variable {ℓ : Line} [rime.Ext] (x : OpenSigner) (y : group.Group) (i : Fin ℓ.n)

/-- An offer of x, from Offer or from a Commit on an earlier offer. -/
inductive Offers : open.OpenOffer → Prop
  | first {q f o m} : x.offer q f = ok (.Ok (o, m)) → Offers o
  | next {o q f c o' m} : Offers o → x.commit o q f = ok (.Ok (c, o', m)) → Offers o'
/-- What x holds for the open batch, and its reply m to the request that is due. Early follows a Reveal value that request_pair took. -/
inductive Seat
  | mute | offer (m : Text) | commit (c : open.OpenCommitted) (m : Text) | idle (c : open.OpenCommitted)
  | reveal (w : open.OpenRevealed) (m : Text) | early (w : open.OpenRevealed) | both (m : Text) | sign (m : Text)
def Seat.reply : Seat → Option Text
  | .offer m | .commit _ m | .reveal _ m | .both m | .sign m => some m | _ => none
def Seat.committed : Seat → Seat | .commit c _ => .idle c | _ => .mute
def Seat.shown : Seat → Seat | .reveal w _ => .early w | _ => .mute
/-- x answers a request of a step from the state that it holds, or it does not. -/
inductive Hears : Seat → host.Step → Bytes → Seat → Prop
  | mute {s step q} : Hears s step q .mute
  | waits {c q} : Hears (.idle c) .Reveal q (.idle c)
  | offer {s q f o m} : x.offer q f = ok (.Ok (o, m)) → Hears s .Offer (bytes q.val) (.offer m)
  | commit {s o q f c o' m} : Offers x o → x.commit o q f = ok (.Ok (c, o', m)) → Hears s .Commit (bytes q.val) (.commit c m)
  | reveal {c q p id n e e' w m} : x.read_reveal c q = ok (.Ok p) → x.reveal p id n e e' = ok (.Ok (w, m)) →
      Hears (.idle c) .Reveal (bytes q.val) (.reveal w m)
  | pair {c q p id n e e' m} : x.read_pair c q = ok (.Ok p) → x.reveal_and_sign p id n e e' = ok (.Ok m) → Hears (.idle c) .Pair (bytes q.val) (.both m)
  | sign {w m' q m} : x.sign w q = ok (.Ok m) → Hears (.reveal w m') .Sign (bytes q.val) (.sign m)
  | last {w q m} : x.sign w q = ok (.Ok m) → Hears (.early w) .Sign (bytes q.val) (.sign m)
/-- The string of v at the place of party i among the signers, or the empty string if it is no signer. -/
def At (k : OpenCoordinator) (v : List Text) (b : Bytes) : Prop := ∃ n, k.signers = ok n ∧ b = entry v (listOf (parts ℓ n)) i
/-- If the bytes b answer for party i, they are its reply. -/
def Comes (k : OpenCoordinator) (s : Seat) (b : Bytes) : Prop :=
  ∀ (l : U16) (c : Slice U8), l.val = i.val + 1 → bytes c.val = b → k.answers y l c = ok true → ∃ m ∈ s.reply, bytes m.val = b
def Brought (k : OpenCoordinator) (s : Seat) (v : Slice Text) : Prop := ∀ b, At i k v.val b → Comes y i k s b
def Roomy (v : Slice Text) : Prop := ∀ b ∈ v.val, Room b.val.length
/-- Some call on any bytes gives the refusal e and leaves k'. -/
def Fails (k : OpenCoordinator) (e : rime.Abort) (k' : OpenCoordinator) : Prop :=
  (∃ names, k.offer y names = ok (.Err e, k')) ∨ (∃ v salts, Roomy v ∧ k.begin y v salts = ok (.Err e, k')) ∨
  (∃ v, k.committed y v = ok (.Err e, k') ∨ k.revealed y v = ok (.Err e, k') ∨ k.signed y v = ok (.Err e, k')) ∨
  (∃ ctx msg aud, Room ((msg : Slice U8).length + 2 ^ 22) ∧ k.reveal y ctx msg aud = ok (.Err e, k')) ∨ ∃ l b, k.request_pair y l b = ok (.Err e, k')
/-- Some call on any bytes leaves k'. -/
def Moves (k k' : OpenCoordinator) : Prop := (∃ e, Fails y k e k') ∨
  (∃ names out, k.offer y names = ok (.Ok out, k')) ∨ (∃ v salts out, Roomy v ∧ k.begin y v salts = ok (.Ok out, k')) ∨
  (∃ v, k.committed y v = ok (.Ok (), k') ∨ (∃ out, k.revealed y v = ok (.Ok out, k')) ∨ ∃ sig, k.signed y v = ok (.Ok sig, k')) ∨
  (∃ ctx msg aud out, Room ((msg : Slice U8).length + 2 ^ 22) ∧ k.reveal y ctx msg aud = ok (.Ok out, k')) ∨ ∃ l b out, k.request_pair y l b = ok (.Ok out, k')
/-- The coordinators that public calls on any bytes reach from new. -/
inductive Reach : OpenCoordinator → Prop
  | new {order k} : OpenCoordinator.new y order = ok (.Ok k) → Reach k
  | forget {k p k'} : Reach k → k.forget p = ok k' → Reach k'
  | call {k k'} : Reach k → Moves y k k' → Reach k'
  | foreign {k y' e k'} : Reach k → (y' : group.Group).gid ≠ y.gid → Fails y' k e k' → Reach k'
/-- The runs from a coordinator with no open batch, with the seat of party i. -/
inductive Attends : OpenCoordinator → Seat → Prop
  | start {k} : Reach y k → k.is_open = ok false → Attends k .mute
  | drop {k s} : Attends k s → Attends k .mute
  | forget {k s p k'} : Attends k s → k.forget p = ok k' → Attends k' s
  | offer {k s names out k' q s'} : Attends k s → k.offer y names = ok (.Ok out, k') → At i k out.val q → Hears x s .Offer q s' → Attends k' s'
  | begin {k s v salts out k' q s'} : Attends k s → Roomy v → k.begin y v salts = ok (.Ok out, k') → At i k out.val q → Hears x s .Commit q s' →
      Attends k' s'
  | committed {k s v k'} : Attends k s → Brought y i k s v → k.committed y v = ok (.Ok (), k') → Attends k' s.committed
  | reveal {k s ctx msg aud out k' q s'} : Attends k s → Room ((msg : Slice U8).length + 2 ^ 22) → k.reveal y ctx msg aud = ok (.Ok out, k') →
      At i k out.val q → Hears x s .Reveal q s' → Attends k' s'
  | beside {k s l b out k'} : Attends k s → (l : U16).val = i.val + 1 → Comes y i k s (bytes (b : Slice U8).val) →
      k.request_pair y l b = ok (.Ok out, k') → Attends k' s.shown
  | pair {k s l b out k' s'} : Attends k s → (l : U16).val ≠ i.val + 1 → k.request_pair y l b = ok (.Ok out, k') →
      Hears x s .Pair (bytes out.val) s' → Attends k' s'
  | revealed {k s v out k' q s'} : Attends k s → Brought y i k s v → k.revealed y v = ok (.Ok out, k') → At i k out.val q → Hears x s .Sign q s' →
      Attends k' s'
  | signed {k s v sig k'} : Attends k s → k.signed y v = ok (.Ok sig, k') → Attends k' .mute
  | refused {k s k'} : Attends k s → Fails y k .Refused k' → Attends k' s
  | ended {k s e k'} : Attends k s → Fails y k e k' → e ≠ .Refused → Attends k' .mute
  | foreign {k s y' e k'} : Attends k s → (y' : group.Group).gid ≠ y.gid → Fails y' k e k' → Attends k' s
/-- Each call returns and does not convict party i, and in a batch the reply of party i answers. -/
structure Shielded (k : OpenCoordinator) (s : Seat) : Prop where
  offer : ∀ names, k.offer y names ⦃ r _ => Spared r i ⦄
  begin : ∀ v salts, Roomy v → Brought y i k s v → k.begin y v salts ⦃ r _ => Spared r i ⦄
  reveal : ∀ ctx (msg : Slice U8) aud, Room (msg.length + 2 ^ 22) → k.reveal y ctx msg aud ⦃ r _ => Spared r i ⦄
  pair : ∀ (l : U16) (b : Slice U8), (l.val = i.val + 1 → Comes y i k s (bytes b.val)) → k.request_pair y l b ⦃ r _ => Spared r i ⦄
  values : ∀ v, Brought y i k s v →
    k.committed y v ⦃ r _ => Spared r i ⦄ ∧ k.revealed y v ⦃ r _ => Spared r i ⦄ ∧ k.signed y v ⦃ r _ => Spared r i ⦄
  heard : ∀ m ∈ s.reply, s ≠ .offer m → ∀ l : U16, l.val = i.val + 1 → k.answers y l m.deref = ok true
/-- **No run convicts an honest signer**, under the premises at the head of this file, the one on its link among them. -/
def Attended : Prop := ∀ [rime.Ext] (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ), Computes φ O →
  (∀ k c m r s, φ.sign k c m r = some s → φ.verify (φ.pub k) c m s) →
  ∀ (p : Description (G φ κ)) (d : Slice U8), Names p → bytes d.val = paramsBytes (wire φ κ) p →
    ∀ s (b b' : Slice U8) r r' (x : OpenSigner) y (i : Fin ℓ.n) j, IsRecord p (bytes b.val) r → IsRecord p (bytes b'.val) r' →
      r.view = r'.view → r.publicValues = r'.publicValues → OpenSigner.recover s d b = ok (.Ok x) →
      group.group d b' = ok (.Ok y) ∨ x.group = ok y → x.party = ok j → j.val = i.val + 1 →
      ∀ k w, Attends x y i k w → Shielded y i k w
end Rime.Tie.OpenTie
