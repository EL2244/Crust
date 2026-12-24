import Refine.RimeWider.Statement.Calls
import Refine.RimeWiderBound.Statement.Steps
import Rust.RimeWiderBound.Funs
/-! # The claims on the calls of bound sessions

Each claim says that the call returns on all incoming bytes, and it fixes the whole result, as in Refine.RimeWider.Statement.Calls.
The relations R are those of that file. -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Result Rust rime_wider
open Common hiding fixed

/-- The calls of labels/bound.rs return and compute the function h of φ under their labels. -/
structure Hashes [rime_wider.Bound] (φ : Fns) : Prop where
  offer : ∀ gid i k nm fresh, InArray φ (labels.bound.offer gid i k nm fresh) "offer"
    [bytes gid.val, le 2 i.val, bytes k.val, bytes nm.val, bytes fresh.val]
  token : ∀ gid i v S hds fresh, InArray φ (labels.bound.token gid i v S hds fresh) "bound-token"
    [bytes gid.val, le 2 i.val, bytes v.val, le 8 S.val, bytes hds.val, bytes fresh.val]
  session : ∀ gid mu S digests sum hds, InArray φ (labels.bound.session gid mu S digests sum hds) "bound-session"
    [bytes gid.val, bytes mu.val, le 8 S.val, bytes digests.val, bytes sum.val, bytes hds.val]
  gate : ∀ k ssid j l, InArray φ (labels.bound.gate k ssid j l) "gate" [bytes k.val, bytes ssid.val, le 2 j.val, le 2 l.val]
  cover : ∀ ssid j l x, InArray φ (labels.bound.cover ssid j l x) "cover" [bytes ssid.val, le 2 j.val, le 2 l.val, bytes x.val]

/-- The relations on the states that the option adds, each with the coordinator's name where the state keeps it. -/
structure States where
  (offered : named.bound.Offered → Offered × Bytes → Prop) (listed : named.bound.Committed → Listed × Bytes → Prop)
  (lead : named.bound.Session → Lead → Prop)
def next (R : Links) : keygen.bound.Next → Next → Prop
  | .Send x m, .send u b => R.run x u ∧ Same m b
  | .Done x r c, .done a r' c' => R.signer x a ∧ Same r r' ∧ Same c c'
  | _, _ => False
variable [rime_wider.Bound] (φ : Fns) (R : Links) (B : States)

/-- Records, the dealer, both Loads, key generation and CheckRecord. The relay goes on by its calls of the plain form. -/
structure KeyClaims : Prop where
  group : ∀ b : Slice U8, Served φ (plain (bytes b.val)) → named.bound.Group.read b ⦃ (Gives R.group · (readGroup φ (bytes b.val))) ⦄
  deal : ∀ x ρ (e : Values) s, IsRow x ρ → ρ ∈ nine → Fills φ ρ → named.bound.deal x e s
    ⦃ (Gives (fun r z => Same r.1 z.1 ∧ owned r.2.val = z.2) · (deal φ ρ.mark (owned e.val) (bytes s.val))) ⦄
  load : ∀ x ρ s i (record : Slice U8) (e : Values) (parcel : Slice U8), IsRow x ρ → ρ ∈ nine → Fills φ ρ →
    named.bound.Signer.load x s i record e parcel
      ⦃ (Gives R.signer · (load φ ρ.mark (bytes s.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄ ∧
    ∀ S, named.bound.Signer.load_checking x s i record e parcel S ⦃ (Gives (R.limited [setOf S.val]) ·
      (loadChecking φ (setOf S.val) ρ.mark (bytes s.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄
  untested : ∀ (x : params.Row) s i (record : Slice U8) (e : Values) (parcel : Slice U8), x.test = .None →
    named.bound.Signer.load x s i record e parcel = ok (.Err .Refused) ∧
      ∀ S, named.bound.Signer.load_checking x s i record e parcel S = ok (.Err .Refused)
  describe : ∀ x ρ (e : Values), IsRow x ρ → ρ ∈ nine → Fills φ ρ →
    keygen.bound.describe x e ⦃ (Gives Same · (describe φ ρ (owned e.val))) ⦄
  relay : ∀ d : Slice U8, Served φ (plain (bytes d.val)) → keygen.bound.relay d ⦃ (Gives R.relay · ((⟨·, []⟩) <$> read φ (bytes d.val))) ⦄
  start : ∀ s i (d : Slice U8) fresh, Served φ (plain (bytes d.val)) → keygen.bound.KeyGen.start s i d fresh
    ⦃ (Gives (Sends R.run) · (start φ (bytes s.val) i.val (bytes d.val) (bytes fresh.val))) ⦄
  reply : ∀ x u (b : Slice U8), R.run x u → u.d.bound →
    keygen.bound.KeyGen.on_reply x b ⦃ (Gives (Hears x (next R)) · (u.onReply φ (bytes b.val))) ⦄
  check : ∀ d record certificate : Slice U8, Served φ (plain (bytes d.val)) → keygen.bound.check_record d record certificate
    ⦃ (Gives R.group · (checkRecord φ (bytes d.val) (bytes record.val) (bytes certificate.val))) ⦄
  shows : ∀ x g, R.group x g → named.bound.Group.public_key x ⦃ (bytes ·.val = g.pk) ⦄ ∧
    named.bound.Group.id x ⦃ (bytes ·.val = g.gid φ) ⦄ ∧ named.bound.Group.row x ⦃ (IsRow · g.ρ.plain) ⦄

/-- A party that serves the sets in serves, with the inner step of Flag that its kind of Load gives it. -/
structure PartyClaims (x : party.Signer) (a : Signer) (inner : Revealed → Bytes → Except Why (Flagged × Bytes)) (serves : Parties → Prop) :
    Prop where
  shows : named.bound.Signer.id x ⦃ (bytes ·.val = a.g.gid φ) ⦄ ∧ named.bound.Signer.party x ⦃ (·.val = a.i) ⦄ ∧
    named.bound.Signer.cached x = x.cached
  onOffer : ∀ (b : Slice U8) fresh, named.bound.Signer.on_offer x b fresh
    ⦃ (Gives (Sends B.offered) · (onOffer φ a (bytes b.val) (bytes fresh.val))) ⦄
  onCommit : ∀ u o (b : Slice U8) fresh, B.offered u o → Fit φ a o.1.owner → u.awaits ⦃ (Same · (head 1 0 o.2)) ⦄ ∧
    named.bound.Signer.on_commit x u b fresh
      ⦃ (Gives (Hears u (Sends B.listed)) · (onCommit φ a serves o (bytes b.val) (bytes fresh.val))) ⦄
  onReveal : ∀ u l (b ctx msg : Slice U8), B.listed u l → Fit φ a l.1.c.owner →
    u.awaits ⦃ (Same · (head 2 0 l.2)) ⦄ ∧ u.set ⦃ (setOf ·.val = l.1.S) ⦄ ∧ named.bound.Signer.on_reveal x u b ctx msg
      ⦃ (Gives (Hears u (Sends fun y => R.revealed y.inner)) · (onReveal φ a l (bytes b.val) (bytes ctx.val) (bytes msg.val))) ⦄
  onFlag : ∀ (u : named.bound.Revealed) r (b : Slice U8), R.revealed u.inner r → Fit φ a r.c.owner →
    u.awaits ⦃ (Same · (head 3 0 r.ssid)) ⦄ ∧ named.bound.Signer.on_flag x u b
      ⦃ (Gives (Hears u (Sends R.voted)) · (a.onFlag φ (flag φ a (inner r) r) r (bytes b.val))) ⦄
  onRespond : ∀ u f (b : Slice U8), R.voted u f → Fit φ a f.1.owner → named.bound.Signer.on_respond x u b
    ⦃ (Gives (Hears u Same) · (a.onRespond φ serves f (bytes b.val))) ⦄

/-- The coordinator. -/
structure LeadClaims (y : group.Group) (g : Group) : Prop where
  ask : ∀ nm, named.bound.Session.ask y nm ⦃ (Same · (Front.ask φ g (bytes nm.val))) ⦄
  offered : ∀ s nm (v : Values), named.bound.Session.offered y s nm v
    ⦃ (Gives (Sends B.lead) · (Lead.offered φ g (setOf s.val) (bytes nm.val) (owned v.val))) ⦄
  steps : ∀ x n, B.lead x n → (n.gid = g.gid φ → n.ρ = g.ρ) →
    (∀ ctx msg : Slice U8, x.reveal y ctx msg ⦃ r x' => Moves Same B.lead n (n.reveal φ g (bytes ctx.val) (bytes msg.val)) r x' ⦄) ∧
    ∀ v : Values, x.committed y v ⦃ r x' => Moves (fun _ _ => True) B.lead n (n.committed φ g (owned v.val)) r x' ⦄ ∧
      x.revealed y v ⦃ r x' => Moves (owned ·.val = ·) B.lead n (n.revealed φ g (owned v.val)) r x' ⦄ ∧
      x.flagged y v ⦃ r x' => Moves (Option.Rel Same) B.lead n (n.flagged φ g (owned v.val)) r x' ⦄ ∧
      x.responded y v ⦃ r x' => Moves (Option.Rel Same) B.lead n (n.responded φ g (owned v.val)) r x' ⦄
  shows : ∀ x n, B.lead x n → x.passed ⦃ (·.val = n.d.elim 0 (·.passed)) ⦄ ∧ x.tried ⦃ (·.val = n.d.elim 0 (·.tried)) ⦄ ∧
    named.bound.Session.impl.signers x ⦃ (nats ·.val = members n.S) ⦄
end Refine.RimeWider.Bound
