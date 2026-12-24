import Refine.RimeWider.Statement.Bodies
import Refine.RimeWiderBound.Statement.Calls
import Rust.RimeWiderBoundHash.Funs
/-! # What the hashes compute, where a session ends, what the steps give, and witnesses -/
noncomputable section
namespace Refine.RimeWider.Bound
open Aeneas Aeneas.Std Result Fips204 Rust rime_wider
open Refine.Mldsa (used)
open Aeneas.Std.alloc.vec (Vec)

/-! ## Hashes and signatures -/
/-- The instance with the translated bodies of all hashes, and the calls of ML-KEM and the weights of X. -/
abbrev bodies (X : rime_wider.Ext) : rime_wider.Bound :=
  { RimeWider.bodies X with
    bound_offer := rime_wider_bound_hash.labels.bound.offer, bound_token := rime_wider_bound_hash.labels.bound.token
    bound_session := rime_wider_bound_hash.labels.bound.session, bound_gate := rime_wider_bound_hash.labels.bound.gate
    bound_cover := rime_wider_bound_hash.labels.bound.cover }
/-- The five bodies are cSHAKE256 under their labels. -/
def Bodies : Prop := ∀ (X : rime_wider.Ext) (φ : Fns), @Hashes (bodies X) φ.standard
/-- The sessions that calls under the group g reach, on any values and with refused calls among them, each with the context and the
message of the call of reveal that passed. -/
inductive Held [rime_wider.Bound] (g : group.Group) : named.bound.Session → Bytes × Bytes → Prop
  | offered {S nm vs s q} : named.bound.Session.offered g S nm vs = ok (.Ok (s, q)) → Held g s ([], [])
  | committed {s vs s'} : Held g s ([], []) → s.committed g vs = ok (.Ok (), s') → Held g s' ([], [])
  | idle {s m vs e s'} : Held g s m → s.committed g vs = ok (.Err e, s') → Held g s' m
  | reveal {s m ctx msg out s'} : Held g s m → s.reveal g ctx msg = ok (.Ok out, s') → Held g s' (bytes ctx.val, bytes msg.val)
  | refused {s m ctx msg e s'} : Held g s m → s.reveal g ctx msg = ok (.Err e, s') → Held g s' m
  | revealed {s m vs y s'} : Held g s m → s.revealed g vs = ok (y, s') → Held g s' m
  | flagged {s m vs y s'} : Held g s m → s.flagged g vs = ok (y, s') → Held g s' m
  | responded {s m vs y s'} : Held g s m → s.responded g vs = ok (y, s') → Held g s' m
/-- The two calls that give a group, each with its record and the string that named the row. -/
inductive Source [rime_wider.Bound] (y : group.Group) : (record named : Bytes) → Prop
  | read {r} : named.bound.Group.read r = ok (.Ok y) → Source y (bytes r.val) (bytes r.val)
  | checked {d r c} : keygen.bound.check_record d r c = ok (.Ok y) → Source y (bytes r.val) (bytes d.val)
/-- **With its own hashes, the coordinator gives only signatures that ML-DSA-65.Verify accepts** under the key in the record,
whatever the parties sent, at rows whose drawn sets are full. -/
def Verifies : Prop := ∀ (X : rime_wider.Ext) φ, @Computes X φ → φ.shake = Keccak.shake256 → letI := bodies X
  ∀ record row g (s : named.bound.Session) m vs out s', Served φ (plain row) → Source g record row → Held g s m →
    s.responded g vs = ok (.Ok (some out), s') → Fips204.verify ml65 real used (part record 69 1952) m.2 (bytes out.val) m.1 = some (some true)

/-! ## The steps of the specification -/
/-- Commit of the plain form goes on from its token as Commit of the option does. -/
def Shares : Prop := ∀ φ (a : Signer) fresh,
  a.commit φ fresh = commitOn φ a ⟨a.g.gid φ, a.i, a.g.ρ⟩ (φ.H "token" [a.g.gid φ, le 2 a.i, a.key a.i, fresh])
/-- If each pair of signers holds one key and all send under one ssid, then the coordinator gets each seed back, and the value that
it gives a signer passes (V13). -/
def Uncovers : Prop := ∀ φ (S : Parties) (a : ℕ → Signer) (sd : ℕ → Bytes) ssid,
  (∀ j ∈ S, (a j).i = j ∧ (sd j).length = 48 ∧ ∀ l ∈ S, (a j).key l = (a l).key j) →
  let v := (members S).map fun j => covered φ (a j) (sd j) S ssid
  ∀ j ∈ S, seedIn φ ssid S v j = sd j ∧ gatesIn S v j = toward φ (a j) S ssid
/-- A party that takes the coordinator's request of Commit keeps its set and its handles. If it then takes the request of Reveal for
the coordinator's context and message, it has the coordinator's ssid, where the coordinator has kept its set and handles and holds T digests under the name of the group. -/
def Matches : Prop := ∀ φ (a : Signer), (∀ serves S nm v n q o fresh l x m, S ⊆ Finset.Icc 1 64 → nm.length = 16 →
    Lead.offered φ a.g S nm v = .ok (n, q) → onCommit φ a serves (o, nm) q fresh = .ok (.done ((l, x), m)) → l.S = n.S ∧ l.hds = n.hds) ∧
  ∀ (n n' : Lead) (l : Listed) ctx msg q r m, ∀ d ∈ n.d, n.gid = d.gid → d.digests.length = 64 * a.g.ρ.T → n.nm.length = 16 →
    l.S = n.S → l.hds = n.hds → n.reveal φ a.g ctx msg = .ok (q, n') → onReveal φ a (l, n.nm) q ctx msg = .ok (.done (r, m)) →
    r.ssid = n'.ssid
/-- Flag names no signer, and where (V13) fails its result does not read the inner step. On the replies to Reveal the coordinator
names a signer only for the length of its value. -/
def Gated : Prop := (∀ φ (a : Signer) r b,
    (∀ j, flag φ a (a.flag φ r) r b ≠ .error (.party j) ∧ ∀ Λ, flag φ a (a.flagIn φ Λ r) r b ≠ .error (.party j)) ∧
    (b.drop (48 * a.g.ρ.T) ≠ toward φ a r.S r.ssid → ∀ inner inner',
      flag φ a inner r b = flag φ a inner' r b ∧ ∀ z, flag φ a inner r b ≠ .ok z)) ∧
  ∀ φ (n : Lead) g v j, n.revealed φ g v = .error (.party j) → (valueOf n.S v j).length ≠ 3 + n.ssid.length + 48 + 32 * (n.S.card - 1)
/-- No string names a row both with the mark and without it, so the reads of each form refuse the records and descriptions of the
other, and so does the test with which the Loads and CheckRecord take a record. This parts names, not keys. -/
def Apart : Prop := ∀ φ b, (∀ ρ, rowOf b = .ok ρ → Group.read φ b = .error .malformed ∧ Description.read φ b = .error .malformed ∧
    ∀ σ ∈ nine, ∀ o, Group.comesFrom φ σ b o = .error .malformed) ∧
  ∀ ρ, Row.named (b.take 5) = some ρ → readGroup φ b = .error .malformed ∧ read φ b = .error .malformed ∧
    ∀ σ ∈ nine, ∀ o, Group.comesFrom φ σ.mark b o = .error .malformed

/-! ## Witnesses

The runs are at the toy functions of Refine.RimeWider.Statement.Runs, under which the key, handles, ssid, gates and covers are zero.
No witness has a session on a generated key or the Load for measurements. -/
/-- Party x gives the five replies r to the requests q. -/
def Answers [rime_wider.Bound] (x : party.Signer) (ctx msg : Slice U8) (q r : ℕ → Vec U8) : Prop := ∃ f₀ f₁ s₀ s₁ s₂ s₃,
  named.bound.Signer.on_offer x (q 0).deref f₀ = ok (.Ok (s₀, r 0)) ∧
  named.bound.Signer.on_commit x s₀ (q 1).deref f₁ = ok (.Ok (.Done (s₁, r 1))) ∧
  named.bound.Signer.on_reveal x s₁ (q 2).deref ctx msg = ok (.Ok (.Done (s₂, r 2))) ∧
  named.bound.Signer.on_flag x s₂ (q 3).deref = ok (.Ok (.Done (s₃, r 3))) ∧
  named.bound.Signer.on_respond x s₃ (q 4).deref = ok (.Ok (.Done (r 4)))
/-- The coordinator makes the requests q, with one of Flag for each signer in flags, from the replies r, and gives out sig. -/
def Steers [rime_wider.Bound] (g : group.Group) (set : U64) (ctx msg : Slice U8) (q : ℕ → Vec U8) (flags : Vec (Vec U8))
    (r : ℕ → Vec (Vec U8)) (sig : Vec U8) : Prop := ∃ nm d₀ d₁ d₂ d₃ d₄ d₅, named.bound.Session.ask g nm = ok (q 0) ∧
  named.bound.Session.offered g set nm (r 0).deref = ok (.Ok (d₀, q 1)) ∧ d₀.committed g (r 1).deref = ok (.Ok (), d₁) ∧
  d₁.reveal g ctx msg = ok (.Ok (q 2), d₂) ∧ d₂.revealed g (r 2).deref = ok (.Ok flags, d₃) ∧
  d₃.flagged g (r 3).deref = ok (.Ok (some (q 4)), d₄) ∧ d₄.responded g (r 4).deref = ok (.Ok (some sig), d₅)
/-- Under some outside calls, at a row of the form, a dealer deals a key of the option, the members of a signer set load it, and
they and the coordinator run a session to a signature. -/
def SessionRuns (form : ℕ) : Prop := ∃ (_ : rime_wider.Bound) (φ : Fns), Computes φ ∧ Hashes φ ∧
  ∃ x ρ e s record parcels g set q flags r sig ctx msg, IsRow x ρ ∧ ρ.tag = form ∧ named.bound.deal x e s = ok (.Ok (record, parcels)) ∧
    named.bound.Group.read record.deref = ok (.Ok g) ∧ Steers g set ctx msg q flags r sig ∧ ∀ l < ρ.T, ∃ seed i p,
      i.val = (members (setOf set.val))[l]! ∧ keygen.enrol seed = ok e.val[i.val - 1]! ∧
      named.bound.Signer.load x seed i record.deref e (parcels.val[i.val - 1]!).deref = ok (.Ok p) ∧
      Answers p ctx msg (Function.update q 3 flags.val[l]!) fun k => (r k).val[l]!
/-- Control: at some functions and a member of a signer set, Flag passes on one request and refuses another with the same seeds. -/
def Decides : Prop := ∃ φ, ∃ (a : Signer) (r : Revealed) (seeds x y : Bytes), ∃ z, a.g.ρ ∈ rows ∧ a.g.ρ.Quorum r.S ∧ a.i ∈ r.S ∧
  seeds.length = 48 * a.g.ρ.T ∧ flag φ a (a.flag φ r) r (seeds ++ x) = .ok z ∧ flag φ a (a.flag φ r) r (seeds ++ y) = .error .nobody
/-- Under some outside calls, ten parties and the relay make a key of the option, whose record passes CheckRecord. -/
def KeysRun : Prop := ∃ (_ : rime_wider.Bound) (φ : Fns), Computes φ ∧ Hashes φ ∧
  ∃ (d : Slice U8) (y : ℕ → keygen.Relay) (q : ℕ → Vec U8) (m : ℕ → Vec (Vec U8)) (record certificate : Vec U8) (g : _),
    keygen.bound.relay d = ok (.Ok (y 0)) ∧ (∀ k < 8, keygen.Relay.impl.round (y k) (m k).deref = ok (.Ok (q k), y (k + 1))) ∧
    keygen.bound.check_record d record.deref certificate.deref = ok (.Ok g) ∧ (m 0).length = 10 ∧
    ∀ l < 10, ∃ (i : U16) (seed : _) (fresh : _) (u : ℕ → keygen.KeyGen) (x : _), i.val = l + 1 ∧
      keygen.bound.KeyGen.start seed i d fresh = ok (.Ok (u 0, (m 0).val[l]!)) ∧
      (∀ k < 7, keygen.bound.KeyGen.on_reply (u k) (q k).deref = ok (.Ok (.Done (.Send (u (k + 1)) (m (k + 1)).val[l]!)))) ∧
      keygen.bound.KeyGen.on_reply (u 7) (q 7).deref = ok (.Ok (.Done (.Done x record certificate)))
end Refine.RimeWider.Bound
