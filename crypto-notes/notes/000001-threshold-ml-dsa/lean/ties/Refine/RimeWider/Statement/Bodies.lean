import Refine.AllLive.Statement.Bodies
import Refine.Mldsa.Statement.Listed
import Refine.RimeWider.Statement.Calls
import Rust.RimeWiderHash.Funs
/-! # What the hashes and the calls of ML-DSA compute, and where a session ends

The files hash.rs and labels.rs and three functions of ext.rs are translated a second time, down to Keccak-p (Rust.RimeWiderHash).
With these bodies the laws on outside calls hold at the standards' functions, so ML-KEM-1024 and the weights in floating point
alone keep a law. -/
noncomputable section
namespace Refine.RimeWider
open Aeneas Aeneas.Std Result Fips204 Rust
open Refine.Mldsa (used Filled)

open rime_wider_hash in
/-- The instance with the translated bodies, and the calls of ML-KEM and the weights of X. -/
abbrev bodies (X : rime_wider.Ext) : rime_wider.Ext :=
  have : rime_wider_hash.Ext := { toAllLive := X.toAllLive, toRime := X.toRime }
  { X with
    toAllLive := AllLive.Tie.bodies X.toAllLive
    labels_h := labels.h, rime_wider_hash_commit := hash.commit, rime_wider_hash_commit_pad := hash.commit_pad
    rime_wider_hash_parcel_pad := hash.parcel_pad, rime_wider_hash_deal := hash.deal, labels_enrolments := labels.enrolments
    hash_piece := hash.piece, hash_seeds_tag := hash.seeds_tag, rime_wider_hash_parcel_digest := hash.parcel_digest
    labels_row := labels.row, labels_matrix := labels.matrix, hash_head := hash.head, hash_deal_key := hash.deal_key
    labels_sets := labels.sets, rime_wider_ext_identity := ext.identity, rime_wider_ext_sign := ext.sign
    rime_wider_ext_verify := ext.verify, rime_wider_hash_group := hash.group, hash_group_key := hash.group_key
    hash_noise := hash.noise, rime_wider_hash_token := hash.token, rime_wider_hash_nonce := hash.nonce
    rime_wider_hash_seed := hash.seed, rime_wider_hash_session := hash.session, rime_wider_hash_label := hash.label
    rime_wider_hash_pad := hash.pad, rime_wider_hash_coins := hash.coins, rime_wider_hash_mask := hash.mask
    hash_own_key := hash.own_key, hash_sub_seed := hash.sub_seed, hash_sub_seed64 := hash.sub_seed64, hash_run := hash.run
    hash_draw := hash.draw, hash_coin_commitment := hash.coin_commitment, hash_contribution := hash.contribution
    hash_keygen_mask := hash.keygen_mask, hash_seal := hash.seal, labels_description := labels.description
    labels_opening := labels.opening, labels_entry := labels.entry, labels_view := labels.view
    labels_key_identifier := labels.key_identifier, labels_salt := labels.salt, labels_seed_digest := labels.seed_digest
    labels_pair := labels.pair, labels_draw_on := labels.draw_on, labels_contribution_pad := labels.contribution_pad
    labels_record_tag := labels.record_tag }
/-- cSHAKE256 with an empty name under "rime-wider/" and the label, SHAKE256, ExpandA at the code's bound on its loops, and
ML-DSA-87 on the key of a seed, whose check also refuses a blank key. -/
def Fns.standard (φ : Fns) : Fns :=
  { φ with
    h := fun label => Keccak.cshake256 (Rime.ascii ("rime-wider/" ++ label))
    fips := fun y i => Keccak.shake256 y i.val
    mat := fun rho => toMat (Refine.Mldsa.matrixOf ml65 real used rho)
    whole := fun rho => (expandA ml65 real used rho).isSome
    shake := Keccak.shake256
    identity := fun k => (keyGen ml87 real used k).elim [] (·.1)
    sign := fun k ctx msg rnd => (keyGen ml87 real used k).bind fun x => (Fips204.sign ml87 real used x.2 msg ctx rnd).join
    verify := fun vk ctx msg sig => Filled ml87 vk ∧ Fips204.verify ml87 real used vk msg sig ctx = some (some true) }
/-- The weights take the sets of a family from the stream of SHAKE256, so X must serve them there. -/
def Bodies : Prop := ∀ (X : rime_wider.Ext) φ, @Computes X φ → φ.shake = Keccak.shake256 → @Computes (bodies X) φ.standard

open rime_wider
/-- The sessions that calls under the group g reach, on any values and with refused calls among them, each with the context and the
message of the call of reveal that passed. -/
inductive Reached [rime_wider.Ext] (g : group.Group) : coordinator.Session → Bytes × Bytes → Prop
  | committed {S vs s} : coordinator.Session.committed g S vs = ok (.Ok s) → Reached g s ([], [])
  | reveal {s m ctx msg out s'} : Reached g s m → s.reveal g ctx msg = ok (.Ok out, s') → Reached g s' (bytes ctx.val, bytes msg.val)
  | refused {s m ctx msg e s'} : Reached g s m → s.reveal g ctx msg = ok (.Err e, s') → Reached g s' m
  | revealed {s m vs y s'} : Reached g s m → s.revealed g vs = ok (y, s') → Reached g s' m
  | flagged {s m vs y s'} : Reached g s m → s.flagged g vs = ok (y, s') → Reached g s' m
  | responded {s m vs y s'} : Reached g s m → s.responded g vs = ok (y, s') → Reached g s' m
/-- The runs of key generation that a start on the description d and any replies reach. -/
inductive Running [rime_wider.Ext] (d : Slice U8) : keygen.KeyGen → Prop
  | start {s i fresh u m} : keygen.KeyGen.start s i d fresh = ok (.Ok (u, m)) → Running d u
  | reply {u b u' m} : Running d u → u.reply b = ok (.Ok (.Send u' m)) → Running d u'
/-- The calls that give a group, each with its record and the strings that named rows on the way: a read, CheckRecord, and the group
of a party from either call of Load, from the Load for measurements or from key generation. -/
inductive Source [rime_wider.Ext] (y : group.Group) : (record : Bytes) → (named : List Bytes) → Prop
  | read {r} : group.Group.read r = ok (.Ok y) → Source y (bytes r.val) [bytes r.val]
  | checked {d r c} : keygen.check_record d r c = ok (.Ok y) → Source y (bytes r.val) [bytes d.val]
  | loaded {z ρ s i r e parcel x} : IsRow z ρ → ρ ∈ nine → party.Signer.load z s i r e parcel = ok (.Ok x) → x.group = ok y →
      Source y (bytes r.val) [ρ.title]
  | onRow {z ρ s i r e parcel x} : IsRow z ρ → ρ ∈ nine → parts.load z s i r e parcel = ok (.Ok x) → x.group = ok y →
      Source y (bytes r.val) [ρ.title]
  | measured {z ρ s i r e parcel l x} : IsRow z ρ → ρ ∈ nine → l.length < 2 ^ 31 →
      parts.load_checking z s i r e parcel l = ok (.Ok x) → x.group = ok y → Source y (bytes r.val) [ρ.title]
  | made {d u b x r c} : Running d u → u.reply b = ok (.Ok (.Done x r c)) → x.group = ok y → Source y (bytes r.val) [bytes d.val]
/-- A session under such a group gives σ for the context and the message m. -/
def Outputs [rime_wider.Ext] (record : Bytes) (named : List Bytes) (m : Bytes × Bytes) (σ : Bytes) : Prop := ∃ g s vs out s',
  Source g record named ∧ Reached g s m ∧ s.responded g vs = ok (.Ok (some out), s') ∧ bytes out.val = σ
/-- **With its own hashes, the code gives only signatures that ML-DSA-65.Verify accepts** under the key in the record, whatever
the parties sent, at rows whose drawn sets are full. That a session under these hashes gives a signature is shown by tests alone. -/
def Verifies : Prop := ∀ (X : rime_wider.Ext) φ, @Computes X φ → φ.shake = Keccak.shake256 →
  ∀ record named m σ, (∀ b ∈ named, Served φ b) → @Outputs (bodies X) record named m σ →
    Fips204.verify ml65 real used (part record 69 1952) m.2 σ m.1 = some (some true)
/-- The sessions that the calls of a host reach, as Reached has them for the inner calls. -/
inductive Held [rime_wider.Ext] (g : group.Group) : named.Session → Bytes × Bytes → Prop
  | committed {S nm vs s} : named.Session.committed g S nm vs = ok (.Ok s) → Held g s ([], [])
  | reveal {s m ctx msg out s'} : Held g s m → s.reveal g ctx msg = ok (.Ok out, s') → Held g s' (bytes ctx.val, bytes msg.val)
  | refused {s m ctx msg e s'} : Held g s m → s.reveal g ctx msg = ok (.Err e, s') → Held g s' m
  | revealed {s m vs y s'} : Held g s m → s.revealed g vs = ok (y, s') → Held g s' m
  | flagged {s m vs y s'} : Held g s m → s.flagged g vs = ok (y, s') → Held g s' m
  | responded {s m vs y s'} : Held g s m → s.responded g vs = ok (y, s') → Held g s' m
/-- The calls of a host reach only what the inner calls reach, so Verifies holds for them too: a run goes on by an inner reply or
stays as it was, the inner state of a session is one that Reached has, and each result of responded is that of the inner call. -/
def Carries : Prop := ∀ [rime_wider.Ext],
  (∀ u b n, named.KeyGen.on_reply u b = ok (.Ok (.Done n)) → u.reply b = ok (.Ok n)) ∧
  (∀ u b u' e, named.KeyGen.on_reply u b = ok (.Ok (.Back u' e)) → u' = u) ∧
  (∀ g s m, Held g s m → Reached g s.inner m) ∧
  ∀ g (s : named.Session) vs out s', s.responded g vs = ok (.Ok out, s') → ∃ vs', s.inner.responded g vs' = ok (.Ok out, s'.inner)
/-- Verifies, for a session of a host under a group from one of the sources above. -/
def HostVerifies : Prop := ∀ (X : rime_wider.Ext) φ, @Computes X φ → φ.shake = Keccak.shake256 → letI := bodies X
  ∀ record rows g (s : named.Session) m vs out s', (∀ b ∈ rows, Served φ b) → Source g record rows → Held g s m →
    s.responded g vs = ok (.Ok (some out), s') → Fips204.verify ml65 real used (part record 69 1952) m.2 (bytes out.val) m.1 = some (some true)
end Refine.RimeWider
