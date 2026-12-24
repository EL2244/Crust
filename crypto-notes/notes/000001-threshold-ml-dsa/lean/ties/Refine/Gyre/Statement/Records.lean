import Gyre.Party.Statement.Newcomer
import Refine.Gyre.Statement.Values
import Rust.Gyre.Ext
/-! # Records, and the calls that leave the translated code

The hashes of hash.rs and the calls of ext.rs are the fields of `X : Ext`. `Answers O` says that all but `link_seed` return what the oracles
`O` of `Gyre.Party` give, so a claim under `Answers O` holds for all such functions. It also fixes the identity signatures as ML-DSA-87. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre

/-- Machine words have 64 bits. -/
def Words64 : Prop := System.Platform.numBits = 64
/-- The words hold the first `n` values of a stream. -/
def Streams (r : field.Shares) (n : ℕ) (f : ℕ → Fq) : Prop := Holds r.val ((List.range n).map f)
/-- Each call but `link_seed` returns the oracle's value, and a stream gives up to `2^25` values, which is more than the code asks. Keys and ciphertexts of ML-KEM have 1,568 bytes. -/
structure Answers [X : Ext] (O : Party.Oracles) : Prop where
  digest : ∀ k b, X.hash_digest k b ⦃ r => bytes r.val = O.digest k.val (bytes b.val) ⦄
  view : ∀ v k b, X.hash_view v k b ⦃ r => bytes r.val = O.view (bytes v.val) k.val (bytes b.val) ⦄
  challenge : ∀ v, X.hash_challenge v ⦃ r => ExtIs r (O.challenge (bytes v.val)) ⦄
  linkKemSeed : ∀ l, X.hash_link_kem_seed l ⦃ r => bytes r.val.val = O.linkKemSeed (bytes l.val) ⦄
  linkCoins : ∀ l d, X.hash_link_coins l d ⦃ r => bytes r.val = O.linkCoins (bytes l.val) (bytes d.val) ⦄
  batchSeed : ∀ l v t, X.hash_batch_seed l v t ⦃ r => bytes r.val = O.batchSeed (bytes l.val) (bytes v.val) (bytes t.val) ⦄
  nonce : ∀ l v t, X.hash_nonce l v t ⦃ r => bytes r.val = O.nonce (bytes l.val) (bytes v.val) (bytes t.val) ⦄
  spareSeed : ∀ l v t, X.hash_spare_seed l v t ⦃ r => bytes r.val = O.spareSeed (bytes l.val) (bytes v.val) (bytes t.val) ⦄
  hedgeSeed : ∀ l v t, X.hash_hedge_seed l v t ⦃ r => bytes r.val = O.hedgeSeed (bytes l.val) (bytes v.val) (bytes t.val) ⦄
  hedge : ∀ s n, X.hash_hedge s n ⦃ r => bytes r.val = O.hedge (bytes s.val) n.val ⦄
  sessionSeed : ∀ s d i, X.hash_session_seed s d i ⦃ r => bytes r.val = O.sessionSeed (bytes s.val) (bytes d.val) i.val ⦄
  givePad : ∀ k c s v i l, X.hash_give_pad k c s v i l ⦃ r =>
    Streams r 1280 (O.givePad (bytes k.val) (bytes s.val) i.val l.val (bytes v.val) (bytes c.val)) ⦄
  signCoins : ∀ k d f y, X.hash_sign_coins k d f y ⦃ r =>
    bytes r.val = O.signCoins (bytes k.val) (bytes d.val) (bytes f.val) (bytes y.val) ⦄
  dealtKey : ∀ k s i l, X.hash_dealt_key k s i l ⦃ r => bytes r.val = O.dealtKey (bytes k.val) (bytes s.val) i.val l.val ⦄
  keyName : ∀ k s i l, X.hash_key_name k s i l ⦃ r => bytes r.val = O.keyName (bytes k.val) (bytes s.val) i.val l.val ⦄
  spareCoins : ∀ k s i l, X.hash_spare_coins k s i l ⦃ r => bytes r.val = O.spareCoins (bytes k.val) (bytes s.val) i.val l.val ⦄
  padHalf : ∀ k s i l, X.hash_pad_half k s i l ⦃ r => bytes r.val = O.padHalf (bytes k.val) (bytes s.val) i.val l.val ⦄
  tagKey : ∀ k s i l, X.hash_tag_key k s i l ⦃ r => bytes r.val = O.tagKey (bytes k.val) (bytes s.val) i.val l.val ⦄
  keyMask : ∀ k c s i l n, X.hash_key_mask k c s i l n ⦃ r =>
    bytes r.val = O.keyMask false (bytes k.val) (bytes s.val) i.val l.val (bytes n.val) (bytes c.val) ⦄
  spareMask : ∀ k c s i l n, X.hash_spare_mask k c s i l n ⦃ r =>
    bytes r.val = O.keyMask true (bytes k.val) (bytes s.val) i.val l.val (bytes n.val) (bytes c.val) ⦄
  tag : ∀ k s i l y, X.hash_tag k s i l y ⦃ r => bytes r.val = O.tag (bytes k.val) (bytes s.val) i.val l.val (bytes y.val) ⦄
  points : ∀ k s i l (n : Usize), n.val ≤ 2 ^ 25 → X.hash_points k s i l n ⦃ r =>
    Streams r n.val (O.points (bytes k.val) (bytes s.val) i.val l.val) ⦄
  pads : ∀ k s i l y b (n : Usize), n.val ≤ 2 ^ 25 → X.hash_pads k s i l y b n ⦃ r =>
    Streams r n.val (O.pads (bytes k.val) (bytes s.val) i.val l.val (bytes y.val) b.val) ⦄
  kemBytes : X.ext_KEM_BYTES = .ok 1568#usize
  kemKey : ∀ s, X.ext_kem_key s ⦃ r => bytes r.val = O.kemKey (bytes s.val) ∧ r.val.length = 1568 ⦄
  validKey : ∀ k, X.ext_valid_key k ⦃ r => r = true ↔ O.validKey (bytes k.val) ⦄
  encapsulate : ∀ k c, X.ext_encapsulate k c ⦃ r => r.map (fun a => (bytes a.1.val, bytes a.2.val.val)) =
    O.encapsulate (bytes k.val) (bytes c.val) ∧ ∀ a ∈ r, a.1.val.length = 1568 ⦄
  decapsulate : ∀ s c, X.ext_decapsulate s c ⦃ r => r.map (bytes ·.val.val) = O.decapsulate (bytes s.val) (bytes c.val) ⦄
  verify : ∀ vk ctx m σ, O.verify vk ctx m σ ↔ Fips204.verify Fips204.ml87 Fips204.real Mldsa.used vk m σ ctx = some (some true)
  sign : ∀ sk ctx m rnd, O.sign sk ctx m rnd = if sk.length = Fips204.ml87.skLen then
    (Fips204.sign Fips204.ml87 Fips204.real Mldsa.used sk m ctx rnd).join.getD (Party.zeros 4627) else Party.zeros 4627

def strings (l : alloc.vec.Vec (alloc.vec.Vec U8)) : List Bytes := l.val.map (bytes ·.val)
def committee (c : task.Committee) : Party.Committee :=
  ⟨c.f.val, c.t.val, bytes c.label.val, bytes c.origin.val, bytes c.parent.val, strings c.keys, strings c.links⟩
/-- A record has fewer than `2^31` entries and bytes of keys. -/
def Small (c : task.Committee) : Prop := c.keys.val.length < 2 ^ 31 ∧ (strings c.keys).flatten.length < 2 ^ 31
def SharingIs (s : task.Sharing) (m : Party.Sharing) : Prop := KeyIs s.key m.rho m.t ∧ bytes s.name.val = m.name
def kind : task.Kind → Party.Kind | .Keygen => .keygen | .Sign => .sign | .Reshare => .reshare
structure TaskIs (x : task.Task) (m : Party.Task) : Prop where
  (kind : m.kind = kind x.kind) (who : m.who = committee x.committee) (sharing : Option.Rel SharingIs x.sharing m.sharing)
  (attempts : m.attempts = x.attempts.val) (atOnce : m.atOnce = x.at_once.val) (wide : m.wide = true ↔ x.form = .Wide)
  (target : m.target = x.target.map committee) (small : Small x.committee ∧ ∀ c ∈ x.target, Small c)
structure ShareIs (s : task.Share) (m : Party.Share) : Prop where
  (sharing : SharingIs s.sharing m.sharing) (committee : bytes s.committee.val = m.committee) (party : s.party.val = m.party)
  (wide : m.wide = true ↔ s.form = .Wide)
  (s1 : Holds s.s1.val (List.ofFn m.s1)) (link : bytes s.link.val.val = m.link)
/-- An identity, with the fresh bytes of a call. -/
def identity (me : task.Identity) (fresh : Bytes) : Party.Identity := ⟨bytes me.public.val, bytes me.secret.val, bytes me.coins.val, fresh⟩
/-- The shape holds the batch. An objection is kept as the code `256 by + against`. -/
structure BatchIs (s : deal.Shape) (B : Party.Batch) : Prop where
  (sid : bytes s.session.val = B.sid) (listed : nats s.listed.val = B.listed)
  (spare : bytes s.spare.val = B.spare.flatten ∧ B.spare.length = B.listed.length ∧ ∀ k ∈ B.spare, k.length = 1568)
  (objections : nats s.objections.val = B.objections.map (fun a => 256 * a.1 + a.2) ∧ ∀ a ∈ B.objections, a.1 < 256 ∧ a.2 < 256)
  (f : s.f.val = B.f) (len : s.len.val = B.len)
def abort : message.Abort → Party.Abort
  | .Malformed => .malformed | .OutOfTurn => .outOfTurn | .TooFew => .tooFew | .NotApproved => .notApproved
end Refine.Gyre
