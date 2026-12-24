import Gyre.Party.Statement.Game
import Refine.Gyre.Statement.Records
import Rust.Gyre.Funs.Task
import Rust.GyreHash.Funs
/-! # The hashes of hash.rs are cSHAKE256

hash.rs is translated on its own, down to Keccak. With its functions in the place of the hashes of `Ext`, the calls answer by the
oracles of `Gyre.Party` at the table that cSHAKE256 gives. So if no stream runs dry, the claims on single calls hold of the code
with its own hashes. The claims on the game take the hashes as random functions. -/
noncomputable section
namespace Refine.Gyre.Hash
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust
open _root_.Gyre
open Party (Label)

def label : Label → String
  | .digest => "gyre/digest" | .view => "gyre/view" | .linkKemSeed => "gyre/link-kem-seed" | .linkCoins => "gyre/link-coins"
  | .batchSeed => "gyre/batch-seed" | .nonce => "gyre/nonce" | .spareSeed => "gyre/spare-seed" | .hedgeSeed => "gyre/hedge-seed"
  | .hedge => "gyre/hedge" | .signCoins => "gyre/sign-coins" | .sessionSeed => "gyre/session-seed" | .dealtKey => "gyre/dealt-key"
  | .keyName => "gyre/key-name" | .keyMask => "gyre/key-mask" | .spareMask => "gyre/spare-mask" | .spareCoins => "gyre/spare-coins"
  | .padHalf => "gyre/pad-half" | .tagKey => "gyre/tag-key" | .tag => "gyre/tag" | .challenge => "gyre/challenge"
  | .points => "gyre/points" | .pads => "gyre/pads" | .give => "gyre/give"
/-- cSHAKE256 under a label. -/
def xof (l : Label) (b : Bytes) : ℕ → Fin 256 := Fips204.Keccak.cshake256 (Party.text (label l)) b
/-- The number of 23 bits in triple `i` of a stream of bytes. -/
def triple (f : ℕ → Fin 256) (i : ℕ) : ℕ := (f (3 * i)).val + 256 * (f (3 * i + 1)).val + 65536 * ((f (3 * i + 2)).val % 128)
/-- Value number `k` among the triples below `q`. -/
def kept (f : ℕ → Fin 256) (k : ℕ) : Fq := triple f (Nat.nth (triple f · < q) k)
/-- The stream holds `n` triples below `q`. -/
def Enough (f : ℕ → Fin 256) (n : ℕ) : Prop := ∃ m, n ≤ Nat.count (triple f · < q) m
/-- Each stream holds `2^25` values, so the sampler ends. A triple is refused with chance under `2^-10`. -/
def Fair : Prop := ∀ l ∈ [Label.challenge, .points, .pads, .give], ∀ b, Enough (xof l b) (2 ^ 25)
def out : (l : Label) → (ℕ → Fin 256) → l.Out
  | .challenge, f | .points, f | .pads, f | .give, f => fun k => kept f k
  | .digest, f | .view, f | .linkKemSeed, f | .linkCoins, f | .batchSeed, f | .nonce, f | .spareSeed, f | .hedgeSeed, f | .hedge, f
  | .signCoins, f | .sessionSeed, f | .dealtKey, f | .keyName, f | .keyMask, f | .spareMask, f | .spareCoins, f | .padHalf, f
  | .tagKey, f | .tag, f => fun i => f i
/-- The table of the real hashes. -/
def table : Party.Table := fun x => out x.1 (xof x.1 x.2.1)
/-- The oracles at that table. A table ends at inputs of `2^64` bytes and at `2^25` values, and six hashes go on past these ends. -/
def real (κ : Party.Fixed) : Party.Oracles :=
  let pair (k sid : Bytes) (i l : ℕ) := k ++ sid ++ Party.word i ++ Party.word l
  { Party.oracles κ table with
    digest kind b := .ofFn (out .digest (xof .digest (Party.byte kind :: b)))
    view V k b := .ofFn (out .view (xof .view (V ++ Party.byte k :: b)))
    keyMask spare k sid i l y ct := Mldsa.read (xof (if spare then .spareMask else .keyMask) (pair k sid i l ++ y ++ ct)) 0 32
    points k sid i l := kept (xof .points (pair k sid i l))
    pads k sid i l y b := kept (xof .pads (pair k sid i l ++ y ++ Party.word b))
    givePad k sid i l V ct := kept (xof .give (pair k sid i l ++ V ++ ct)) }
open gyre_hash in
/-- The calls `Y`, with the translated functions of hash.rs for all hashes. -/
@[reducible] def hashed (Y : gyre.Ext) : gyre.Ext :=
  { Y with
    hash_digest := hash.digest, hash_view := hash.view, hash_challenge := hash.challenge, hash_link_kem_seed := hash.link_kem_seed
    hash_link_coins := hash.link_coins, hash_batch_seed := hash.batch_seed, hash_nonce := hash.nonce, hash_spare_seed := hash.spare_seed
    hash_hedge_seed := hash.hedge_seed, hash_hedge := hash.hedge, hash_sign_coins := hash.sign_coins
    hash_session_seed := hash.session_seed, hash_dealt_key := hash.dealt_key, hash_key_name := hash.key_name
    hash_key_mask := hash.key_mask, hash_spare_mask := hash.spare_mask, hash_spare_coins := hash.spare_coins
    hash_points := hash.points, hash_pad_half := hash.pad_half, hash_tag_key := hash.tag_key, hash_pads := hash.pads
    hash_tag := hash.tag, hash_give_pad := hash.give_pad, hash_link_seed := hash.link_seed }

/-- **Values**: on a stream that holds `n` triples below `q`, the code ends and returns the first `n`, for up to `2^25` values. -/
def Values : Prop := ∀ s f (n : Usize), n.val ≤ 2 ^ 25 → Mldsa.Gives s f 0 → Enough f n.val →
  gyre_hash.hash.values s n ⦃ r => Holds r.val ((List.range n.val).map (kept f)) ⦄
/-- **Hashes**: if ML-KEM answers by `κ`, the code with its own hashes answers by the real oracles. -/
def Hashes : Prop := Fair → ∀ κ g (Y : gyre.Ext), Answers (X := Y) (Party.oracles κ g) → Answers (X := hashed Y) (real κ)
/-- **Within a table's ends**, the six hashes are those of the game. -/
def Within : Prop := ∀ κ (k sid y b : Bytes) (i l c : ℕ), k.length + sid.length + y.length + b.length < 2 ^ 63 →
  let O := Party.oracles κ table; let R := real κ
  R.digest i b = O.digest i b ∧ R.view y i b = O.view y i b ∧ (∀ s, R.keyMask s k sid i l y b = O.keyMask s k sid i l y b) ∧
  (c < 2 ^ 25 → R.points k sid i l c = O.points k sid i l c ∧ (∀ n, R.pads k sid i l y n c = O.pads k sid i l y n c) ∧
    R.givePad k sid i l y b c = O.givePad k sid i l y b c)
/-- **A link seed** is cSHAKE256 on the party's coins, the digest of its identity key, the purpose and the fresh bytes. -/
def LinkSeed : Prop := ∀ κ (Y : gyre.Ext) me purpose fresh, @gyre.task.Identity.link_seed (hashed Y) me purpose fresh ⦃ r =>
  bytes r.val.val = Mldsa.read (Fips204.Keccak.cshake256 (Party.text "gyre/link-seed")
    (bytes me.coins.val ++ (real κ).digest 10 (bytes me.public.val) ++ bytes purpose.val ++ bytes fresh.val)) 0 64 ⦄
end Refine.Gyre.Hash
