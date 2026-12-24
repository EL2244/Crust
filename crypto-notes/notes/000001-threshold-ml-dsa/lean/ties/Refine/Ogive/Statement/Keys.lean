import Refine.Ogive.Statement.Values
/-! # Descriptions, Check, Load and Recover (section 4, on sections 5 and 6 of specs/rime.md)

Lists by party start at party 1. -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
variable (φ : Fns)

/-! ## Descriptions and identity keys -/
def Form.byte : Form → ℕ | .three => 0 | .pairs => 1 | .slots => 2
/-- The bytes of a description, which are empty unless name and list fit a byte and each key has its length. -/
def written (form : Form) (ρ : Row) (T team : ℕ) (title : Bytes) (keys : List Bytes) : Bytes :=
  if title.length < 256 ∧ keys.length < 256 ∧ ∀ k ∈ keys, k.length = 2592 then
    [3, form.byte, ρ.number, T, keys.length, title.length].flatMap (le 1) ++ le 2 team ++ title ++ keys.flatten else []
/-- (V1) but for the own key. -/
def readDescription (b : Bytes) : Step Description := do
  need (8 ≤ b.length ∧ num b 0 1 = 3) .malformed
  let form ← must .malformed [Form.three, .pairs, .slots][num b 1 1]?
  let ρ ← must .malformed (Row.find (num b 2 1))
  let τ : Terms := ⟨form, ρ, num b 3 1, num b 4 1, num b 6 2⟩
  let keys := upTo τ.N fun j => part b (8 + num b 5 1 + 2592 * j) 2592
  need (τ.Fit ∧ b.length = 8 + num b 5 1 + 2592 * τ.N ∧ keys.Nodup) .malformed
  pure ⟨b, τ, keys⟩
def identitySeed (seed : Bytes) : Rime.Key := fix 32 (φ.HK "identity" [seed] 32)
def identityKey (seed : Bytes) : Step Bytes := do
  need (seed ≠ zeros 32) .refused
  need (φ.rime.made (identitySeed φ seed)) .nobody
  pure (φ.rime.pub (identitySeed φ seed)).bytes
def Description.partyOf (d : Description) (seed : Bytes) : Step ℕ := do
  let vk ← identityKey φ seed
  need (vk ∈ d.keys) .nobody
  pure (d.keys.idxOf vk + 1)
def identitySign (seed : Bytes) (context : String) (msg rnd : Bytes) : Step Bytes :=
  must .nobody ((φ.rime.sign (identitySeed φ seed) (ascii ("rime/keygen/" ++ context)) msg (fix 32 rnd)).map (·.bytes))
/-- Party j signed msg in the context, for a signature of 4,627 bytes. -/
def Description.Signed (d : Description) (j : ℕ) (context : String) (msg sig : Bytes) : Prop :=
  sig.length = 4627 ∧ φ.rime.verify (fix 2592 d.keys[j - 1]!) (ascii ("rime/keygen/" ++ context)) msg (fix 4627 sig)

/-! ## Names, identifiers and boxes -/
def keyName (did view pub : Bytes) : Bytes := φ.HK "group" [did, view, φ.HK "public" [pub]]
def certified (gid : Bytes) (i : ℕ) (box : Bytes) : Bytes := φ.HK "certify" [gid, le 2 i, box]
def rootKey (form : Form) (root : Bytes) : Bytes := φ.H form "root/key" [root] 32
def keyId (form : Form) (key sid : Bytes) (i l : ℕ) : Bytes :=
  φ.F key ID (2 ^ 8 * min i l + 2 ^ 20 * max i l) (φ.H form "id" [sid]) 64
def seedId (form : Form) (seed sid : Bytes) (U : ℕ) : Bytes := (φ.H form "piece/key" [seed, sid, le 2 U] 96).drop 32
def closeBox (seed gid : Bytes) (i : ℕ) (secret : Bytes) : Bytes :=
  let mac := φ.HK "mac" [seed, gid, le 2 i, secret]
  xor (φ.HK "box" [seed, mac] secret.length) secret ++ mac
def openBox (seed gid : Bytes) (i : ℕ) (box : Bytes) : Step Bytes := do
  let len := box.length - 64
  let secret := xor (φ.HK "box" [seed, box.drop len] len) (box.take len)
  need (φ.HK "mac" [seed, gid, le 2 i, secret] = box.drop len) .nobody
  pure secret
namespace Terms
variable (τ : Terms)
/-- The keys before the seeds in a box: none, or the root and N - 1 pair keys. -/
def boxedKeys : ℕ := if τ.form = .three then 0 else τ.N
def secretLen (i : ℕ) : ℕ := 32 * (τ.boxedKeys + (τ.held i).length)
def publicLen : ℕ := 96 + 4416 * τ.blocks.length + (τ.parties.map τ.idsLen).sum
/-- The bytes of the certification of party j. -/
def certLen (j : ℕ) : ℕ := τ.secretLen j + 64 + 4627
end Terms
/-- The sum of f over the parties below j. -/
def before (j : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range' 1 (j - 1)).map f).sum

/-! ## Groups and Check -/
/-- pack_q, and value p of a string of this form. -/
def packQ (t : Vec 6 Fq) : Bytes := pack 23 (upTo 1536 (entry t))
def unpackQ (b : Bytes) (p : ℕ) : ℕ := field b (23 * p) 23
/-- ExpandA, within the bounds on loops of the crate mldsa. -/
def matrix (rho : Bytes) : Step Mat := must .nobody ((Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used rho).map Fips204.toMat)
/-- The group of a description, the last view and public data of their length. -/
def Description.group (d : Description) (view pub : Bytes) : Step Group := do
  let n := d.τ.blocks.length
  let listed (a : ℕ) := unpackQ (part pub (pub.length - 4416 * n + 4416 * a) 4416)
  need (∀ a < n, ∀ p < 1536, listed a p < q) .malformed
  let A ← matrix (pub.take 32)
  pure ⟨d.τ, d.did φ, keyName φ (d.did φ) view pub, pub.take 32, part pub 32 64,
    d.τ.parties.map fun j => part pub (96 + before j d.τ.idsLen) (d.τ.idsLen j), upTo n fun a p => (listed a p.val : ℕ), A⟩
/-- Check (V10) on recovery data, which must hold the trusted description. It tests the signatures before it forms the group, and it gives the boxes too. -/
def check (description data : Bytes) : Step (Description × Group × (ℕ → Bytes)) := do
  let d ← readDescription description
  let head := le 4 description.length ++ description
  need (head <+: data) .refused
  let start := head.length + 64
  let stop := start + d.τ.publicLen
  need (data.length = stop + (d.τ.parties.map d.τ.certLen).sum) .malformed
  let view := part data head.length 64
  let pub := part data start d.τ.publicLen
  let box (j : ℕ) := part data (stop + before j d.τ.certLen) (d.τ.secretLen j + 64)
  need (∀ j ∈ d.τ.parties, d.Signed φ j "certify" (certified φ (keyName φ (d.did φ) view pub) j (box j))
    (part data (stop + before j d.τ.certLen + (d.τ.secretLen j + 64)) 4627)) .nobody
  let g ← d.group φ view pub
  pure (d, g, box)

/-! ## Load and Recover -/
/-- The identifier that the dealer listed for the seed of block U, and that the lower of two parties listed for their key. -/
def Group.seedId (g : Group) (U : ℕ) : Bytes := part g.ids[dealer U - 1]! (64 * (g.τ.dealt (dealer U)).idxOf U) 64
def Group.keyId (g : Group) (i l : ℕ) : Bytes := part g.ids[min i l - 1]! (64 * (max i l - min i l)) 64
/-- The seed of a held block in the secret of party i's box. -/
def Group.seedIn (g : Group) (i : ℕ) (secret : Bytes) (U : ℕ) : Bytes :=
  part secret (32 * (g.τ.boxedKeys + (g.τ.held i).idxOf U)) 32
/-- The key of F that party i shares with l: Key(i, l) from the seeds, or a key in the box. -/
def Group.keyIn (g : Group) (i : ℕ) (secret : Bytes) (l : ℕ) : Bytes :=
  if g.τ.form = .three then
    φ.H .three "pair" ([g.sid, le 2 (single i ||| single l)] ++ ((g.τ.held i).filter (¬ has · l)).map (g.seedIn i secret)) 32
  else if l = i then rootKey φ g.τ.form (secret.take 32) else part secret (32 * if l < i then l else l - 1) 32
/-- Load: (V8), then (V9). -/
def load [ogive.Ext] (g : Group) (i : ℕ) (secret : Bytes) : Step Signer := do
  let seed := g.seedIn i secret
  let key := g.keyIn φ i secret
  let drawn (U : ℕ) := piece φ g.τ (seed U) g.sid U
  need (if g.τ.form = .three then ∀ U ∈ g.τ.held i, seedId φ .three (seed U) g.sid U = g.seedId U
    else ∀ l ∈ g.τ.parties, keyId φ g.τ.form (key l) g.sid i l = g.keyId i l) .nobody
  need (∀ U ∈ g.τ.held i, ∃ x ∈ drawn U, image g.A x = g.images[g.τ.blocks.idxOf U]!) .nobody
  let s : Signer := ⟨g, i, key, seed, fun U => (drawn U).getD 0⟩
  need s.Checked .keyCheck
  pure s
def recover [ogive.Ext] (seed description data : Bytes) : Step Signer := do
  let (d, g, box) ← check φ description data
  let i ← d.partyOf φ seed
  load φ g i (← openBox φ seed g.gid i (box i))

/-! ## The claims -/
structure KeyClaims [ogive.Ext] : Prop where
  identity : ∀ seed, describe.identity_key seed ⦃ r => Gave Same r (identityKey φ (bytes seed.val)) ⦄
  writes : ∀ f x ρ (T : U8) (team : U16) (title : Slice U8) (keys : Slice (alloc.vec.Vec U8)), IsRow x ρ →
    describe.describe f x T team title keys ⦃ r => Same r (written (form f) ρ T.val team.val (bytes title.val) (owned keys.val)) ⦄
  names : ∀ b : Slice U8, describe.description_id b ⦃ r => bytes r.val = φ.HK "description" [bytes b.val] ⦄
  group : ∀ description data : Slice U8, record.group description data ⦃ r =>
    Gave IsGroup r ((check φ (bytes description.val) (bytes data.val)).map (·.2.1)) ⦄
  recover : ∀ seed (description data : Slice U8), load.Signer.recover seed description data ⦃ r =>
    Gave IsSigner r (recover φ (bytes seed.val) (bytes description.val) (bytes data.val)) ⦄
end Refine.Ogive
