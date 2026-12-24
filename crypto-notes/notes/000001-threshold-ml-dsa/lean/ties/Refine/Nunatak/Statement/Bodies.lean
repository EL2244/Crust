import Refine.Nunatak.Statement.Party
import Rust.NunatakHash.Funs
import Fips204.Statement.Keccak
/-!
# What the crate's hashes compute

The other claims of the tie hold for every answer of the calls into src/hash.rs. Bodies says what the crate's own bodies of
these calls answer: KMACXOF256, SHA3-512 and cSHAKE256 under their labels, and rejection sampling on the streams.
A rejection loop has no bound. It returns exactly when the stream holds a further candidate that it keeps. Joins says that
these bodies meet Runs if the streams of the pair keys hold enough such candidates (Plenty). No proof shows this of KMAC. A
uniform stream refuses a candidate with chance at most 2^-10, 1/3 or 7/16, by the rule, and a point of a proof with chance
under 2^-236.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical
open Fips204.Keccak (kmacXof256 cshake256 sha3 leftEncode)
open Mldsa (read)

/-- An unending string of bytes. -/
abbrev Flow := ℕ → Fin 256
/-- The stream of a pair key for one purpose: KMACXOF256 on the name, the label after its length, and the number. -/
def prf (key sid label : Bytes) (number : ℕ) : Flow :=
  kmacXof256 key (sid ++ leftEncode label.length ++ label ++ le 4 number) (ascii "nunatak/prf")
/-- The same under a label of the crate. -/
def flow (purpose : String) (key sid : Bytes) (number : ℕ) : Flow := prf key sid (ascii ("nunatak/" ++ purpose)) number

/-! ## Rejection -/

/-- Candidates of width bytes, the value of the one at a place, and the bound below which it is kept. -/
structure Rule where (width : ℕ) (value : Flow → ℕ → ℕ) (bound : ℕ)
/-- 23 bits of three bytes, kept below q. -/
def Rule.modq : Rule := ⟨3, fun f i => f i + 256 * f (i + 1) + 65536 * (f (i + 2) % 128 : ℕ), q⟩
/-- The bits of two bytes under a mask, kept below a bound. -/
def Rule.masked (bound mask : ℕ) : Rule := ⟨2, fun f i => (f i + 256 * f (i + 1)) &&& mask, bound⟩
namespace Rule
variable (R : Rule) (f : Flow) (i : ℕ)
/-- Some candidate from place i on is kept. -/
def Finds : Prop := ∃ t, R.value f (i + R.width * t) < R.bound
/-- The candidates refused before the first that is kept. -/
def refused : ℕ := if h : R.Finds f i then Nat.find h else 0
/-- The place after n kept values, from place i on. -/
def place (n : ℕ) : ℕ := (fun j => j + R.width * (R.refused f j + 1))^[n] i
/-- Kept value number n, counted from 0. -/
def kept (n : ℕ) : ℕ := R.value f (R.place f i n + R.width * R.refused f (R.place f i n))
/-- The stream holds n values to keep from place i on. -/
def Serves (n : ℕ) : Prop := ∀ k < n, R.Finds f (R.place f i k)
end Rule

/-! ## The values that signing expands -/

/-- The rules of the masks m and m', before their shifts. -/
abbrev maskRule := Rule.masked 342 511
abbrev mask'Rule := Rule.masked 18 31
/-- A nonce piece: 1280 values below q, and then a byte for each dither. -/
def nonceOfFlow (f : Flow) : NoncePiece := fun j =>
  ((8 * Rule.modq.kept f 0 j + (f (Rule.modq.place f 0 1280 + j)).val % 8 : ℕ) : ZMod (8 * q))
/-- An attempt piece: m, then m', and then a byte for each dither. -/
def attemptOfFlow (f : Flow) : AttemptPiece :=
  let i := maskRule.place f 0 1280
  (fun j => .ofNat _ (maskRule.kept f 0 j), fun k => .ofNat _ (mask'Rule.kept f i k),
    fun k => .ofNat _ (f (mask'Rule.place f i 1536 + k)))
/-- The MAC and the eight values, from KMAC. -/
def realOracles : Oracles where
  mac k l d i := kmacXof256 k (leftEncode l.length ++ l ++ d) (ascii "nunatak/mac") i
  nonce k s n := nonceOfFlow (flow "nonce" k s n)
  attempt k s n := attemptOfFlow (flow "attempt" k s n)
  eta k s n j := ((flow "eta" k s n j).val : ZMod 16)
  etaKey k s n := (fieldAt (read (flow "eta-key" k s n) 0 32) 0, fieldAt (read (flow "eta-key" k s n) 32 32) 0)
  masks k s n := (fun r => Rule.modq.kept (flow "tag-masks" k s n) 0 r, fun r => Rule.modq.kept (flow "tag-masks" k s n) 0 (9 + r))
  chi k s r := (fun j => Rule.modq.kept (flow "chi" k s 0) 0 (2816 * r + j),
    fun j => Rule.modq.kept (flow "chi" k s 0) 0 (2816 * r + 1280 + j))
  keyMasks k s j r := Rule.modq.kept (flow "key-masks" k s 0) 0 (9 * j + r)
  link k s i := flow "online-mac" k s 0 i
/-- The streams F purpose of one key, name and number hold what the five expansions with a rejection loop read. -/
structure Enough (F : String → Flow) : Prop where
  nonce : Rule.modq.Serves (F "nonce") 0 1280
  attempt : maskRule.Serves (F "attempt") 0 1280 ∧
    mask'Rule.Serves (F "attempt") (maskRule.place (F "attempt") 0 1280) 1536
  masks : Rule.modq.Serves (F "tag-masks") 0 18
  chi : Rule.modq.Serves (F "chi") 0 25344
  keyMasks : Rule.modq.Serves (F "key-masks") 0 2304
/-- **The premise on KMAC.** -/
def Plenty : Prop := ∀ k s : Bytes, ∀ n < 2 ^ 32, k.length = 32 → s.length = 64 → Enough fun purpose => flow purpose k s n

/-! ## The coins of the proofs -/

/-- The oracle's stream after a chain, and the stream of weights of a seed. -/
def coinFlow (sid chain : Bytes) : Flow := cshake256 (ascii "nunatak/coin") (sid ++ chain)
def weightFlow (seed : Bytes) : Flow := cshake256 (ascii "nunatak/weights") seed
/-- The four words of the 32 bytes at place a. -/
def wordsAt (f : Flow) (a : ℕ) : List ℕ := List.ofFn fun k : Fin 4 => number (read f (a + 8 * k) 8)
/-- Draw m of 11 values below q, from place i on. -/
def eleven (f : Flow) (i m : ℕ) : List ℕ := List.ofFn fun c : Fin 11 => Rule.modq.kept f i (11 * m + c)
/-- Draw m of 32 bytes from place i is the first that is no node, that is, whose number is 2^16 or more. -/
def WordPoint (f : Flow) (i m : ℕ) : Prop :=
  2 ^ 16 ≤ number (read f (i + 32 * m) 32) ∧ ∀ j < m, number (read f (i + 32 * j) 32) < 2 ^ 16
/-- Eleven values name a node: a constant below 2^16. -/
def Constant (l : List ℕ) : Prop := (∀ x ∈ l.tail, x = 0) ∧ l[0]! < 2 ^ 16
/-- Draw m of 11 values from place i exists and is the first that is no node. -/
def ResiduePoint (f : Flow) (i m : ℕ) : Prop :=
  Rule.modq.Serves f i (11 * (m + 1)) ∧ ¬ Constant (eleven f i m) ∧ ∀ j < m, Constant (eleven f i j)

/-! ## The claims -/

/-- **The hashes.** Mldsa.Gives s f i says that the stream s has given the first i bytes of f. -/
structure Hashes : Prop where
  stream : ∀ k s l n, nunatak_hash.hash.stream k s l n ⦃ r =>
    Mldsa.Gives r (prf (bytes k.val) (bytes s.val) (bytes l.val) n.val) 0 ⦄
  sid : ∀ x, nunatak_hash.hash.sid x ⦃ r => bytes r.val = sha3 64 (bytes x.val) ⦄
  padName : ∀ s x, nunatak_hash.hash.pad_name s x ⦃ r => bytes r.val = sha3 64 (bytes s.val ++ bytes x.val) ⦄
  coin : ∀ s x, nunatak_hash.hash.coin s x ⦃ r => Mldsa.Gives r (coinFlow (bytes s.val) (bytes x.val)) 0 ⦄
  weights : ∀ s, nunatak_hash.hash.weights s ⦃ r => Mldsa.Gives r (weightFlow (bytes s.val)) 0 ⦄
  digest : ∀ k x, nunatak_hash.hash.digest k x ⦃ r =>
    bytes r.val = read (kmacXof256 (bytes k.val) (bytes x.val) (ascii "nunatak/digest")) 0 64 ⦄
  mac : ∀ k l d, nunatak_hash.hash.mac k l d ⦃ r =>
    bytes r.val = .ofFn (realOracles.mac (bytes k.val) (bytes l.val) (bytes d.val)) ⦄
  hedge : ∀ seed clock k, nunatak_hash.hash.hedge seed clock k ⦃ r => bytes r.val = read (cshake256 (ascii "nunatak/hedge")
    (bytes seed.val ++ le 8 clock.val ++ read (flow "nonce-hedge" (bytes k.val) (List.replicate 64 0) 0) 0 32)) 0 32 ⦄
  coins : ∀ own ek, nunatak_hash.hash.coins own ek ⦃ r =>
    bytes r.val = read (cshake256 (ascii "nunatak/kem-coins") (bytes own.val ++ bytes ek.val)) 0 32 ⦄
/-- **The samplers**, on a stream s that has given the first i bytes of f. A loop that finds no value to keep never returns. -/
structure Samplers (s : mldsa.keccak.Stream) (f : Flow) (i : ℕ) : Prop where
  belowQ : if Rule.modq.Finds f i then nunatak_hash.hash.below_q s ⦃ z s' =>
      z.val = Rule.modq.kept f i 0 ∧ Mldsa.Gives s' f (Rule.modq.place f i 1) ⦄
    else nunatak_hash.hash.below_q s = div
  below : ∀ bound mask : U32, let R := Rule.masked bound.val mask.val
    if R.Finds f i then nunatak_hash.hash.below s bound mask ⦃ z s' => z.val = R.kept f i 0 ∧ Mldsa.Gives s' f (R.place f i 1) ⦄
    else nunatak_hash.hash.below s bound mask = div
  uniform : ∀ out : Slice U32, let n := out.val.length
    Rule.modq.Serves f i n → nunatak_hash.hash.uniform s out ⦃ s' v =>
      nats v.val = .ofFn (fun k : Fin n => Rule.modq.kept f i k) ∧ Mldsa.Gives s' f (Rule.modq.place f i n) ⦄
  range : ∀ (low : I32) (count mask : U32) (out : Slice I32), let R := Rule.masked count.val mask.val; let n := out.val.length
    low.val < 2 ^ 30 → R.Serves f i n → nunatak_hash.hash.range s low count mask out ⦃ s' v =>
      IntsAre v.val (fun k : Fin n => low.val + R.kept f i k) ∧ Mldsa.Gives s' f (R.place f i n) ⦄
  small : ∀ (bits : U32) (out : Slice U8), let n := out.val.length
    bits.val ≤ 8 → nunatak_hash.hash.small s bits out ⦃ s' v =>
      nats v.val = .ofFn (fun k : Fin n => (f (i + k)).val % 2 ^ bits.val) ∧ Mldsa.Gives s' f (i + n) ⦄
  coinWords : (∀ m, WordPoint f i m → nunatak_hash.hash.coin_words s ⦃ a s' => nats a.val = wordsAt f (i + 32 * m) ∧
      gf a = fieldAt (read f (i + 32 * m) 32) 0 ∧ Mldsa.Gives s' f (i + 32 * (m + 1)) ⦄) ∧
    ((∀ m, ¬ WordPoint f i m) → nunatak_hash.hash.coin_words s = div)
  coinResidues : (∀ m, ResiduePoint f i m → nunatak_hash.hash.coin_residues s ⦃ c s' => nats c.val = eleven f i m ∧
      Mldsa.Gives s' f (Rule.modq.place f i (11 * (m + 1))) ⦄) ∧
    ((∀ m, ¬ ResiduePoint f i m) → nunatak_hash.hash.coin_residues s = div)
/-- **The coins of the proofs**: weights are the first draws of their stream, and a point is the first draw that is no node. -/
structure Coins : Prop where
  head : ∀ s x, nunatak_hash.hash.coin_head s x ⦃ r => bytes r.val = read (coinFlow (bytes s.val) (bytes x.val)) 0 32 ⦄
  weightWords : ∀ seed count, nunatak_hash.hash.weight_words seed count ⦃ r =>
    r.val.map (nats ·.val) = (List.range count.val).map fun k => wordsAt (weightFlow (bytes seed.val)) (32 * k) ⦄
  oracleWords : ∀ s first count, nunatak_hash.hash.oracle_words s first count ⦃ r =>
    r.val.map (nats ·.val) = (List.range count.val).map fun k => wordsAt (coinFlow (bytes s.val) (bytes first.val)) (32 * k) ⦄
  weightResidues : ∀ seed count, let f := weightFlow (bytes seed.val)
    Rule.modq.Serves f 0 (11 * count.val) → nunatak_hash.hash.weight_residues seed count ⦃ r =>
      r.val.map (nats ·.val) = (List.range count.val).map (eleven f 0) ⦄
  oracleResidues : ∀ s first count, let f := coinFlow (bytes s.val) (bytes first.val)
    Rule.modq.Serves f 0 (11 * count.val) → nunatak_hash.hash.oracle_residues s first count ⦃ r =>
      r.val.map (nats ·.val) = (List.range count.val).map (eleven f 0) ⦄
  pointWords : ∀ s x m, let f := coinFlow (bytes s.val) (bytes x.val)
    WordPoint f 0 m → nunatak_hash.hash.point_words s x ⦃ a =>
      nats a.val = wordsAt f (32 * m) ∧ gf a = fieldAt (read f (32 * m) 32) 0 ⦄
  pointResidues : ∀ s x m, let f := coinFlow (bytes s.val) (bytes x.val)
    ResiduePoint f 0 m → nunatak_hash.hash.point_residues s x ⦃ c => nats c.val = eleven f 0 m ⦄
/-- **The expansions** of a pair key k under the name s and the number n. -/
structure Expands (k : Std.Array U8 32#usize) (s : Std.Array U8 64#usize) (n : U32) : Prop where
  eta : nunatak_hash.hash.eta k s n ⦃ r => Below 16 r.val (realOracles.eta (bytes k.val) (bytes s.val) n.val) ⦄
  etaKey : nunatak_hash.hash.eta_key k s n ⦃ a b => let f := flow "eta-key" (bytes k.val) (bytes s.val) n.val
    bytes a.val = read f 0 32 ∧ bytes b.val = read f 32 32 ∧
    (fieldAt (bytes a.val) 0, fieldAt (bytes b.val) 0) = realOracles.etaKey (bytes k.val) (bytes s.val) n.val ⦄
  link : nunatak_hash.hash.online_mac_key k s ⦃ r => bytes r.val = .ofFn (realOracles.link (bytes k.val) (bytes s.val)) ⦄
  nonce : Rule.modq.Serves (flow "nonce" (bytes k.val) (bytes s.val) n.val) 0 1280 →
    nunatak_hash.hash.nonce_piece k s n ⦃ r => IsNonce ⟨r.1, r.2⟩ (realOracles.nonce (bytes k.val) (bytes s.val) n.val) ⦄
  attempt : let f := flow "attempt" (bytes k.val) (bytes s.val) n.val
    maskRule.Serves f 0 1280 → mask'Rule.Serves f (maskRule.place f 0 1280) 1536 → nunatak_hash.hash.attempt_piece k s n ⦃ r =>
      IsAttempt ⟨r.1, r.2.1, r.2.2⟩ (realOracles.attempt (bytes k.val) (bytes s.val) n.val) ⦄
  masks : Rule.modq.Serves (flow "tag-masks" (bytes k.val) (bytes s.val) n.val) 0 18 →
    nunatak_hash.hash.tag_masks k s n ⦃ r => IsTag r.1 (realOracles.masks (bytes k.val) (bytes s.val) n.val).1 ∧
      IsTag r.2 (realOracles.masks (bytes k.val) (bytes s.val) n.val).2 ⦄
  chi : Rule.modq.Serves (flow "chi" (bytes k.val) (bytes s.val) 0) 0 25344 →
    nunatak_hash.hash.chi k s ⦃ r => IsChi ⟨r⟩ (realOracles.chi (bytes k.val) (bytes s.val)) ⦄
  keyMasks : Rule.modq.Serves (flow "key-masks" (bytes k.val) (bytes s.val) 0) 0 2304 →
    nunatak_hash.hash.key_masks k s ⦃ r => IsTags r.val (realOracles.keyMasks (bytes k.val) (bytes s.val)) ⦄
/-- **The bodies of src/hash.rs.** -/
def Bodies : Prop := Hashes ∧ (∀ s f i, Mldsa.Gives s f i → Samplers s f i) ∧ Coins ∧ ∀ k s n, Expands k s n

/-- The crate's own bodies as its calls into src/hash.rs, beside any calls of ML-KEM. -/
@[reducible] def made (kem : nunatak.Ext) : nunatak.Ext := { kem with
  hash_nonce_piece := nunatak_hash.hash.nonce_piece, hash_eta := nunatak_hash.hash.eta,
  hash_attempt_piece := nunatak_hash.hash.attempt_piece, hash_stream := nunatak_hash.hash.stream,
  hash_digest := nunatak_hash.hash.digest,
  hash_mac := nunatak_hash.hash.mac, hash_uniform := nunatak_hash.hash.uniform, hash_sid := nunatak_hash.hash.sid,
  hash_pad_name := nunatak_hash.hash.pad_name, hash_below_q := nunatak_hash.hash.below_q,
  hash_hedge := nunatak_hash.hash.hedge, hash_coins := nunatak_hash.hash.coins,
  hash_tag_masks := nunatak_hash.hash.tag_masks, hash_chi := nunatak_hash.hash.chi,
  hash_key_masks := nunatak_hash.hash.key_masks, hash_below := nunatak_hash.hash.below,
  hash_eta_key := nunatak_hash.hash.eta_key, hash_online_mac_key := nunatak_hash.hash.online_mac_key,
  hash_coin_words := nunatak_hash.hash.coin_words, hash_coin_residues := nunatak_hash.hash.coin_residues,
  hash_coin_head := nunatak_hash.hash.coin_head, hash_point_words := nunatak_hash.hash.point_words,
  hash_point_residues := nunatak_hash.hash.point_residues, hash_oracle_words := nunatak_hash.hash.oracle_words,
  hash_oracle_residues := nunatak_hash.hash.oracle_residues, hash_weight_words := nunatak_hash.hash.weight_words,
  hash_weight_residues := nunatak_hash.hash.weight_residues }
/-- **The bodies meet Runs**, so each claim under Runs holds for the crate with its own hashes. The MAC needs no premise. -/
def Joins : Prop := ∀ kem, @Macs (made kem) realOracles.mac ∧ (Plenty → @Runs (made kem) realOracles)

end Refine.Nunatak
