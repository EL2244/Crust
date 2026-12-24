import Rust.OwnKeysHash.Funs
import Refine.Mldsa.Abs
import Refine.OwnKeys.Statement
/-! # The hash functions of the crate own-key-timelock are cSHAKE256 under their labels

Each field enters by encode_string. A value is read from the stream by rejection, so the calls that draw one return
when the stream holds enough candidates. Separates says that distinct inputs reach cSHAKE256 as distinct strings, which
the reading of the ten hash functions as separate random oracles needs. That reading also needs rejection on a random
stream to give uniform values, independent of tag and coins, which is Lemma 8 of proofs/seed-forms-steps.md, and
Refine.OwnKeys.Raw.Reads for the secrecy game. Joins and Returns put these functions in place
of the outside calls of Refine.OwnKeys.Statement. -/
noncomputable section
namespace Refine.OwnKeysHash
open Aeneas Aeneas.Std Result Rust Fips204.Keccak own_keys_hash
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.OwnKeys (Value Holds pack Short Word Long Key MlKem Oracles Runs Good epochBytes tableString batchString)
open own_key_timelock (Ext)

def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- The two strings that reach cSHAKE256 for one use of the hash on the fields: customization string and input. -/
def strings (use : String) (fields : List Bytes) : Bytes × Bytes :=
  (ascii ("own-key-timelock/" ++ use), fields.flatMap encodeString)
def stream (use : String) (fields : List Bytes) : ℕ → Fin 256 := cshake256 (strings use fields).1 (strings use fields).2
/-- The candidates below 3,329 in m steps of three bytes from place i on. -/
def kept (f : ℕ → Fin 256) (i m : ℕ) : List ℕ := ((List.range m).flatMap fun s =>
  [(f (i + 3 * s)).val + 256 * ((f (i + 3 * s + 1)).val % 16), (f (i + 3 * s + 1)).val / 16 + 16 * (f (i + 3 * s + 2)).val]).filter
    (· < 3329)
/-- The stream gives the value v from place i on, and the next read starts at place i'. -/
def Draws (f : ℕ → Fin 256) (i : ℕ) (v : Value) (i' : ℕ) : Prop := ∃ m, (kept f i m).length < 21 ∧
  (kept f i (m + 1)).take 21 = List.ofFn (fun e => (v e).val) ∧ i' = i + 3 * (m + 1)
/-- The same for a list of values, one after another. -/
def DrawsAll (f : ℕ → Fin 256) : ℕ → List Value → ℕ → Prop
  | i, [], i' => i' = i
  | i, v :: l, i' => ∃ j, Draws f i v j ∧ DrawsAll f j l i'

/-- An input of one of the ten hash functions, at the crate's types, with a value read as its 21 residues. expand does
not hash its count n, which the context names. -/
inductive Input
  | context (e : Slice U8) (u : U64)
  | release (root : Word) (cx : Long) (j : U64)
  | announce (cx : Long) (j : U64) (r : Word)
  | seed (cx : Long) (salt : Word) (j : U64) (r : Word)
  | table (s : Slice U8)
  | batch (s : Slice U8)
  | secret (d : Long) (l : Slice U8) (M : Word) (fresh : Long)
  | expand (cx : Long) (σ : Value)
  | mask (d : Long) (l : Slice U8) (σ : Value)
  | wrap (d : Long) (l : Slice U8) (w : Word) (v : Long) (j : U64) (c : Key) (κ : Word)
/-- The use and the fields, in the order in which the crate absorbs them. -/
def Input.parts : Input → String × List Bytes
  | .context e u => ("context", [bytes e.val, le 8 u.val])
  | .release root cx j => ("release", [bytes root.val, bytes cx.val, le 8 j.val])
  | .announce cx j r => ("announce", [bytes cx.val, le 8 j.val, bytes r.val])
  | .seed cx salt j r => ("seed", [bytes cx.val, bytes salt.val, le 8 j.val, bytes r.val])
  | .table s => ("table", [bytes s.val])
  | .batch s => ("batch", [bytes s.val])
  | .secret d l M fresh => ("secret", [bytes d.val, bytes l.val, bytes M.val, bytes fresh.val])
  | .expand cx σ => ("expand", [bytes cx.val, pack σ])
  | .mask d l σ => ("mask", [bytes d.val, bytes l.val, pack σ])
  | .wrap d l w v j c κ => ("wrap", [bytes d.val, bytes l.val, bytes w.val, bytes v.val, le 8 j.val, bytes c.val, bytes κ.val])
/-- Each string of the input is shorter than 2^61 bytes. -/
def Input.Short : Input → Prop
  | .context e _ | .table e | .batch e | .secret _ e _ _ | .mask _ e _ | .wrap _ e _ _ _ _ _ => Refine.OwnKeys.Short e
  | _ => True
def Input.stream (x : Input) : ℕ → Fin 256 := OwnKeysHash.stream x.parts.1 x.parts.2

/-- The seven hash functions that read a fixed number of bytes. mask reads the pad and then the hash v from one stream. -/
def Digests : Prop :=
  (∀ e u, Short e → hash.context e u ⦃ y => bytes y.val = read (Input.context e u).stream 0 64 ⦄) ∧
  (∀ root cx j, hash.release root cx j ⦃ y => bytes y.val = read (Input.release root cx j).stream 0 32 ⦄) ∧
  (∀ cx j r, hash.announce cx j r ⦃ y => bytes y.val = read (Input.announce cx j r).stream 0 32 ⦄) ∧
  (∀ cx salt j r, hash.seed cx salt j r ⦃ y => bytes y.val = read (Input.seed cx salt j r).stream 0 64 ⦄) ∧
  (∀ s, Short s → hash.table s ⦃ y => bytes y.val = read (Input.table s).stream 0 64 ⦄) ∧
  (∀ s, Short s → hash.batch s ⦃ y => bytes y.val = read (Input.batch s).stream 0 64 ⦄) ∧
  ∀ d l a σ, Short l → Holds a σ → hash.mask d l a ⦃ p v =>
    bytes p.val = read (Input.mask d l σ).stream 0 32 ∧ bytes v.val = read (Input.mask d l σ).stream 32 64 ⦄
/-- The three hash functions that draw values by rejection. Each returns once its stream holds enough candidates. wrap
reads its tag first. expand draws n values and then reads n coins, for n up to 128, the largest number of parties. -/
def Values : Prop :=
  (∀ d l M fresh σ i, Short l → Draws (Input.secret d l M fresh).stream 0 σ i → hash.secret d l M fresh ⦃ a => Holds a σ ⦄) ∧
  (∀ d l w v j c κ y i, Short l → let f := (Input.wrap d l w v j c κ).stream
    Draws f 32 y i → hash.wrap d l w v j c κ ⦃ a g => Holds a y ∧ bytes g.val = read f 0 32 ⦄) ∧
  ∀ cx a σ (n : Usize) (A : List Value) i, n.val ≤ 128 → Holds a σ → A.length = n.val →
    DrawsAll (Input.expand cx σ).stream 0 A i → hash.expand cx a n ⦃ c m => List.Forall₂ Holds c.val A ∧
      m.val.map (fun x => bytes x.val) = (List.range n.val).map fun j => read (Input.expand cx σ).stream (i + 32 * j) 32 ⦄

/-- Distinct inputs of the ten hash functions reach cSHAKE256 as distinct pairs of strings, so that they are ten
separate random oracles when cSHAKE256 is one. The strings of an epoch, of a table and of a batch determine what
they encode, within the lengths that the crate uses: a context names its epoch, a table's digest its context, salt,
threshold and entries, and a signed batch its epoch, party, salt, views and items. -/
def Separates : Prop :=
  (∀ x x' : Input, x.Short → x'.Short → strings x.parts.1 x.parts.2 = strings x'.parts.1 x'.parts.2 → x = x') ∧
  Function.Injective epochBytes ∧
  (∀ {N : ℕ} (cx : Long) (salt : Word) (cx' : Long) (salt' : Word) (t t' : ℕ) (e e' : Fin N → Option (Key × Word)), t < 256 → t' < 256 →
    tableString cx salt t e = tableString cx' salt' t' e' → cx = cx' ∧ salt = salt' ∧ t = t' ∧ e = e') ∧
  ∀ (epoch epoch' : own_key_timelock.table.Epoch) (i i' : ℕ) (salt salt' : Option Word) (views views' : List U64) (items items' : Bytes),
    i < 2 ^ 64 → i' < 2 ^ 64 → views.length < 2 ^ 64 → views'.length < 2 ^ 64 →
    batchString epoch i salt views items = batchString epoch' i' salt' views' items' →
    epoch = epoch' ∧ i = i' ∧ salt = salt' ∧ views = views' ∧ items = items'

/-! ## The crate's hash functions as the outside calls -/
/-- The outside calls with the KEM of K and the ten hash functions of hash.rs. -/
@[reducible] def crate (K : Ext) : Ext := {K with
  hash_context := hash.context, hash_release := hash.release, hash_announce := hash.announce, hash_seed := hash.seed,
  hash_table := hash.table, hash_batch := hash.batch, hash_secret := hash.secret, hash_expand := hash.expand,
  hash_mask := hash.mask, hash_wrap := hash.wrap}
/-- The calls of ext.rs return, and compute the KEM k and the test of keys. -/
structure Kems (K : Ext) (k : MlKem) (valid : Key → Bool) : Prop where
  keygen : ∀ s, K.ext_keygen s = ok (k.keygen s)
  key : ∀ s, K.ext_public_key s = ok (k.keygen s).1
  valid : ∀ e, K.ext_valid_key e = ok (valid e)
  encaps : ∀ e m, K.ext_encaps e m = ok (k.encaps e m)
  decaps : ∀ d c, K.ext_decaps d c = ok (k.decaps d c)
/-- Every stream that a value is drawn from holds enough candidates. A random function has this property with
probability one. For cSHAKE256 it is a heuristic, which no proof gives. -/
def Ends (N : ℕ) : Prop := (∀ d l M fresh, ∃ σ i, Draws (Input.secret d l M fresh).stream 0 σ i) ∧
  (∀ d l w v j c κ, ∃ y i, Draws (Input.wrap d l w v j c κ).stream 32 y i) ∧
  ∀ cx σ, ∃ A i, A.length = N ∧ DrawsAll (Input.expand cx σ).stream 0 A i
/-- The first n bytes of a stream. -/
def first (n : Usize) (f : ℕ → Fin 256) : Array U8 n := arr n fun i => f i.val
/-- The crate's hash functions meet each premise that names a hash: Runs, the functions that Tables, Contexts and
Batches take, and the range of the secret in Seals. -/
def Joins : Prop := ∀ N K k valid, N ≤ 128 → Kems K k valid → Ends N →
  (∀ cx, ∃ H : Oracles N, Runs (crate K) cx k H) ∧
  (∀ s u, Short s → (crate K).hash_context s u = ok (first 64#usize (stream "context" [bytes s.val, le 8 u.val]))) ∧
  (∀ s, Short s → (crate K).hash_table s = ok (first 64#usize (stream "table" [bytes s.val]))) ∧
  (∀ s, Short s → (crate K).hash_batch s = ok (first 64#usize (stream "batch" [bytes s.val]))) ∧
  (∀ root cx j, (crate K).hash_release root cx j = ok (first 32#usize (Input.release root cx j).stream)) ∧
  ∀ d l M fresh, Short l → ∃ a σ, (crate K).hash_secret d l M fresh = ok a ∧ Holds a σ
open own_key_timelock in
/-- So each public call of lib.rs and table.rs that hashes returns on the crate's own hash functions. -/
def Returns : Prop := ∀ N K k valid, N ≤ 128 → Kems K k valid → Ends N → letI := crate K
  (∀ (epoch : table.Epoch) view, ∃ y, epoch.context view = ok y) ∧ (∀ root cx i, ∃ y, table.release root cx i = ok y) ∧
  (∀ cx salt (i : Usize) r, i.val < N → (∃ y, table.digest_of cx i r = ok y) ∧ ∃ y, table.key_of cx salt i r = ok y) ∧
  (∀ (epoch : table.Epoch) i (views : Slice U64) salt (items : Slice U8), 8 * views.val.length + items.val.length ≤ 2 ^ 30 →
    ∃ y, epoch.batch i views salt items = ok y) ∧
  (∀ epoch view salt announced, announced.val.length = N → ∃ y, table.Table.for_rule epoch view salt announced = ok y) ∧
  ∀ tb, Good N tb → (∀ i r, (∃ y, tb.field i r = ok y) ∧ ∃ y, tb.check_field i r = ok y) ∧ ∀ label, Short label →
    (∀ M fresh, ∃ y, «seal» tb label M fresh = ok y) ∧ ∀ given x reading, ∃ y, «open» tb label given x reading = ok y
end Refine.OwnKeysHash
