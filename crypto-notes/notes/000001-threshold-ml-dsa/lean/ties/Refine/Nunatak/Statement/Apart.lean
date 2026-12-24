import Refine.Nunatak.Statement.Bodies
import Refine.Nunatak.Statement.EngineValues
import Refine.Nunatak.Statement.KeygenBind
import Refine.Nunatak.Statement.Store
import Nunatak.Engine.Statement.Labels
/-!
# The calls of src/hash.rs read the sponge at distinct inputs

The games answer the names, coins, weights, digests and MACs of batches and of key generation, and the hedge, from tables that
are drawn apart, and no bound joins these tables to the bodies of the calls. Here each call gives the first bytes of one sponge on Keccak-f, as many as its result
has, and two calls share an input only if they are the same call on the same arguments, or the name of a pad meets another
name. So no call drops an argument, cuts its value or shares its customization string. The step from a random sponge to the tables is not proved.
Not covered: the labels inside digest, mac and the streams of key generation, and the calls of ML-KEM and mldsa on the same sponge.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak Fips204.Keccak
open Mldsa (read)

/-- A call and its arguments. The hedge shows the 32 bytes that it has read under its key. -/
inductive Use
  | stream (k s l : Bytes) (n : ℕ) | digest (k x : Bytes) | mac (k l x : Bytes) | sid (x : Bytes) | padName (s x : Bytes)
  | coin (s x : Bytes) | weights (seed : Bytes) | hedge (seed : Bytes) (clock : ℕ) (own : Bytes) | coins (own ek : Bytes)
  | stored (x : Bytes)
/-- The lengths of the crate's types. Labels have under 256 bytes. -/
def Use.Fits : Use → Prop
  | .stream k s l n => k.length = 32 ∧ s.length = 64 ∧ l.length < 256 ∧ n < 2 ^ 32
  | .digest k _ | .coins k _ => k.length = 32
  | .mac k l _ => k.length = 32 ∧ l.length < 256
  | .padName s _ | .coin s _ => s.length = 64
  | .hedge seed clock own => seed.length = 32 ∧ clock < 2 ^ 64 ∧ own.length = 32
  | _ => True
/-- The first block of cSHAKE256 under the name N and the string nunatak/S. -/
def opener (N : Bytes) (S : String) : Bytes := bytepad (encodeString N ++ encodeString (ascii ("nunatak/" ++ S))) 136
/-- The message of KMACXOF256. -/
def keyed (S : String) (k x : Bytes) : Bytes := opener (ascii "KMAC") S ++ (bytepad (encodeString k) 136 ++ x ++ rightEncode 0)
/-- The rate, the byte of the domain and the message. -/
def Use.input : Use → (ℕ × Fin 256) × Bytes
  | .stream k s l n => ((136, 4), keyed "prf" k (s ++ leftEncode l.length ++ l ++ le 4 n))
  | .digest k x => ((136, 4), keyed "digest" k x)
  | .mac k l x => ((136, 4), keyed "mac" k (leftEncode l.length ++ l ++ x))
  | .sid x => ((72, 6), x)
  | .padName s x => ((72, 6), s ++ x)
  | .coin s x => ((136, 4), opener [] "coin" ++ (s ++ x))
  | .weights seed => ((136, 4), opener [] "weights" ++ seed)
  | .hedge seed clock own => ((136, 4), opener [] "hedge" ++ (seed ++ le 8 clock ++ own))
  | .coins own ek => ((136, 4), opener [] "kem-coins" ++ (own ++ ek))
  | .stored x => ((136, 4), opener [] "stored-share" ++ x)
def Use.flow (u : Use) : Flow := sponge u.input.1.1 u.input.1.2 u.input.2

open nunatak_hash in
/-- **Each call gives the bytes of its sponge from the start.** -/
structure Sponged : Prop where
  stream : ∀ k s l n, hash.stream k s l n ⦃ r => Mldsa.Gives r (Use.stream (bytes k.val) (bytes s.val) (bytes l.val) n.val).flow 0 ⦄
  digest : ∀ k x, hash.digest k x ⦃ r => bytes r.val = read (Use.digest (bytes k.val) (bytes x.val)).flow 0 64 ⦄
  mac : ∀ k l x, hash.mac k l x ⦃ r => bytes r.val = read (Use.mac (bytes k.val) (bytes l.val) (bytes x.val)).flow 0 32 ⦄
  sid : ∀ x, hash.sid x ⦃ r => bytes r.val = read (Use.sid (bytes x.val)).flow 0 64 ⦄
  padName : ∀ s x, hash.pad_name s x ⦃ r => bytes r.val = read (Use.padName (bytes s.val) (bytes x.val)).flow 0 64 ⦄
  coin : ∀ s x, hash.coin s x ⦃ r => Mldsa.Gives r (Use.coin (bytes s.val) (bytes x.val)).flow 0 ⦄
  weights : ∀ seed, hash.weights seed ⦃ r => Mldsa.Gives r (Use.weights (bytes seed.val)).flow 0 ⦄
  hedge : ∀ seed clock key, hash.hedge seed clock key ⦃ r => bytes r.val = read (Use.hedge (bytes seed.val) clock.val
    (read (Use.stream (bytes key.val) (List.replicate 64 0) (ascii "nunatak/nonce-hedge") 0).flow 0 32)).flow 0 32 ⦄
  coins : ∀ own ek, hash.coins own ek ⦃ r => bytes r.val = read (Use.coins (bytes own.val) (bytes ek.val)).flow 0 32 ⦄
  stored : ∀ x, Store.digest x = read (Use.stored x).flow 0 32

/-- The heads of the four inputs of hash::sid that start with a label: a request, the name of a run in roles of byte b, the
digest of a run, and the digest of a handing. -/
def heads (b : ℕ) : List Bytes :=
  [ascii "nunatak/request", ascii "nunatak/keygen" ++ [.ofNat 256 b], ascii "nunatak/keygen-run", ascii "nunatak/keygen-handing"]
/-- **The inputs lie apart.** -/
structure Apart : Prop where
  calls : ∀ u v : Use, u.Fits → v.Fits → u.input = v.input → u = v ∨ ∃ s x, u = .padName s x ∧ v = .sid (s ++ x) ∨ v = .padName s x ∧ u = .sid (s ++ x)
  /-- No string starts with two of the heads, and requests and digests of runs start with theirs. The other two heads are read from
  keygen.rs, and the name of an import (byte 0) is left out. -/
  names : (∀ ρ : Protocol.Roles, (heads (Keygen.roleByte ρ)).Pairwise fun a b => ∀ x, ¬ (a <+: x ∧ b <+: x)) ∧
    (∀ tr rq, ascii "nunatak/request" <+: Engine.requestBytes tr rq) ∧ ∀ b keys heard, ascii "nunatak/keygen-run" <+: Keygen.runInput b keys heard
  /-- The stream of the hedge has a label of its own among those of a batch. -/
  hedge : ∀ l : Nunatak.Engine.Labels.Label, ascii l.text ≠ ascii "nunatak/nonce-hedge"

end Refine.Nunatak
