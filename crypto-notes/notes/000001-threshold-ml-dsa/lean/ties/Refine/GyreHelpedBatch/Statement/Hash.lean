import Refine.GyreHelpedBatch.Statement.Values
import Refine.GyreHelped.Statement.Hash
/-! # The streams of the crate are cSHAKE256 under their labels

The claims on batches hold for all outside calls `X` that compute some oracles. The calls of `hash.rs` do so if no stream runs out of
values below `q`, a premise that nobody can discharge, and any oracles are computed by some calls. The premise speaks of all labels, parts
and lengths, though a batch reads a finite part of a few streams. `AnyDraws` takes bytes, digests and values as unrelated, where the
crate reads them from one stream, and `Play.Hashed.Raw.lifts` shows that the calls of its game use each label in one way,
with no claim for `keygen` and `links`. Nothing here is shown of ML-KEM. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- Three functions in place of ML-KEM. -/
structure KemCalls where
  key : Array U8 64#usize → Result (alloc.vec.Vec U8)
  encapsulate : Slice U8 → Array U8 32#usize → Result (Option (alloc.vec.Vec U8 × Array U8 32#usize))
  decapsulate : Array U8 64#usize → Slice U8 → Result (Option (Array U8 32#usize))
/-- The functions that `X` holds for ML-KEM. -/
def kemOf (X : Streams) : KemCalls := ⟨X.kem_key, X.encapsulate, X.decapsulate⟩
/-- The outside calls as `hash.rs` defines them. Its stream wraps that of `mldsa`. -/
@[reducible] def real (K : KemCalls) : Streams where
  toExt := GyreHelped.real
  Stream := gyre_helped_hash.hash.Stream
  hash_stream := gyre_helped_hash.hash.stream
  hash_uniform := gyre_helped_hash.hash.uniform
  hash_squeeze := gyre_helped_hash.hash.Stream.squeeze
  kem_key := K.key
  encapsulate := K.encapsulate
  decapsulate := K.decapsulate
/-- A stream that is read by bytes alone gives those of `raw` on its label and parts, in order. -/
def PoursOut (X : Streams) (raw : Bytes → List Bytes → ℕ → Fin 256) : Prop := ∀ l p, Input l p →
  ∃ At : X.Stream → ℕ → Prop, X.hash_stream l p ⦃ s => At s 0 ⦄ ∧ ∀ s i out, At s i → X.hash_squeeze s out ⦃ s' y =>
    bytes y.val = Mldsa.read (raw (bytes l.val) (parts p.val)) i out.val.length ∧ At s' (i + out.val.length) ⦄

/-- **The real streams.** If no stream of cSHAKE256 runs out of values below `q`, the calls of `hash.rs` compute the oracles whose
values are the accepted triples of bytes of that stream. Read by bytes, a stream is cSHAKE256 itself. -/
def RealDraws : Prop := (∀ K, PoursOut (real K) stream) ∧ ((∀ l p n, ∃ t, n ≤ (Mldsa.accepted (stream l p) t).length) →
  ∃ O : Oracles, (∀ K, Draws (real K) O) ∧ ∀ l p, (∀ i, O.digest l p i = stream l p i) ∧ (∀ i, O.short l p i = stream l p i) ∧
    ∀ t, Mldsa.accepted (stream l p) t = (List.range (Mldsa.accepted (stream l p) t).length).map (O.values l p))
/-- **Any oracles** and any functions for ML-KEM are computed by some outside calls. -/
def AnyDraws : Prop := ∀ O raw K, ∃ X, Draws X O ∧ PoursOut X raw ∧ kemOf X = K
def Streamed : Prop := Wide → RealDraws ∧ AnyDraws
end Refine.GyreHelpedBatch
