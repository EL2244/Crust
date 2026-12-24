import Common.Hops.Statement.ExpandA
import Refine.MoulinCore.Statement.Readings.Fips
import Rust.MoulinMajority.Ext
/-! # Premises on the calls that leave the code

The translation of moulin-majority rests on eight outside calls: five hash functions, which it reaches through the hand-written
models of Rust/MoulinCore/Models, and three calls of ML-KEM. moulin-helped adds none. The calls may be any functions, and Hash, G, Prf, SHAKE256 and SHAKE128
are only the names of the first five.
The ties read the calls from tables of their games. This file holds the two premises under which the eight calls are those of
a table.

No theorem shows either premise for the real calls. Streams must be full at all 30 * 2^256 inputs of ExpandA, which cannot be
enumerated. One short stream, also at a seed that no run reads, leaves the calls with no table, while the code would read on.
The file ext.rs of moulin-majority is not translated. That it meets KemLaws was read from its source, and it also rests on the crate
for ML-KEM and on the end of SampleNTT at each seed. -/
noncomputable section
namespace Refine.MoulinMajority.Calls
open Common Common.ExpandA Aeneas.Std

/-- The first 1,344 bytes of SHAKE128 at an input of ExpandA. The stream is full if they hold 256 values below q. -/
def streamAt (Y : moulin_core.Ext) (p : Spot) : ExpandA.Stream := fun i => Y.shake128 (Moulin.Fips.entryInput p.1 p.2.1 p.2.2) i.val
def FullStreams (Y : moulin_core.Ext) : Prop := ∀ p, 256 ≤ (taken (streamAt Y p)).length
/-- The three calls of ML-KEM return, a key has 1,568 bytes, and the refusal of a key does not read the coins. -/
structure KemLaws (E : moulin_majority.Ext) : Prop where
  key : ∀ seed, ∃ v, E.ext_kem_key seed = .ok v ∧ v.val.length = 1568
  enc : ∀ key, (∀ coins, E.ext_encapsulate key coins = .ok none) ∨ ∀ coins, ∃ y, E.ext_encapsulate key coins = .ok (some y)
  dec : ∀ seed ct, ∃ y, E.ext_decapsulate seed ct = .ok y
/-- Some calls meet both premises, each premise can fail while the other holds, and uniform streams at all inputs of ExpandA
hold a short one with chance at most 2^-1139. -/
structure Premises : Prop where
  met : ∃ E : moulin_majority.Ext, FullStreams E.toExt ∧ KemLaws E
  lawsCanFail : ∃ E : moulin_majority.Ext, FullStreams E.toExt ∧ ¬ KemLaws E
  fullCanFail : ∃ E : moulin_majority.Ext, ¬ FullStreams E.toExt ∧ KemLaws E
  rare : (unif (Spot → ExpandA.Stream)).toOuterMeasure {f | ∃ p, (taken (f p)).length < 256} ≤ .ofReal (1 / 2 ^ 1139)
/-- The digest of a long string y deals its blocks of 136 bytes to four lanes in turn, for as many rounds of 544 bytes as y
fills. This is the input of SHAKE256 on lane l. -/
def lane (y : Bytes) (l : ℕ) : Bytes := moulin_core.laneInput y (y.length / 544) l
end Refine.MoulinMajority.Calls
