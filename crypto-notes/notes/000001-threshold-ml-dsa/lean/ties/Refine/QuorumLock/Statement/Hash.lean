import Refine.QuorumLock.Statement
import Refine.Mldsa.Abs
import Rust.QuorumLockHash.Funs

/-! # The hashes of the crate are cSHAKE256 under their labels

Lengths of output have a cap, and allocation succeeds. The crate's own
calls stay below the caps. -/

namespace Refine.QuorumLock
open Aeneas Aeneas.Std Result Rust
open Common (Bytes)
open Refine.Mldsa (read)

/-- The outside calls as the file hash.rs defines them. -/
@[reducible] def real : quorum_lock.Ext where
  hash_coefficients := quorum_lock_hash.hash.coefficients
  hash_digest := quorum_lock_hash.hash.digest
  hash_multipliers := quorum_lock_hash.hash.multipliers
  hash_salt := quorum_lock_hash.hash.salt
  hash_tag := quorum_lock_hash.hash.tag
  hash_check := quorum_lock_hash.hash.check
  hash_pad := quorum_lock_hash.hash.pad

/-- The stream of cSHAKE256 on `x` under a label. -/
def stream (label : String) (x : Bytes) : ℕ → Fin 256 :=
  Fips204.Keccak.cshake256 (("quorum-lock/" ++ label).toList.map fun c => .ofNat 256 c.toNat) x
/-- The values below `q` among the first `m` candidates, each the low 23 bits of three bytes. -/
def kept (f : ℕ → Fin 256) (m : ℕ) : List ℕ :=
  ((List.range m).map fun i => number (read f (3 * i) 3) % 2 ^ 23).filter (· < 8380417)
/-- The words of a list of elements, in order. -/
def flat (l : List Elem) : List ℕ := (l.map fun a => nats a.val).flatten

/-- **The hashes that do not sample.** -/
def HashesRefine : Prop :=
  (∀ i m, real.hash_digest i m ⦃ r => bytes r.val = read (stream "digest" (bytes i.val ++ bytes m.val)) 0 48 ⦄) ∧
  (∀ s i d x, real.hash_salt s i d x ⦃ r =>
    bytes r.val = read (stream "salt" (bytes s.val ++ [byte i] ++ bytes d.val ++ bytes x.val)) 0 16 ⦄) ∧
  (∀ d s i j a n, Reduced a → n.val ≤ 2 ^ 30 → real.hash_tag d s i j a n ⦃ r =>
    bytes r.val = read (stream "tag" (bytes d.val ++ bytes s.val ++ [byte i, byte j] ++ elemBytes [a])) 0 n.val ⦄) ∧
  (∀ d s i a, Reduced a → real.hash_check d s i a ⦃ r =>
    bytes r.val = read (stream "check" (bytes d.val ++ bytes s.val ++ [byte i] ++ elemBytes [a])) 0 24 ⦄) ∧
  ∀ d s i a n, Reduced a → n.val ≤ 2 ^ 30 → real.hash_pad d s i a n ⦃ r =>
    bytes r.val = read (stream "pad" (bytes d.val ++ bytes s.val ++ [byte i] ++ elemBytes [a])) 0 n.val ⦄

/-- **The hashes that sample.** If the stream holds enough values below `q`, the call returns the first of them. -/
def SamplersRefine : Prop :=
  (∀ d m, 45 ≤ (kept (stream "multipliers" (bytes d.val)) m).length → real.hash_multipliers d ⦃ a =>
    (∀ x ∈ a.val, Reduced x) ∧ flat a.val = (kept (stream "multipliers" (bytes d.val)) m).take 45 ⦄) ∧
  ∀ s i n m, n.val ≤ 2 ^ 24 → 9 * n.val ≤ (kept (stream "deal" (bytes s.val ++ bytes i.val)) m).length →
    real.hash_coefficients s i n ⦃ c => AllReduced c.val n.val ∧
      flat c.val = (kept (stream "deal" (bytes s.val ++ bytes i.val)) m).take (9 * n.val) ⦄

/-- **These calls play some functions on field elements**, since no two reduced elements read alike. -/
def RealPlays : Prop := ∀ (F : Type) [Field F] (U : F) (p : quorum_lock.Params), Root U → Valid p → ∃ H, Plays U real p H

end Refine.QuorumLock
