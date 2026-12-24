import Refine.Serac.Statement.Release
import Refine.SeedEngine.Statement.Draw
/-! # The keys and blinds of a release

The program of sources in Algorithm 8 of specs/serac.md, with its section 1 and sections 2 and 9 of specs/seed-engine.md. All values
come from the long streams of the use release. For n keepers these hold, in blocks of 16 bytes: the first blinds (2n), the keys of each
keeper (4 in K, 3 in F and 3 over P), and the blinds in F, over P (3n) and in K. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open Refine.SeedEngine.Batch (Aligns)
open Common (Bytes)
open Refine.Mldsa (read)

section
variable (aes : Cipher) (k : seed_engine.keys.Keys) (id : Bytes)
/-- The residue modulo P of string number s of eight bytes. A refused string gives way to its spare. -/
def primeAt (κ : Bytes) (s : ℕ) : ℕ :=
  let x := number (read (longTape aes k.terms.long κ) (8 * s) 8)
  if x < wideRoom then x else spareWide aes k.terms.long κ (2 * s)
/-- Element i of the pieces that start at block a of a stream. -/
def pieceK (a i : ℕ) (κ : Bytes) : K := kOf (read (longTape aes k.terms.long κ) (16 * a + 32 * i) 32)
def pieceF (a i : ℕ) (κ : Bytes) : F := Batch.pieceF (residueAt aes k.terms.long κ) (4 * a) i
def pieceSix (a i : ℕ) (κ : Bytes) : Six := ∑ c ∈ Finset.range 6, (primeAt aes k κ (2 * a + 6 * i + c) : Six) * genS ^ c
/-- The sum of x U times the piece of U over the held sets U, less those that hold the keeper of a key. -/
def total {R : Type} [CommRing R] (keeper : Option ℕ) (x : ℕ → R) (piece : Bytes → R) : R :=
  ∑ i ∈ Finset.range k.sets.val.length with ∀ v ∈ keeper, ¬ (nats k.sets.val)[i]!.testBit v,
    x (nats k.sets.val)[i]! * piece (kappa (keyList k.seeds)[i]! .Release (bytes k.«name».val) (nats k.sets.val)[i]! id)
/-- φ_U at the holder's point, in E for slot s, modulo q and modulo P. -/
def phiE (s U : ℕ) : K := phi (pointE (degreeOf k.terms)) (slotE k.terms s) U k.me.val
def phiF (U : ℕ) : F := inF (phi pointQ 0 U k.me.val)
def phiSix (U : ℕ) : Six := inSix (phi pointP 0 U k.me.val)
/-- The four keys of keeper v from block a on, under these factors. -/
def keysAt (v a : ℕ) (x : ℕ → K) (y : ℕ → F) (z : ℕ → Six) : Four :=
  (total k id v x (pieceK aes k a 0), total k id v y (pieceF aes k (a + 4) 0), total k id v z (pieceSix aes k (a + 7) 0), total k id v x (pieceK aes k a 1))
/-- What the holder of k draws under the name id, for these keepers and the slot of the kit. A keeper's own keys are the plain sums. -/
def secrets (keepers : List ℕ) (slot : ℕ) : Secrets :=
  let n := keepers.length
  let low := (11 * n + 3) / 4
  { keys := fun i => keysAt aes k id keepers[i]! (2 * n + 10 * i) (phiE k 0) (phiF k) (phiSix k)
    top := fun s i => total k id none (phiE k s) (pieceK aes k 0 i)
    blinds := fun i => (total k id none (phiF k) (pieceF aes k (12 * n) i), total k id none (phiSix k) (pieceSix aes k (12 * n + low) i),
      total k id none (phiE k slot) (pieceK aes k (15 * n + low) i))
    own := keysAt aes k id k.me.val (2 * n + 10 * keepers.idxOf k.me.val) 1 1 1 }
end

variable [X : serac.Ext]
/-- **The draws of a release.** The program is built for all signers, views and slots, and the engine draws these values. -/
def Sources : Prop := Words64 → ∀ aes, Aes inferInstance aes → Aligns inferInstance → ∀ (sh : key.Share) k S vw (slot : Usize),
  Row sh.group.profile → Either k → Suits sh k → Chosen sh.group.profile S → slot.val < slots sh.group.profile →
  Yields sh k S vw slot (secrets aes k (digest "serac/release" (bytes sh.group.kid.val ++ vw)) (keepers sh S) slot.val)

end Refine.Serac
