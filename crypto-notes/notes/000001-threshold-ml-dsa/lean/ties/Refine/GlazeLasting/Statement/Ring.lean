import Rust.GlazeLastingRing.Funs
import Refine.GlazeLasting.Statement.Arith
import Refine.MoulinUnaided.Statement.Forms
import Moulin.Model.Functions
/-! # The ring modulo Q and modulo P (section 2 of specs/glaze-lasting.md)

A list of 256 c values is c elements in a row. -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical Finset
open Moulin (Fp P)
open MoulinUnaided.Wire (Holding)

/-- Value i of entry u of a_j is draw k i + u of A[j], at the rank k. -/
def entry (k : ℕ) (A : List (List ZQ)) (j u i : ℕ) : ZQ := (A[j]!)[k * i + u]!
/-- The value holds the vectors a_j of this rank. -/
def IsVectors (V : ring.Vectors) (rank : ℕ) (A : List (List ZQ)) : Prop :=
  V.samples.val = A.length ∧ V.rank.val = rank ∧ A.length ≤ 64 ∧ rank ≤ 64 ∧ V.hat.val.length = 64 * A.length * rank ∧
  ∀ g < 64, ∀ j < A.length, ∀ u < rank, IsFour (2 ^ 27) V.hat.val[(g * A.length + j) * rank + u]! fun l => entry rank A j u (4 * g + l)

namespace Ring
/-- The list of n values whose place 256 j + i holds f j i. -/
def each {α : Type} (n : ℕ) (f : ℕ → ℕ → α) : List α := (List.range n).map fun k => f (k / 256) (k % 256)

/-! ## Modulo P -/
def slotsOf (x : List Fp) : List Fp := each x.length fun j i => Moulin.Proof.ntt (fun u : Fin 256 => x[256 * j + u]!) (.ofNat 256 i)
/-- The inverse of slotsOf. Unslot of the text is 256 times this map. -/
def unslot (w : List Fp) : List Fp := each w.length fun j i => Moulin.Proof.intt (fun k : Fin 256 => w[256 * j + k]!) (.ofNat 256 i)
/-- The centred integers phi with ⟨phi, v⟩ = ⟨w, slots of v⟩ modulo P. -/
def functional (w : List Fp) : List ℤ := each w.length fun j u => (∑ k ∈ range 256, w[256 * j + k]! * Moulin.Proof.psi ^ ((2 * k + 1) * u)).valMinAbs
/-- What leaves of a share x of a product, and Decode. -/
def topBits (x : ZQ) (bits : ℕ) : ℕ := (2 ^ (bits + 1) * (x / P).val + Q) / (2 * Q) % 2 ^ bits
def decode (sums : List ℕ) (bits : ℕ) : List Fp := slotsOf (sums.map fun s => -(Q : Fp) * ((P * s + 2 ^ (bits - 1)) / 2 ^ bits : ℕ))

class Slots : Prop where
  slots : ∀ x : Slice I64, 256 ∣ x.length → ring.slots x ⦃ r => Holding r.val (slotsOf (x.val.map fun a => (a.val : Fp))) ⦄
  fromSlots : ∀ (w : Slice U64) v, Holding w.val v → 256 ∣ v.length → ring.from_slots w ⦃ r => Holding r.val (unslot v) ⦄
  functional : ∀ (w : Slice U64) v, Holding w.val v → 256 ∣ v.length → v.length ≤ 2 ^ 24 →
    ring.functional w ⦃ r => r.val.map (·.val) = functional v ⦄
  topBits : ∀ x v (bits : U32), IsZ x v → bits.val ≤ 52 → ring.top_bits x bits ⦃ r => r.val = topBits v bits.val ⦄
  decode : ∀ (s : Slice U64) (bits : U32), 256 ∣ s.length → 9 ≤ bits.val → bits.val ≤ 64 →
    ring.decode s bits ⦃ r => Holding r.val (decode (nats s.val) bits.val) ⦄

/-! ## Modulo Q -/
/-- The transforms, and the three maps on the vectors A of a rank. -/
structure Fns where
  (forward backward : List ZQ → List ZQ)
  (inner quadratic adjoint : ℕ → List (List ZQ) → List ZQ → List ZQ)

class Laws (O : outParam Fns) : Prop where
  forward : ∀ (x : Slice zq.Zq) v, AreZ x.val v → 256 ∣ v.length → v.length ≤ 2 ^ 24 →
    ring.forward x ⦃ r => AreZ r.val (O.forward v) ∧ r.length = v.length ⦄
  backward : ∀ (x : Slice zq.Zq) v, AreZ x.val v → 256 ∣ v.length → v.length ≤ 2 ^ 24 →
    ring.backward x ⦃ r => AreZ r.val (O.backward v) ∧ r.length = v.length ⦄
  inner : ∀ V k A (x : Slice zq.Zq) v, IsVectors V k A → AreZ x.val v → v.length = 256 * k →
    V.inner x ⦃ r => AreZ r.val (O.inner k A v) ∧ r.val.length = 256 * A.length ⦄
  quadratic : ∀ V k A (x : Slice zq.Zq) v, IsVectors V k A → AreZ x.val v → v.length = 256 * (k * (k + 1) / 2) →
    V.quadratic x ⦃ r => AreZ r.val (O.quadratic k A v) ∧ r.val.length = 256 * A.length ⦄
  adjoint : ∀ V k A (x : Slice zq.Zq) v, IsVectors V k A → AreZ x.val v → v.length = 256 * A.length →
    V.adjoint x ⦃ r => AreZ r.val (O.adjoint k A v) ∧ r.val.length = 256 * k ⦄

def psi : ZQ := 5 ^ ((Q - 1) / 512)
/-- Value i of an element is that at this root of X^256 + 1. -/
def root (i : ℕ) : ZQ := psi ^ (2 * Fips204.bitRev8 i + 1)
def forward (x : List ZQ) : List ZQ := each x.length fun j i => ∑ u ∈ range 256, x[256 * j + u]! * root i ^ u
def backward (x : List ZQ) : List ZQ := each x.length fun j u => (∑ i ∈ range 256, x[256 * j + i]! / root i ^ u) / 256
/-- Each element with X turned into 1/X. -/
def flip (x : List ZQ) : List ZQ := each x.length fun j u => if u = 0 then x[256 * j]! else -x[256 * j + (256 - u)]!
/-- The place of entry (u, v), for u ≤ v, in the upper triangle by rows. -/
def place (k u v : ℕ) : ℕ := ∑ s ∈ range u, (k - s) + (v - u)
def text : Fns where
  forward := forward
  backward := backward
  inner k A x := each (256 * A.length) fun j i => ∑ u ∈ range k, entry k A j u i * x[256 * u + i]!
  quadratic k A t := each (256 * A.length) fun j i => ∑ u ∈ range k, ∑ v ∈ Ico u k,
    (if u = v then 1 else 2) * entry k A j u i * entry k A j v i * t[256 * place k u v + i]!
  adjoint k A g := flip (backward (each (256 * k) fun u i => ∑ j ∈ range A.length, (forward (flip g))[256 * j + i]! * entry k A j u i))

/-- **The calls modulo P compute slots, the functional of weights, the bits of a product and Decode.** -/
def SlotsClaim : Prop := ∀ [Arith.Laws], Slots
/-- **The calls modulo Q compute values at the roots and the three maps on vectors**, on the laws of residues. backward undoes forward. -/
def Claim : Prop := (∀ [Arith.Laws] [Quad.Laws], Laws text) ∧ ∀ x : List ZQ, 256 ∣ x.length → backward (forward x) = x
end Ring
end Refine.GlazeLasting
