import Refine.Pingo.Statement.Engine
import Refine.Pingo.Proof.Base
/-! # What words of the engine stand for -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable (τ : Tower)

/-- Bit i of a number, as an element. -/
def bitE (x i : ℕ) : τ.E := (x.testBit i).toNat
/-- A plane of 32 bits. -/
def plane (x : ℕ) : τ.E := ∑ a ∈ range 32, bitE τ x a * τ.Z ^ a
/-- The element with the eight planes p. -/
def planes (p : ℕ → ℕ) : τ.E := ∑ c ∈ range 8, τ.z ^ c * plane τ (p c)
def extVal (x : ext.Ext) : τ.E := planes τ fun c => (x.val[c]!).val
/-- The element of K at attempt k, in eight planes of W words. -/
def wireAt (w : List U64) (W k : ℕ) : τ.E := ∑ c ∈ range 8, bitE τ (w[c * W + k / 64]!).val (k % 64) * τ.z ^ c
def IsWire (W n : ℕ) (w : small.Wire) (x : ℕ → τ.E) : Prop := w.val.length = 8 * W ∧ ∀ k < n, wireAt τ w.val W k = x k
/-- Words that hold the bits e for n attempts. -/
def IsBits (W n : ℕ) (w : List U64) (e : ℕ → Bit) : Prop := w.length = W ∧ ∀ k < n, (((w[k / 64]!).val.testBit (k % 64)).toNat : Bit) = e k

abbrev Run := Std.Array U32 32#usize
abbrev Runs := Std.Array Run 8#usize
def runAt (x : Runs) (i : ℕ) : τ.E := planes τ fun c => ((x.val[c]!).val[i]!).val
/-- Masks: each word is zero or all ones, and the eight words of a place stand for an element of K. -/
def IsMasks (m : Runs) (y : ℕ → τ.E) : Prop := (∀ c < 8, ∀ i < 32, ((m.val[c]!).val[i]!).val = 0 ∨ ((m.val[c]!).val[i]!).val = 2 ^ 32 - 1) ∧
  ∀ i < 32, ∑ c ∈ range 8, bitE τ ((m.val[c]!).val[i]!).val 0 * τ.z ^ c = y i
def IsVector (v : check.Vector) (n : ℕ) (X : ℕ → τ.E) : Prop := (∀ c < 8, (v.planes.val[c]!).length = n) ∧
  (∀ i < n, planes τ (fun c => ((v.planes.val[c]!).val[i]!).val) = X i) ∧ ∀ i, n ≤ i → X i = 0
def IsRight (y : check.Right) (n : ℕ) (Y : ℕ → τ.E) : Prop := match y with
  | .Small b => b.length = n ∧ (∀ i < n, τ.byte (b.val[i]!).val = Y i) ∧ ∀ i, n ≤ i → Y i = 0
  | .Wide v => IsVector τ v n Y
def IsClaim (c : check.Claim) (n : ℕ) (t : Triple τ.E) : Prop := IsVector τ c.x n t.X ∧ IsRight τ c.y n t.Y ∧ extVal τ c.z = t.Z
def IsSmall (y : check.Right) : Prop := match y with | .Small _ => True | .Wide _ => False

/-- The factors and the rest of an output, for each attempt. -/
abbrev Row := List ((ℕ → τ.E) × (ℕ → τ.E)) × (ℕ → τ.E)
def IsPairs (W n : ℕ) (v : List (small.Wire × small.Wire)) (l : List ((ℕ → τ.E) × (ℕ → τ.E))) : Prop :=
  List.Forall₂ (fun a b => IsWire τ W n a.1 b.1 ∧ IsWire τ W n a.2 b.2) v l
def IsLine (W n : ℕ) (l : check.Line) (x : Row τ) : Prop := IsPairs τ W n l.products.val x.1 ∧ IsWire τ W n l.rest x.2
/-- The batch of rows under the weights w, for n attempts. -/
def batchOf (n : ℕ) (rows : List (Row τ)) (w : ℕ → ℕ → τ.E) (last : τ.E) : Triple τ.E :=
  let l := rows.zipIdx.flatMap fun x => x.1.1.flatMap fun t => (List.range n).map fun a => (w x.2 a * t.1 a, t.2 a)
  ⟨fun i => (l[i]?.map (·.1)).getD (if i = l.length then last else 0), fun i => (l[i]?.map (·.2)).getD 0,
    (rows.zipIdx.map fun x => ∑ a ∈ range n, w x.2 a * x.1.2 a).sum⟩

variable {Γ : Family}
/-- The parts of the key of a rig. -/
structure IsParts (p : Parts) (R : Rig Γ) : Prop where
  row : OnRow p.d Γ.row
  set : nats p.set.val = List.ofFn R.K.party
  place : p.place.val = R.K.j
  seeds : IsSeeds Γ.places p.seeds R.K.j (fun U => word (Seeds.group R.K.S U)) R.K.seed
  pairs : p.pairs.val.map (bytes ·.val) = List.ofFn R.K.pair
/-- Planes hold the points of the bits of the streams f. -/
def IsPlanes (R : Rig Γ) (p : draw.Planes) (f : Sets Γ.row.T Γ.row.f → Flow) (words : ℕ) : Prop :=
  p.words.val = words ∧ p.planes.length = 8 * words ∧
  ∀ i < 64 * words, wireAt R.τ p.planes.val words i = R.π.point (fun U => ((bitsOf (f U) i).toNat : R.τ.E)) R.K.j

end Refine.Pingo.Eng
