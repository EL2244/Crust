import Refine.Seed.Statement.Field
import Rust.VarveKeys.Funs
import Seed.Statement.Keys

/-!
# The Varve keys' arithmetic refines the model

The pure part of varve-keys maps the committee's values to an ML-KEM-1024 key and back. The claims say that the
secret (s, e) that the code derives from values and their public squares is Seed.Keys.secret, that the matrix
seed is Seed.Keys.rho, that packing and unpacking are Seed.Keys.pack and Seed.Keys.unpack with the reader's test
of range, and that the transforms and the product in NTT form are those of FIPS 203 in note 000014.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP varve_keys

/-! ## Vectors of ML-KEM -/

/-- 1,024 values as a vector of four polynomials of the model. -/
def kvec (l : List F) : _root_.Seed.Keys.Vec := fun i k => l.getD (256 * i.val + k.val) 0
/-- The square of a value has a root in [1, 1664]. -/
def HasRoot (g : F) : Prop := ∃ y : ℕ, 1 ≤ y ∧ y ≤ 1664 ∧ (y : F) * y = g
/-- The table of inverse roots: the inverse of the root in [1, 1664] of a square, and 0 elsewhere. -/
noncomputable def invRoot (g : F) : F := by classical exact if HasRoot g then (_root_.Seed.Keys.root g)⁻¹ else 0

/-- The secret from values a (or a party's points of them) and public squares q: the first 8,192 values whose square
is not 0 and has a root each add a times the inverse root, halved, to coefficient ⌊n / 4⌋, where n counts the earlier such values.
None if a square other than 0 has no root or fewer than 8,192 values are used. -/
noncomputable def secretWith (a q : List F) : Option (List F) := by
  classical
  let used := (List.range 8224).filter fun i => q.getD i 0 ≠ 0 ∧ HasRoot (q.getD i 0)
  exact if (∀ i < 8224, q.getD i 0 = 0 ∨ HasRoot (q.getD i 0)) ∧ 8192 ≤ used.length then
    some (List.ofFn fun c : Fin 2048 => ∑ e : Fin 4,
      a.getD (used.getD (4 * c.val + e.val) 0) 0 * invRoot (q.getD (used.getD (4 * c.val + e.val) 0) 0) * 2⁻¹)
  else none

/-- FIPS 203's NTT of one polynomial (Algorithm 9). -/
@[irreducible] def nttOne (f : Fin 256 → F) : Fin 256 → F := Seal.wrap <| fun m => (Standards.Fips203.NTT (.ofFn f))[m]
/-- Polynomial b of a list of values. -/
def block (l : List F) (b : ℕ) : Fin 256 → F := fun k => l.getD (256 * b + k.val) 0
/-- MultiplyNTTs (FIPS 203, Algorithm 11). -/
@[irreducible] def baseMul (a b : Fin 256 → F) : Fin 256 → F := Seal.wrap <| fun m =>
  (Standards.Fips203.MultiplyNTTs (.ofFn a) (.ofFn b))[m]

/-- ByteEncode12 (FIPS 203, Algorithm 5) of a vector in NTT form. -/
@[irreducible] def encoded (t : _root_.Seed.Keys.Vec) : List ℕ := Seal.wrap <|
  (Standards.Fips203.ByteEncode.vec 12 (m := 3329) (.ofFn fun i => .ofFn (nttOne (t i)))).toList.map (·.toNat)

/-! ## The claims -/

/-- Secrets: the table of inverse roots, the secret on values and public squares, and the model's secret when the
squares are true. -/
def Secrets [varve_keys.Ext] : Prop :=
  (secret.inverse_roots ⦃ r => r.length = 3329 ∧ Reduced r.val ∧ ∀ g : Fin 3329, fv r.val[g]! = invRoot g ⦄) ∧
  (∀ a q t : Slice U16, 8224 ≤ a.length → 8224 ≤ q.length → Reduced q.val → t.length = 3329 → Reduced t.val →
    (∀ g : Fin 3329, fv t.val[g]! = invRoot g) →
    secret.secret a q t ⦃ r => (∀ y ∈ r, Reduced y.val.val) ∧
      r.map (fun v => fvs v.val.val) = secretWith (fvs a.val) (fvs q.val) ⦄) ∧
  ∀ a : List F, a.length = 8224 → secretWith a (a.map fun x => x * x) =
    (_root_.Seed.Keys.secret fun u => a.getD u.val 0).map fun y => List.ofFn fun c : Fin 2048 =>
      y ⟨c.val / 1024, by omega⟩ ⟨c.val % 1024 / 256, by omega⟩ ⟨c.val % 256, by omega⟩

/-- The matrix seed, packing with the reader's test, and the test of short vectors. -/
def Packs [varve_keys.Ext] : Prop :=
  (∀ d : Slice U16, d.length = 44 → Reduced d.val →
    secret.matrix_seed d ⦃ r => Rust.number (Rust.bytes r.val) =
      (_root_.Seed.Keys.rho fun i => fv d.val[i.val]!).val ⦄) ∧
  (∀ s : Slice U16, 1024 ≤ s.length →
    secret.pack s ⦃ r => r.length = 205 ∧ Reduced r.val ∧
      ∀ g : Fin 205, fv r.val[g]! = _root_.Seed.Keys.pack (kvec (fvs s.val)) g ⦄) ∧
  (∀ u : Slice U16, secret.unpack u ⦃ r => (∀ y ∈ r, Reduced y.val) ∧ r.map (fun v => fvs v.val) =
    if u.length = 205 ∧ (∀ g < 204, u.val[g]!.val < 3125) ∧ u.val[204]!.val < 625 then
      some (List.ofFn fun c : Fin 1024 => _root_.Seed.Keys.unpack (fun g => fv u.val[g.val]!)
        ⟨c.val / 256, by omega⟩ ⟨c.val % 256, by omega⟩)
    else none ⦄) ∧
  ∀ v : Slice U16, secret.short v ⦃ b => (b = true ↔ ∀ x ∈ v.val, (fv x + 2).val ≤ 4) ⦄

/-- The transforms and the product of a matrix of the seed with a vector in NTT form. -/
def Transforms [varve_keys.Ext] : Prop :=
  (∀ v : Slice U16, v.length % 256 = 0 → ring.ntt v ⦃ r => r.length = v.length ∧ (Reduced v.val → Reduced r.val) ∧
    ∀ b < v.length / 256, block (fvs r.val) b = nttOne (block (fvs v.val) b) ⦄) ∧
  (∀ v : Slice U16, v.length % 256 = 0 → Reduced v.val → ring.inverse_ntt v ⦃ r => r.length = v.length ∧ Reduced r.val ∧
    ∀ b < v.length / 256, nttOne (block (fvs r.val) b) = block (fvs v.val) b ⦄) ∧
  ∀ (rho : Slice U8) (v : Slice U16), 1024 ≤ v.length →
    (∀ i j : Usize, i.val < 4 → j.val < 4 →
      hash.matrix_entry rho i j ⦃ e => e.length = 256 ∧ Reduced e.val ⦄) →
    ring.matrix_times rho v ⦃ r => r.length = 1024 ∧ Reduced r.val ∧
      ∃ A : Fin 4 → Fin 4 → Fin 256 → F,
        (∀ i j : Fin 4, ∀ i' j' : Usize, i'.val = i.val → j'.val = j.val →
          hash.matrix_entry rho i' j' ⦃ e => ∀ m : Fin 256, fv e.val[m]! = A i j m ⦄) ∧
        ∀ i : Fin 4, block (fvs r.val) i = ∑ j : Fin 4, baseMul (A i j) (block (fvs v.val) j) ⦄

/-- The product in NTT form is the model's product: for a matrix A and a vector s of polynomials with the negacyclic
product of Seed.Keys.app, the base products of their transforms sum to the transform of A s. -/
def Convolution : Prop := ∀ (A : _root_.Seed.Keys.Mat) (s : _root_.Seed.Keys.Vec) (i : Fin 4),
  ∑ j : Fin 4, baseMul (nttOne (A i j)) (nttOne (s j)) = nttOne (_root_.Seed.Keys.app A s i)

end Refine.Seed
