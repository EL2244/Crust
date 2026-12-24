import Refine.GraupelFhe.Statement.Values
import Rust.Std.Spec
import Digest.Proof.Transform
/-! # Invariants of the kernel's tables -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {p : ℕ}

/-- The words v are the n residues f. -/
def Res (v : List U32) (n : ℕ) (f : ℕ → ZMod p) : Prop := v.length = n ∧ ∀ k < n, v[k]!.val = (f k).val
/-- The words v begin with the n residues f. -/
def Pre (v : List U32) (n : ℕ) (f : ℕ → ZMod p) : Prop := n ≤ v.length ∧ ∀ k < n, v[k]!.val = (f k).val
theorem Res.pre {v : List U32} {n : ℕ} {f : ℕ → ZMod p} (h : Res v n f) : Pre v n f := ⟨h.1.ge, h.2⟩
theorem Res.congr {v : List U32} {n : ℕ} {f g : ℕ → ZMod p} (h : Res v n f) (e : ∀ k < n, f k = g k) : Res v n g :=
  ⟨h.1, fun k hk => e k hk ▸ h.2 k hk⟩

/-- A factor of Shoup's product. -/
def IsFactor (w : U32 × U32) (x : ZMod p) : Prop := w.1.val = x.val ∧ w.2.val = x.val * 2 ^ 32 / p
/-- A matrix of d rows, times the Montgomery factor. -/
def IsAxis (m : List U32) (d : ℕ) (M : ℕ → ℕ → ZMod p) : Prop :=
  m.length = d * d ∧ ∀ j < d, ∀ k < d, m[j * d + k]!.val = (2 ^ 32 * M j k).val
/-- The generator that fixes the normal basis of a root of order r. -/
def generator (r : ℕ) : ℕ := if r = 7 then 3 else 2
def forwardAxis (r : ℕ) (ω : ZMod p) (j k : ℕ) : ZMod p := ω ^ generator r ^ (j + k)
def inverseAxis (r : ℕ) (ω : ZMod p) (j k : ℕ) : ZMod p := (ω ^ (r - generator r ^ (j + k) % r) - 1) * (r : ZMod p)⁻¹

/-- The constants that products and sums read. -/
structure IsModulus (K : kernel.portable.Portable) (p : ℕ) : Prop where
  (prime : p.Prime) (large : 11 < p) (small : p < 2 ^ 30) (val : K.p.val = p) (inverse : K.inverse.val * p % 2 ^ 32 = 1)
  (r : K.r.val = 2 ^ 32 % p)
/-- The tables of a kernel, for the root ψ of order 512 and a root ω of order r for each odd prime r. -/
structure IsKernel (K : kernel.portable.Portable) (ψ : ZMod p) (odd : List (ℕ × ZMod p)) : Prop extends IsModulus K p where
  psi : ψ ^ 256 = -1
  row : (K.inverse_row.val : ZMod p) * 256 = 1
  twiddles : K.twiddles.val.length = 256 ∧ ∀ i < 256, IsFactor K.twiddles.val[i]! (Digest.Transform.zeta ψ i)
  inverses : K.inverse_twiddles.val.length = 256 ∧ ∀ i < 256, IsFactor K.inverse_twiddles.val[i]! (Digest.Transform.zeta ψ i)⁻¹
  primes : K.odd.val.map (·.val) = odd.map (·.1)
  roots : ∀ x ∈ odd, IsPrimitiveRoot x.2 x.1
  forward : K.matrices.val.length = odd.length ∧
    ∀ f, ∀ h : f < odd.length, IsAxis K.matrices.val[f]!.val (odd[f].1 - 1) (forwardAxis odd[f].1 odd[f].2)
  backward : K.inverse_matrices.val.length = odd.length ∧
    ∀ f, ∀ h : f < odd.length, IsAxis K.inverse_matrices.val[f]!.val (odd[f].1 - 1) (inverseAxis odd[f].1 odd[f].2)

/-- Entry i of the transform of one row. -/
def rowValue (ψ : ZMod p) (f : ℕ → ZMod p) (i : ℕ) : ZMod p := ∑ u ∈ range 256, f u * Digest.Transform.root ψ i ^ u
/-- Slot s of the transform of the small ring, in the order of the roots ψ, z and u. -/
def wholeValue (ψ z u : ZMod p) (c : ℕ → ZMod p) (s : ℕ) : ZMod p :=
  valueAt (Digest.Transform.root ψ (s % 256)) (z ^ 3 ^ (s / 2560)) (u ^ 2 ^ (s / 256 % 10)) c

/-- The order of the entries of a row leads from the root ψ to the root of the common order. -/
def EntryOrder (i : ℕ) (ψ : ZMod (prime i)) (order : Array U8 256#usize) : Prop :=
  (∀ j < 256, Digest.Transform.root ψ order.val[j]!.val = Digest.Transform.root (root i ^ 385) j) ∧
  ∀ j < 256, ∀ j' < 256, order.val[j]! = order.val[j']! → j = j'
/-- The order of the rows leads from the roots z and u to those of the common order. -/
def RowOrder (i : ℕ) (z u : ZMod (prime i)) (rows : List Usize) : Prop :=
  rows.length = 60 ∧ (∀ r < 60, rows[r]!.val < 60 ∧ z ^ 3 ^ (rows[r]!.val / 10) = (root i ^ 28160) ^ 3 ^ (r / 10) ∧
    u ^ 2 ^ (rows[r]!.val % 10) = (root i ^ 17920) ^ 2 ^ (r % 10)) ∧ ∀ r < 60, ∀ r' < 60, rows[r]! = rows[r']! → r = r'
/-- The tables of prime i in a Ring. -/
def IsLimb (i : ℕ) (L : opening.Limb) : Prop := ∃ ψ z u ψ₀ : ZMod (prime i),
  IsKernel L.whole ψ [(7, z), (11, u)] ∧ RowOrder i z u L.rows.val ∧ EntryOrder i ψ L.order ∧ IsKernel L.row ψ₀ [] ∧
  (i < 6 → L.crt.val = inverseMod (Q / prime i) (prime i))
/-- The portable kernel, which is the one kernel of the translated build. -/
def inner : kernel.Kernel → kernel.portable.Portable | .Portable K => K
/-- The tables of prime i on the public side, with the roots of their own orders. -/
structure IsPublicLimb (i : ℕ) (L : opening.public.PublicLimb) (ψ z u ψ₀ : ZMod (prime i)) : Prop where
  (whole : IsKernel (inner L.whole) ψ [(7, z), (11, u)]) (rows : RowOrder i z u L.rows.val) (order : EntryOrder i ψ L.order)
  (row : IsKernel (inner L.row) ψ₀ []) (rowOrder : EntryOrder i ψ₀ L.row_order)

theorem prime_eq : ∀ i < 8, prime i =
    [232798721, 234572801, 232207361, 231024641, 236346881, 236938241, 935925761, 931392001].getD i 1 := by decide +kernel
theorem prime_primes (i : Fin 6) : prime i = primes i := by revert i; decide +kernel
theorem reverse8_eq : ∀ j < 256, reverse8 j = Fips204.Ntt.brv j := by decide +kernel
theorem slotOf_eq (i s : ℕ) (c : ℕ → ZMod (prime i)) :
    slotOf i s c = wholeValue (root i ^ 385) (root i ^ 28160) (root i ^ 17920) c s := by
  rw [slotOf, wholeValue, Digest.Transform.root, reverse8_eq _ (Nat.mod_lt _ (by norm_num))]

end Refine.GraupelFhe
