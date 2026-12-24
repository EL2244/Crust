import Graupel.Acyclic.Statement.List
import Common.Tools.Product
/-! # Graupel with no key cycle: the table, the seed and the block in the clear

The dealer publishes the rows of the list. A row under a large key sk_j, or under ok in the larger ring, holds a form of
an earlier key, a seed value, a map of the signing key or Γ. The 24 rows in the smaller ring are those of
Graupel/Statement/Table. Payloads, gadgets and distributions are written as there, with the keys of the list in place of
the one key sk. The rows are grouped by their key. Keys and errors are drawn once, with no bound and no redraw.

The seed has 48 elements, one for each seed row, and step 1 of the block in the clear reads them with no further
rotation. Steps 2 to 4 are those of Graupel/Statement/Plain. -/
noncomputable section
namespace Graupel.Acyclic
open Classical Finset Function Common
open Common.Subgaussian (pi)

theorem chainPrime_ne_zero (i : ℕ) : chainPrime i ≠ 0 := by
  unfold chainPrime
  rw [List.getD_eq_getElem?_getD]
  cases h : chainPrimes[i]? with
  | none => exact one_ne_zero
  | some p => exact fun z => absurd ((show p = 0 from z) ▸ List.mem_of_getElem? h) (by decide)
instance instNeZeroRowQ (r : Row) : NeZero r.Q := ⟨List.prod_ne_zero fun h => (List.mem_append.1 h).elim
  (fun h => absurd (List.mem_of_mem_take h) (by decide)) fun h => let ⟨i, _, e⟩ := List.mem_map.1 h; chainPrime_ne_zero i e⟩
instance instNeZeroModulus (j : ℕ) : NeZero (keyModulus j) :=
  ⟨List.prod_ne_zero fun h => absurd (List.mem_of_mem_filter h) (by decide)⟩

/-! ## Keys and payloads -/
/-- The 39 large keys, by their places. -/
abbrev Chain := Fin 39 → Parts
/-- The large key with this name. No row holds a form of ok in this way. -/
def Chain.at (x : Chain) (n : KeyName) : Parts := if h : n.place < 39 then x ⟨n.place, h⟩ else 0
/-- The secrets of the rows in the larger ring, apart from ok: the large keys and the values w_r of the 48 seed rows. -/
abbrev SkSecret := Chain × (Fin 48 → Parts)
/-- The key, its square or its image. -/
def Form.of (f : Form) (v : Parts) : RingSk := match f with
  | .same => RingSk.element v | .square => RingSk.element v ^ 2 | .image m => RingSk.image m v
/-- The gadget of a switch at the prime p: the product of its special primes at the primes of its digit, and 0 at the
others. -/
def Row.gadget (r : Row) (p : ℕ) : ℕ := if p ∈ r.digit then r.specials.prod else 0
/-- The payload of a row at the prime p. -/
def Row.limb (r : Row) (x : SkSecret) (s : Pair) (γ : Gamma) (p : ℕ) : RingSk := match r.holds with
  | .switch n f => f.of (x.1.at n) * r.gadget p
  | .seed b => -RingSk.element (partsMul tpBar (x.2 b)) * inverseMod 769 p
  | .sbar i => RingSk.element (partsMul (fourthPower tpBar) (keyRowSum i s)) * inverseMod P4 p
  | .gamma => RingSk.element (Pi.single 0 (padded γ)) * roundedQuotient P4
/-- The payload of a row: its payloads at its primes, joined by numbers that are 1 at one prime and 0 at the others. -/
def Row.payload (r : Row) (x : SkSecret) (s : Pair) (γ : Gamma) : RingSk.Mod r.Q :=
  RingSk.reduce r.Q (r.primes.map fun p => (r.Q / p * inverseMod (r.Q / p) p : ℕ) * r.limb x s γ p).sum
/-- Independent sparse ternary keys. -/
def chainKeys : PMF Chain := each 39 fun _ => partsOf sparseTernary
/-- The keys, and seed values that are Gaussian of deviation 284.3. -/
def skSecrets : PMF SkSecret := do pure (← chainKeys, ← each 48 fun _ => partsOf (gauss 284.3))
/-- The error of a row: Gaussian of deviation 4.53, but none for a seed row, whose phase is w_r / tp. -/
def Row.error (r : Row) : PMF Parts := match r.holds with | .seed _ => pure 0 | _ => partsOf (gauss 4.53)
/-- One value for each row of a list, in the row's ring. -/
abbrev RowValues (l : List Row) := (i : Fin l.length) → RingSk.Mod l[i].Q
/-- Independent values for the rows of a list, each drawn from law and reduced modulo the row's modulus. -/
def rowDraws (law : Row → PMF Parts) (l : List Row) : PMF (RowValues l) :=
  (each _ fun i : Fin l.length => law l[i]).map fun e i => RingSk.reduce _ (RingSk.element (e i))

/-! ## The two families of rows -/
/-- The rows under the large keys, key by key. -/
abbrev rowsSk : Rows :=
  { R := (j : Fin 39) → RowValues (rowsUnder j), Sec := SkSecret, secret := skSecrets,
    into := fun x j _ => RingSk.reduce _ (RingSk.element (x.1 j)), noise := pi fun j => rowDraws Row.error (rowsUnder j) }
/-- The rows under the opening key ok: 18 rows of switches, the key row, three zero rows and 20 lock rows. -/
abbrev rowsOk : Rows :=
  { R := RowValues (rowsUnder 39) × RQ × (Fin 3 → RQ) × (Fin 20 → LockRing), Sec := Coefficients, secret := coefficientsOf ternary
    into := fun y => (fun _ => RingSk.reduce _ (RingSk.ofOk (RingOk.element y)), ringElement y, fun _ => ringElement y,
      fun _ => LockRing.element y)
    noise := do pure (← rowDraws Row.error (rowsUnder 39), ← okErrors) }
/-- The payloads of the rows under the large keys, for the signing key s and Γ. -/
def payloadSk (x : SkSecret) (s : Pair) (γ : Gamma) : rowsSk.R := fun j i => (rowsUnder j)[i].payload x s γ
/-- The payloads under ok that the large keys and s₁ give. -/
def payloadOkKey (x : SkSecret) (s1 : Vec 5 ℤ) : rowsOk.R :=
  (fun i => (rowsUnder 39)[i].payload x (s1, 0) 0, ringElement (padded s1) * roundedQuotient q, 0, 0)
/-- The lock secrets on the lock rows that hold them times 1. -/
def payloadOkLock (D : Fin 5 → LockSecret) : rowsOk.R := (0, 0, 0, lockPart 0 D)
/-- The lock secrets on the ten lock rows that hold them times ok. -/
def payloadOkMoved (D : Fin 5 → LockSecret) : rowsOk.R := (0, 0, 0, lockPart 1 D)
/-- The payloads of all rows under the opening key. -/
def payloadOk (sk : rowsSk.Sec) (s1 : Vec 5 ℤ) (g : Fin 5 → LockSecret) (ok : rowsOk.Sec) : rowsOk.R :=
  payloadOkKey sk s1 + payloadOkLock g + payloadOkMoved g * rowsOk.into ok
/-- The product of a ciphertext with lock secret k, which reads the lock rows alone, as in Graupel/Statement/Table. -/
def gswProduct (c0 c1 : rowsOk.R) : Fin 5 → CiphertextCoefficients → CiphertextCoefficients :=
  Graupel.gswProduct (0, c0.2) (0, c1.2)

/-! ## The seed and step 1 of the block -/
/-- The seed: 48 plaintexts k_n, read at the row 20 z + m and the position a. -/
abbrev GeneratorSeed := Fin 48 → Fin 60 → Fin 256 → SlotField
instance : Fintype GeneratorSeed := inferInstance
/-- Element n of the seed is the seed value w_n modulo tp, read at the slots. -/
def seedOf (w : Fin 48 → Parts) : GeneratorSeed := fun n r a => FieldP2.toSlot (slotValue (spotOf r a).1 (spotOf r a).2 (w n))
/-- The residue φ_i at row r and position a: the trace of an inner product of length 384 between public values and the
seed. Element n of the seed is read at rot(a, 16 g), the place of its factor. -/
def residue (K : GeneratorSeed) (α : Streams) (i : Fin 8) (r : Fin 60) (a : Fin 256) : ZP :=
  2 * (∑ g : Fin 8, ∑ n : Fin 48, (α i g n (rotate a (16 * g))).times (K n r (rotate a (16 * g)))).1
/-- The residues of the block with the public values α. -/
def residues (K : GeneratorSeed) (α : Streams) : Residues := fun j t π =>
  (residue K α ⟨2 * π, by omega⟩ j.1 (slotPosition j.2 t), residue K α ⟨2 * π + 1, by omega⟩ j.1 (slotPosition j.2 t))
/-- The block of a seed and public values. -/
def generate (seed : GeneratorSeed) (α : Streams) : PlainBlock := fun j t π => stepMaps π (residues seed α j t π)
end Graupel.Acyclic
