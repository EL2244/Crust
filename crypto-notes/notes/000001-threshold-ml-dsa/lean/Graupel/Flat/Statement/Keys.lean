import Graupel.Statement.Lock
import Graupel.Statement.Rejection
/-! # Flat Graupel: the two keys in the clear

The generator makes two more secrets for each attempt. The gate key has 42 residues modulo P and masks w. The unlock
key has 2,816 signs and masks z, and the lock carries it. This file defines both in the clear, the public matrices that
turn them into masks, and the terms that they add to the lock. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common

/-! ## A block in the clear -/
/-- The public values of the ninth residue. -/
abbrev Ninth := Fin 8 → Fin 48 → Fin 256 → SlotField
/-- The public values of one block: those of the base's eight residues, and those of the ninth. -/
abbrev Streams := Graupel.Streams × Ninth
instance : Fintype Streams := inferInstance
/-- The quarter of the ninth residue at each row 20 z + m and each position a. -/
abbrev Quarters := Fin 60 → Fin 256 → ℤ
/-- A block in the clear: the base's block, and these quarters. -/
abbrev Clear := PlainBlock × Quarters
instance : Nonempty (Streams × Clear) := ⟨((fun _ _ _ _ => 0, fun _ _ _ => 0), fun _ _ _ => 0, fun _ _ => 0)⟩
/-- The block of a seed and public values. -/
def generate (K : GeneratorSeed) (α : Streams) : Clear :=
  (Graupel.generate K α.1, fun r a => quarter (residue K (fun _ => α.2) 0 r a))
/-- A block on uniform residues. -/
def freshClear : PMF Clear :=
  Rejection.idealBlock.bind fun b => (unif (Fin 60 → Fin 256 → ZP)).map fun φ => (b, fun r a => quarter (φ r a))

/-! ## The unlock key -/
/-- Eleven polynomials of 256 signs. -/
abbrev UnlockKey := Vec 11 ℤ
/-- The sign that polynomial j reads from the quarter h: the first sign for even j, and the second for odd j. -/
def rawSign (j : ℕ) (h : ℤ) : ℤ := if j % 2 = 0 then 1 - 2 * (h / 2) else 1 - 2 * (h % 2)
/-- Polynomial j of the key of position k reads row 6 k + j / 2. -/
def unlockKey (h : Quarters) (k : Fin 7) : UnlockKey := fun i =>
  rawSign (i / 256) (h ⟨6 * k + i / 512, by omega⟩ ⟨i % 256, by omega⟩)
/-- The distribution of an unlock key on uniform residues. -/
def unlockKeys : PMF UnlockKey := (unif (Fin 6 → Fin 256 → ZP)).map fun φ i =>
  rawSign (i / 256) (quarter (φ ⟨i / 512, by omega⟩ ⟨i % 256, by omega⟩))

/-! ## The gate key -/
/-- The two entries of W₈ that entry n = 14 c + l of the key of position k reads. -/
def gateSpot (k : Fin 7) (n : Fin 42) (second : Bool) : Spot :=
  (if second then ![14, 16, 18] ⟨n / 14, by omega⟩ else ![10, 12, 13] ⟨n / 14, by omega⟩,
    .ofNat 256 (if n.val % 14 < 10 then 16 * (n % 14) + k + 96 else 16 * (n % 14) + k - 57))
/-- Entry n of the key, as an integer. -/
def gateEntry (b : PlainBlock) (k : Fin 7) (n : Fin 42) : ℤ :=
  arrayW b 8 (gateSpot k n false) + 32 * arrayW b 8 (gateSpot k n true)
/-- A gate key, read modulo P. -/
abbrev GateKey := Fin 42 → ZP
def gateKey (b : PlainBlock) (k : Fin 7) : GateKey := fun n => gateEntry b k n
/-- The distribution of a gate key on uniform residues. -/
def gateKeys : PMF GateKey := (unif (Fin 42 → (ZP × ZP) × ZP × ZP)).map fun φ n =>
  (Rejection.unitValue (φ n).1 + 32 * Rejection.unitValue (φ n).2 : ℤ)
/-- A key as the coordinator reports it: 42 values of ten bits. -/
abbrev Report := Fin 42 → Fin 1024
/-- The report, read modulo P. -/
def Report.key (r : Report) : GateKey := fun n => (r n).val
/-- Each entry lies below P. -/
def Report.Formed (r : Report) : Prop := ∀ n, (r n).val < P
/-- The report is the encoding of the key. -/
def Report.Names (r : Report) (gk : GateKey) : Prop := ∀ n, (r n).val = (gk n).val

/-! ## The public matrices -/
/-- The matrix M_w, whose entries are read on [-384, 384]. -/
abbrev WMatrix := Fin (6 * 256) → Fin 42 → ZP
instance : Fintype WMatrix := inferInstance
/-- The matrix M of five rows and eleven columns of polynomials modulo P ^ 4, read centred. -/
abbrev ZMatrix := Fin 5 → Fin 11 → Fin 256 → ZMod P4
instance : Fintype ZMatrix := inferInstance
/-- The last stream: on each of six lines, the row of B₄ (index 0) and the rows of C₀ to C₄₁ (indices 1 to 42). -/
abbrev LastStream := Fin 6 → Fin 43 → LockRow ZP
instance : Fintype LastStream := inferInstance
/-- The product M_w gk modulo P. -/
def wProduct (W : WMatrix) (gk : GateKey) (i : Fin (6 * 256)) : ZP := ∑ n, W i n * gk n
/-- The integer part of q (M_w gk mod P) / P. -/
def wMask (W : WMatrix) (gk : GateKey) : Vec 6 Fq := fun i => (q * (wProduct W gk i).val / P : ℕ)
/-- Its fraction. -/
def wFraction (W : WMatrix) (gk : GateKey) : Vec 6 ℝ := fun i => (q * (wProduct W gk i).val % P : ℕ) / P
/-- The masked sum x less the rounded mask of a key. The challenge is picked on this vector. -/
def unmasked (W : WMatrix) (x : Rounded) (gk : GateKey) : Rounded := x - round14 (wMask W gk)
/-- The product M uk modulo P ^ 4. -/
def zProduct (M : ZMatrix) (uk : UnlockKey) : Vec 5 (ZMod P4) := fun i =>
  ∑ j, ringMul (M i.divNat j) (fun n => (uk n : ZMod P4)) j i.modNat

/-! ## The lock -/
/-- The number of places for T signers: 704, 939 or 1,408. -/
def lockLength (T : ℕ) : ℕ := (2816 + lockBits T - 1) / lockBits T
theorem lockLength_le (T : ℕ) : lockLength T ≤ 1408 := by unfold lockLength lockBits; split_ifs <;> omega
/-- The weight of sign j of a place. -/
def signWeight (T j : ℕ) : ℕ := P4 / 2 ^ (lockBits T + 1 - j)
/-- What place π carries: its signs of the key with their weights, over P ^ 4. A sign past the end is 1. -/
def signCode (T : ℕ) (uk : UnlockKey) (π : ℕ) : ℝ := ∑ j ∈ range (lockBits T),
  signWeight T j * (if h : lockBits T * π + j < 11 * 256 then uk ⟨_, h⟩ else 1 : ℤ) / P4
/-- The last term of the lock's mask, ((1 - b) B₄ + Σ d_l C_l) g₄ / P, for r = 1 - b and d = gk - gk'. -/
def lastTerm (X : LastStream) (g : LockSecret) (r : ℤ) (d : GateKey) (π : LockPlace) : ℝ :=
  if h : π.val / 256 < 6 then
    (lockDot ((r : ZP) • X ⟨_, h⟩ 0 + ∑ n, d n • X ⟨_, h⟩ n.succ) (fun k => (g k : ZP)) π.modNat).val / P else 0
end Graupel.Flat
