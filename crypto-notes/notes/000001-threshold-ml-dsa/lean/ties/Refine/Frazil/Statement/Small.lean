import Refine.SeedEngine.Statement.Keys
import Rust.Frazil.Funs.Small
/-! # Residues modulo M₀, its primes and p', and packed vectors

The moduli of section 7 of specs/frazil.md, and the calls of small.rs. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.small (Modulus)
open Common (Bytes)
open Refine.Mldsa (Gives read)

/-- BelowM reads strings of two bytes for a modulus under 256 and of four bytes above, and keeps those under the greatest multiple. -/
def widthM (m : ℕ) : ℕ := if m < 256 then 2 else 4
def roomM (m : ℕ) : ℕ := 2 ^ (8 * widthM m) / m * m
/-- BelowM from place i on: the value and the next place, if such a string follows. -/
def belowM (m : ℕ) (t : Tape) (i : ℕ) : Option (ℕ × ℕ) :=
  let w := widthM m
  if h : ∃ k, number (read t (i + w * k) w) < roomM m then some (number (read t (i + w * Nat.find h) w) % m, i + w * Nat.find h + w)
  else none
/-- n values in turn. -/
def manyBelowM (m : ℕ) (t : Tape) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => (belowM m t i).bind fun a => (manyBelowM m t n a.2).map fun b => (a.1 :: b.1, b.2)
/-- n_p, the least number with p^n_p ≥ 2^256. -/
def countFor (p : ℕ) : ℕ := Nat.clog p (2 ^ 256)
/-- The packed form of a vector for p. -/
def packed (p : ℕ) (v : List ℕ) : Bytes := le 33 (Nat.ofDigits p v)
/-- The n residues of a packed form, unless its number is p^n or more. -/
def unpacked (p n : ℕ) (b : Bytes) : Option (List ℕ) :=
  if number b < p ^ n then some ((List.range n).map fun i => number b / p ^ i % p) else none
/-- The point of holder j. -/
def pointM (m j : ℕ) : ZMod m := (j + 1 : ℕ)

/-- r is the modulus m, from 2 to under 2^31. -/
def IsSmallModulus (r : Modulus) (m : ℕ) : Prop := 2 ≤ m ∧ m < 2 ^ 31 ∧ r.m.val = m ∧ r.over.val = (2 ^ 64 - 1) / m
/-- The word r is the residue y. -/
def IsM {m : ℕ} (r : U64) (y : ZMod m) : Prop := r.val = y.val

/-- **Arithmetic.** Weights need a modulus from 32 on whose prime factors lie above the number n of holders. -/
def Residues : Prop := (∀ m : U64, 2 ≤ m.val → m.val < 2 ^ 31 → Modulus.new m ⦃ r => IsSmallModulus r m.val ⦄) ∧
  ∀ r m, IsSmallModulus r m → ∀ a b : U64,
    Modulus.reduce r a ⦃ x => x.val = a.val % m ⦄ ∧ (a.val + b.val < 2 ^ 64 → Modulus.add r a b ⦃ x => IsM x (a.val + b.val : ZMod m) ⦄) ∧
    (a.val < 2 ^ 63 → b.val ≤ m → Modulus.sub r a b ⦃ x => IsM x (a.val - b.val : ZMod m) ⦄) ∧
    (a.val * b.val < 2 ^ 64 → Modulus.mul r a b ⦃ x => IsM x (a.val * b.val : ZMod m) ⦄) ∧
    (a.val.Coprime m → Modulus.inverse r a ⦃ x => IsM x (Ring.inverse (a.val : ZMod m)) ⦄) ∧
    ∀ n ≤ 32, 32 ≤ m → (∀ x, 1 ≤ x → x ≤ n → x.Coprime m) → ∀ (U : U32) (j : Usize), U.val < 2 ^ n → j.val < n →
      Modulus.phi r U j ⦃ x => IsM x (phi (pointM m) 0 U.val j.val) ⦄ ∧ Modulus.lagrange r U j ⦃ x => IsM x (weight (pointM m) 0 U.val j.val) ⦄

/-- **Draws and packed vectors.** draw returns if the stream holds enough good strings, and unpack reads 33 bytes. Packing and reading
undo each other on 33 bytes. -/
def Vectors : Prop := Words64 → ∀ r m, IsSmallModulus r m →
  (∀ st t i (out : Slice U64) l j, Gives st t i → manyBelowM m t out.val.length i = some (l, j) →
    Modulus.draw r st out ⦃ st' x => nats x.val = l ∧ (∀ y ∈ l, y < m) ∧ Gives st' t j ⦄) ∧
  Modulus.count r ⦃ n => n.val = countFor m ⦄ ∧ small.PACKED.val = 33 ∧
  (∀ v : Slice U64, (∀ x ∈ v.val, x.val < 2 ^ 32) → Modulus.pack r v ⦃ x => bytes x.val = packed m (nats v.val) ⦄) ∧
  (∀ (b : Slice U8) (n : Usize), 33 ≤ b.val.length → n.val < 2 ^ 32 →
    Modulus.unpack r b n ⦃ x => x.map (nats ·.val) = unpacked m n.val ((bytes b.val).take 33) ⦄) ∧
  (∀ v : List ℕ, (∀ x ∈ v, x < m) → m ^ v.length ≤ 2 ^ 264 → unpacked m v.length (packed m v) = some v) ∧
  ∀ (b : Bytes) n v, b.length = 33 → unpacked m n b = some v → packed m v = b

end Refine.Frazil
