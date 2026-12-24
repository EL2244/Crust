import Refine.Ogive.Statement.World
/-! # Parts, halves as bytes, and responses (sections 2 and 5) -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number)
open Fips204 (part)
open Refine.Mldsa (read)

/-- a - b modulo m, for values below m. -/
def subMod (a b m : ℕ) : ℕ := (a + m - b) % m
/-- The list of f 0 to f (n - 1). -/
def upTo {α : Type} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f

namespace Row
variable (ρ : Row)
/-! ## Parts -/
/-- The bracket [x]. -/
def bracket (x : ℕ) : ℕ := if ρ.L = 0 then (x % q + x % q / 2 ^ 10) / 2 ^ 13 else x % ρ.m
/-- Part(p), on the values of the group that place p leads (or of its pair) and of the group that it holds. -/
def partAt (form : Form) (p : ℕ) (led held : ℕ → ℕ) : List ℕ := upTo 768 fun i =>
  if form ≠ .three then ρ.bracket (led (i + 768 * (p % 2)))
  else if p = 0 then subMod (ρ.bracket (led i + held i)) (ρ.bracket (held (i + 768))) ρ.m
  else if p = 1 then subMod (ρ.bracket (held (i + 768) + led (i + 768))) (ρ.bracket (led i)) ρ.m
  else (ρ.bracket (held i) + ρ.bracket (led (i + 768))) % ρ.m
/-- Opened, on 1,536 values. -/
def opened (x : List ℕ) : Vec 6 Fq := fun p =>
  if ρ.L = 0 then ((2 * x[p.val]! + 2) * q / 2 ^ 11 : ℕ) else (x[p.val]! * (523776 / ρ.L) : ℕ)

/-! ## Halves as bytes -/
/-- The modulus is 1,024 or 512, with its bits. -/
def Even : Prop := ρ.L = 0 ∨ ρ.L = 32
def w : ℕ := if ρ.L = 0 then 10 else 9
/-- The digits in a full group, the number of groups, the digits in group n, and the bits of a group of n digits. -/
def full : ℕ := if ρ.L = 22 then 13 else 5
def groups : ℕ := 768 / ρ.full + 1
def digits (n : ℕ) : ℕ := min ρ.full (768 - ρ.full * n)
def span (n : ℕ) : ℕ := (ρ.L ^ n - 1).size
def digitBits : ℕ := 768 / ρ.full * ρ.span ρ.full + ρ.span (768 % ρ.full)
/-- The bytes h of a half. -/
def h : ℕ := if ρ.Even then 96 * ρ.w else 384 + (ρ.digitBits + 7) / 8
/-- Enc, on 768 values below m. -/
def enc (v : List ℕ) : Bytes :=
  if ρ.Even then pack ρ.w v else pack 4 (v.map (· / ρ.L)) ++ bitString ((List.range ρ.groups).flatMap fun n =>
    lowBits (ρ.span (ρ.digits n)) (Nat.ofDigits ρ.L (part (v.map (· % ρ.L)) (ρ.full * n) ρ.full)))
/-- The decoder of Enc. -/
def dec (b : Bytes) : Option (List ℕ) :=
  let group (n : ℕ) := field (b.drop 384) (ρ.span ρ.full * n) (ρ.span (ρ.digits n))
  if b.length ≠ ρ.h then none else if ρ.Even then some (upTo 768 fun p => field b (ρ.w * p) ρ.w)
  else if HoldsBits (b.drop 384) ρ.digitBits ∧ ∀ n < ρ.groups, group n < ρ.L ^ ρ.digits n then
    some (upTo 768 fun p => ρ.L * field b (4 * p) 4 + group (p / ρ.full) / ρ.L ^ (p % ρ.full) % ρ.L) else none
/-- The bytes that one pad reads, and the pad in these bytes. -/
def padBytes : ℕ := if ρ.Even then ρ.h else 1484
def pad (b : Bytes) : Option (List ℕ) :=
  let kept := ((b.drop 384).filter (·.val < 256 / ρ.L * ρ.L)).map (·.val % ρ.L)
  if ρ.Even then some (upTo 768 fun p => field b (ρ.w * p) ρ.w)
  else if 768 ≤ kept.length then some (upTo 768 fun p => ρ.L * field b (4 * p) 4 + kept[p]!) else none
/-- Pads: K pads in turn, from place a of a stream on. -/
def pads (x : Stream) (a K : ℕ) : Option (List (List ℕ)) := (List.range K).mapM fun j => ρ.pad (read x (a + ρ.padBytes * j) ρ.padBytes)
end Row
/-- The sum of two lists of values modulo m, and their difference. -/
def plus (m : ℕ) (a b : List ℕ) : List ℕ := List.zipWith (fun x y => (x + y) % m) a b
def minus (m : ℕ) (a b : List ℕ) : List ℕ := List.zipWith (subMod · · m) a b
/-- Add, on the halves x p of all places: half I, then half II. -/
def addHalves (form : Form) (m : ℕ) (x : ℕ → List ℕ) : List ℕ × List ℕ :=
  (plus m (x 0) (x 2), plus m (x 1) (x (if form = .three then 2 else 3)))

/-! ## Responses -/
/-- The prime p'. -/
abbrev P : ℕ := 2 ^ 20 - 3
/-- The first part of y + u W modulo p'. -/
def respond (y W : Pair) (u : ℤ) : List ℕ := List.ofFn fun p : Fin (5 * 256) => ((y.1 p + u * W.1 p) % P).toNat
/-- Mask. -/
def mask (x : Stream) : List ℕ := upTo 640 fun p => number (read x (10 * p) 10) % P
/-- The decoder of pack20, on 1,600 bytes. -/
def unpack20 (b : Bytes) : Option (List ℕ) :=
  let v := upTo 640 fun p => field b (20 * p) 20
  if ∀ x ∈ v, x < P then some v else none
end Refine.Ogive
