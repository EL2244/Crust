import Spec.Frodo
import Gen.Verus
import Standards.Fips197.Fast
import Standards.Fips202.Fast

/-!
Runs the definitions of `Spec/` or of `Gen/Verus.lean` on data. `tools/vectors.py` builds and calls it.

    vectors spec|verus    a line is the name of a definition and its arguments, numbers or x and bytes

The answer is a line of bytes, or whether a statement holds.
-/

open FrodoAsm

abbrev Bytes := List (BitVec 8)

-- Compiled code calls the fast twins that note 000014 proves equal to its definitions.
open Keccak Frodo in
recompile keccak_f cipher aes_entry shake128 two_rounds index_term

/-! ## Statements decided -/

def every : List (BitVec 8) := (List.range 256).map (.ofNat 8)

/-- A value that Verus leaves unspecified is reported, but for an entry out of range: its default is computed
at every access, and is zero. -/
instance : Verus.Unspecified where
  index _ _ := default
  subrange _ _ _ := panic! "subrange"
  div_zero _ := panic! "div"
  mod_zero _ := panic! "mod"
  asNat _ := panic! "nat"
  asU _ _ := panic! "word"
  choose p := (every.find? p).getD 0
  choose_spec p c h := by
    cases e : every.find? p with
    | some x => exact List.find?_some e
    | none => exact absurd h (List.find?_eq_none.mp e c (List.mem_map.mpr ⟨c.toNat, by simpa using c.isLt, by simp⟩))

instance {m n : Nat} {P : Nat → Nat → Prop} [∀ i j, Decidable (P i j)] :
    Decidable (∀ i j, i < m → j < n → P i j) :=
  decidable_of_iff (∀ i, i < m → ∀ j, j < n → P i j) ⟨fun h i j a => h i a j, fun h i a j => h i j a⟩

instance below {n : Int} {P : Int → Prop} [∀ i, Decidable (P i)] : Decidable (∀ i, 0 ≤ i ∧ i < n → P i) :=
  decidable_of_iff (∀ i : Nat, i < n.toNat → P i)
    ⟨fun h i a => by have := h i.toNat (by omega); rwa [Int.toNat_of_nonneg a.1] at this,
      fun h i a => h i (by omega)⟩

instance {m n : Int} {P : Int → Int → Prop} [∀ i j, Decidable (P i j)] :
    Decidable (∀ i j, 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < n → P i j) :=
  decidable_of_iff (∀ i, 0 ≤ i ∧ i < m → ∀ j, 0 ≤ j ∧ j < n → P i j)
    ⟨fun h i j a => h i ⟨a.1, a.2.1⟩ j a.2.2, fun h i a j b => h i j ⟨a.1, a.2, b⟩⟩

/-- Whether the statement holds, by the definition at its head. -/
macro "holds " f:ident args:(ppSpace term:max)* : term =>
  `(@decide ($f $args*) (by unfold $f; infer_instance))

/-! ## The two sides -/

def pieces (k : Nat) (b : Bytes) : List Bytes :=
  let a := b.toArray
  (List.range (a.size / k)).map fun i => (a.extract (k * i) (k * i + k)).toList

def unwords (l : List Int) : Bytes := l.flatMap fun x => [.ofInt 8 x, .ofInt 8 (x / 256)]

def truth (b : Bool) : Bytes := [if b then 1 else 0]

/-- The products of each row of `x` with each row of `y`, rows of `n` words. -/
def products (dot : Array Int → Array Int → Int) (word : Bytes → Int) (n : Nat) (x y : Bytes) : Bytes :=
  let rows (m : Bytes) := (pieces (2 * n) m).map fun r => ((pieces 2 r).map word).toArray
  let y := rows y
  unwords ((rows x).flatMap fun a => y.map fun b => dot a b % 0x10000)

open Frodo in
def spec : String → List Nat → List Bytes → Option Bytes
  | "cipher", [], [b, w] => cipher b w
  | "aes_entry", [i, j], [w] => unwords [aes_entry w i j]
  | "aes_row", [i, n], [w] => (List.range (n / 8)).flatMap fun j => cipher (aes_input i (8 * j)) w
  | "shake_row", [i, n], [seed] => shake128 (row_input seed i) (2 * n)
  | "sponge", [168, k], [m] => shake128 m k
  | "sponge", [136, k], [m] => open Standards in
    (bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb m) (8 * k))).toList
  | "squeezed", [r, k], [s] => squeezed (lanes_of s) r k
  | "sample_word", [], [t, b] => unwords ((pieces 2 b).map fun r => sample_word t (word r 0) % 0x10000)
  | "dot", [n], [x, y] => products (fun a b => dot n (a[·]!) (b[·]!)) (word · 0) n x y
  | "permuted", [], [a, b] =>
    truth (holds permuted ((pieces 200 a).flatMap lanes_of) ((pieces 200 b).flatMap lanes_of))
  | "samples", [], [t, b, o] => truth (holds samples t b o)
  | "all_small", [], [m] => truth (@decide (all_small m) (by unfold all_small small; infer_instance))
  | "is_as", [n, d, f, c], [a, s, o] => truth (holds is_as n (fun i => stored a d (i - f)) f c s o)
  | "is_sa", [t, n], [a, s, o] =>
    let a := ((pieces 2 a).map (word · 0)).toArray
    truth (holds is_sa (t == 1) n (fun i j => a[n * i + j]!) s o)
  | "is_sa_tile", [n, f], [a, s, o] =>
    truth (holds is_sa_tile n (fun i j => stored a 16 i (j - f)) f s o)
  | "adds_rows", [t, n, d, f, c], [a, s, b, o] => truth (holds adds_rows (t == 1) n (stored a d) f c s b o)
  | "holds_operand", [0, n], [s, o] => truth (holds holds_operand .Mla o s n)
  | "holds_operand", [1, n], [s, o] => truth (holds holds_operand .Dot o s n)
  | "holds_terms", [l, c, n], [w, o] =>
    truth (holds holds_terms (if l = 0 then .Mla else .Dot) o w (c == 1) n)
  | _, _, _ => none

open Verus in
def verus : String → List Nat → List Bytes → Option Bytes
  | "cipher", [], [b, w] => cipher b 10 w
  | "aes_entry", [i, j], [w] => unwords [aes_matrix w i j]
  | "shake_row", [i, n], [seed] => shake128 (row_input seed i) (2 * n)
  | "sponge", [r, k], [m] => sponge m r SHAKE_PAD k
  | "squeezed", [r, k], [s] => squeezed (lanes s) r k
  | "sample_word", [], [t, b] => unwords ((pieces 2 b).map fun r => sample_word t (word r 0) % 0x10000)
  | "dot", [n], [x, y] => products (fun a b => dot n (a[·.toNat]!) (b[·.toNat]!)) (word · 0) n x y
  | "permuted", [], [a, b] =>
    truth (holds permuted ((pieces 200 a).flatMap lanes) ((pieces 200 b).flatMap lanes))
  | "samples", [], [t, b, o] => truth (holds samples t b o)
  | "all_small", [], [m] => truth (holds all_small m)
  | "is_as", [n, d, f, c], [a, s, o] => truth (holds is_as n (fun i => stored a d (i - f)) f c s o)
  | "is_sa", [t, n], [a, s, o] =>
    let a := ((pieces 2 a).map (word · 0)).toArray
    truth (holds is_sa (t == 1) n (fun i j => a[(n * i + j).toNat]!) s o)
  | "is_sa_tile", [n, f], [a, s, o] =>
    truth (holds is_sa_tile n (fun i j => stored a 16 i (j - f)) f s o)
  | "adds_rows", [t, n, d, f, c], [a, s, b, o] => truth (holds adds_rows (t == 1) n (stored a d) f c s b o)
  | "holds_operand", [0, n], [s, o] => truth (holds holds_operand .Mla o s n)
  | "holds_operand", [1, n], [s, o] => truth (holds holds_operand .Dot o s n)
  | "holds_terms", [l, c, n], [w, o] =>
    truth (holds holds_terms (if l = 0 then .Mla else .Dot) o w (c == 1) n)
  | _, _, _ => none

def digit (c : UInt8) : Nat := if c ≤ 57 then c.toNat - 48 else c.toNat - 87

def unhex (s : String) : Bytes :=
  let c := s.toUTF8
  (List.range (c.size / 2)).map fun i => .ofNat 8 (16 * digit c[2 * i + 1]! + digit c[2 * i + 2]!)

def main (side : List String) : IO Unit := do
  let run := if side = ["spec"] then spec else verus
  repeat
    let name :: args := (← (← IO.getStdin).getLine).trimAscii.toString.splitOn | break
    if name.isEmpty then break
    let (bytes, numbers) := args.partition (·.startsWith "x")
    let some answer := run name (numbers.map String.toNat!) (bytes.map unhex) | throw (.userError name)
    IO.println (String.join (answer.map (·.toHex)))
