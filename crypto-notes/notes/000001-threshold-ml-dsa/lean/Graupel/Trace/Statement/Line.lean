import Graupel.Statement.Circuit.Program
/-! # The program of a block as a list of calls: lines and their numbers

A line names one call on ciphertexts by finite data: its kind, the wires that it reads, its key, the primes that it
drops and its public constants. `Line.steps` gives the steps of the model for which the call stands. `Line.code` writes
a line as numbers, and `digest` folds numbers into one.

The steps and their rules are those of `Graupel/Statement/Circuit/Steps`, and the constants are those of `Slots`, `Calls`,
`LookUps` and `Program` in the same folder. A plaintext lies modulo π ^ e, for a factor π of 769 and e = 1 or 4. The
steps fold, cover and absorb change the noise bound of a wire and not its ciphertext. -/
namespace Graupel.Trace
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
open Graupel.Proof.Noise.Slots hiding Line

/-! ## Constants -/
/-- Values at the slots: 1 on the listed slots, a column on the listed rows and one value elsewhere, or a sum of marks. -/
inductive Pattern
  | spots (l : List Slot) | rows (l : List (Fin 3 × Fin 20)) (column : List (ZMod P4)) (other : ZMod P4)
  | marks (l : List (Slot × ZMod P4)) (scale : ZMod P4)
def Pattern.value : Pattern → Slot → ZMod P4
  | spots l, s => if s ∈ l then 1 else 0
  | rows l column other, s => if (s.1, s.2.1) ∈ l then column.getD s.2.2 0 else other
  | marks l scale, s => (l.map fun x => if x.1 = s then x.2 else 0).sum * scale
/-- The name of a public constant: an integer, a scalar modulo π ^ n, a plaintext modulo π ^ e, a diagonal of the map from
slots to coefficients, a stream of the block, or the square root of -7. One constant can have several names. -/
inductive Constant
  | int (k : ℤ) | scalar (n : ℕ) (k : ZMod P4) | plain (e : ℕ) (p : Pattern) | diagonal (g b : ℕ)
  | stream (i g : Fin 8) (b : Fin 48) | delta
/-- The element for which a name stands, given a choice of constants and the streams of a block. -/
noncomputable def Constant.element : Constant → Const
  | int k => fun _ => k | scalar n k => fun E => E.C.scalar n k | plain e p => Slots.plain e p.value
  | diagonal g b => Slots.diagonal g b | stream i g b => seedFactor i g b
  | delta => fun _ => ∑ i ∈ .range 6, (-1) ^ i * RingSk.ofOk RingOk.zeta7 ^ 3 ^ i

/-! ## Calls -/
/-- seed reads one of the 48 seed ciphertexts and sbar one of the five key rows. lin is a sum with constants, apply an
image with its key switch, mulsum a sum of products and a rest with its key switch, and rescale a division by d primes.
widen and raise take a ciphertext from the modulus π to π ^ 4. A shift stays on the special primes, until mixsum adds
ten shifts and divides by these primes. absorb bounds the part on the seed rows. -/
inductive Call
  | seed (b : Fin 48) | sbar (i : Fin 5) | lin (terms : List (ℕ × Constant)) (k0 : Constant) | apply (x : ℕ) (n : Name)
  | mulsum (pairs : List (ℕ × ℕ)) (rest : Option ℕ) (n : Name) (d : ℕ) | rescale (x d : ℕ) | widen (x : ℕ) | raise (x : ℕ)
  | shift (x : ℕ) (n : Option Name) | mixsum (terms : List (ℕ × Constant)) | absorb (x : ℕ) (i : Fin 8)
/-- first is the first wire that the call writes. The call works at level, with special primes in its switch, and its
result has the power e. -/
structure Line where (first : ℕ) (call : Call) (level special e : ℕ)
def pairsFrom (n : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => (n, n + 1) :: pairsFrom (n + 2) m
/-- The steps of a call, with the element k c for the constant c. They read level and e only if the call divides, and
they never read special. -/
noncomputable def Line.steps (k : Constant → RingSk) (c : Line) : List Step := let n := c.first
  match c.call with
  | .seed b => [.seed b]
  | .sbar i => [.sbar i]
  | .lin t k0 => [.sum (t.map fun x => (x.1, k x.2)) (k k0), .cover n]
  | .apply x key => [.image x key, .down n c.e c.level 0, .cover (n + 1)]
  | .mulsum t rest key d => let p := n + 2 * t.length
    t.flatMap (fun x => [.fold x.1, .fold x.2]) ++ .product (pairsFrom n t.length) key :: match rest with
      | none => [.down p c.e c.level d, .cover (p + 1)]
      | some y => [.fold y, .extend (p + 1), .sum [(p, 1), (p + 2, 1)] 0, .down (p + 3) c.e c.level d, .cover (p + 4)]
  | .rescale x d => [.fold x, .down n c.e c.level d, .cover (n + 1)]
  | .widen x => [.widen x 3]
  | .raise x => [.raise x 3, .cover n]
  | .shift x key => [match key with | none => .extend x | some key => .image x key]
  | .mixsum t => [.sum (t.map fun x => (x.1, k x.2)) 0, .down n c.e c.level 0, .cover (n + 1)]
  | .absorb x i => [.absorb x fun g b => k (.stream i g b), .cover n]
/-- The constants that the steps of a call read. -/
def Call.Uses : Call → Constant → Prop
  | lin t k0, c => c = k0 ∨ c ∈ t.map (·.2) | mixsum t, c => c ∈ t.map (·.2) | absorb _ i, c => ∃ g b, c = .stream i g b
  | _, _ => False
/-- The place among its steps of the step that gives the result, which is the last. -/
def Call.last : Call → ℕ
  | seed _ | sbar _ | widen _ | shift .. => 0
  | lin .. | raise _ | absorb .. => 1
  | apply .. | rescale .. | mixsum _ => 2
  | mulsum t rest .. => 2 * t.length + if rest.isSome then 5 else 2
/-- The place of the product among the steps of mulsum, and else of the first step. -/
def Call.main : Call → ℕ | mulsum t .. => 2 * t.length | _ => 0
/-- The count of primes of the chain that the call drops. -/
def Call.drop : Call → ℕ | mulsum _ _ _ d | rescale _ d => d | _ => 0
/-- The wire of the result. -/
def Line.out (c : Line) : ℕ := c.first + c.call.last

/-! ## The rule for special primes -/
/-- The special primes for a switch by the key n at the level l that drops d primes. It is the least count at which the
special and the dropped primes have a product of 2 ^ 16 times the largest modulus of a digit or more, or the count of
the key if no smaller one does. The model allows each count up to that of the key, so this rule is a choice of the
implementation. -/
def count (l : ℕ) (n : Name) (d : ℕ) : ℕ := (List.range n.shape.2.2.1).countP fun s =>
  (dropped l d).prod * (specials s).prod < 2 ^ 16 * (n.moduli l).foldr max 1
/-- The count that the rule gives to a line. Ten shifts and their sum share the count of the key gol 1. -/
def Line.due (c : Line) : ℕ := match c.call with
  | .apply _ n => count c.level n 0 | .mulsum _ _ n d => count c.level n d
  | .shift .. | .mixsum _ => count c.level (.gol 1) 0 | _ => 0

/-! ## Numbers -/
/-- A list as its length and then its entries. -/
def counted {β : Type} (f : β → List ℕ) (l : List β) : List ℕ := l.length :: l.flatMap f
def maybe : Option ℕ → List ℕ | none => [0] | some x => [1, x]
def slotCode (s : Slot) : ℕ := 256 * (20 * s.1.val + s.2.1.val) + s.2.2.val
def Pattern.code : Pattern → List ℕ
  | spots l => 0 :: counted (fun s => [slotCode s]) l
  | rows l column other => 1 :: counted (fun r => [20 * r.1.val + r.2.val]) l ++ counted (fun v => [v.val]) column ++ [other.val]
  | marks l scale => 2 :: counted (fun x => [slotCode x.1, x.2.val]) l ++ [scale.val]
def Constant.code : Constant → List ℕ
  | int k => [0, k.natAbs, if k < 0 then 1 else 0] | scalar n k => [1, n, k.val] | plain e p => 2 :: e :: p.code
  | diagonal g b => [3, g, b] | stream i g b => [4, i, g, b] | delta => [5]
def keyCode : Name → ℕ | .dealt i => i | .made i => 8 + i
def Call.code : Call → List ℕ
  | seed b => [0, b] | sbar i => [1, i] | lin t k0 => 2 :: counted (fun x => x.1 :: x.2.code) t ++ k0.code
  | apply x n => [3, x, keyCode n] | mulsum t rest n d => 4 :: keyCode n :: d :: counted (fun x => [x.1, x.2]) t ++ maybe rest
  | rescale x d => [5, x, d] | widen x => [6, x] | raise x => [7, x] | shift x n => 8 :: x :: maybe (n.map keyCode)
  | mixsum t => 9 :: counted (fun x => x.1 :: x.2.code) t | absorb x i => [10, x, i]
/-- The wire and the level of the result, the special primes, the power e, and the call. -/
def Line.code (c : Line) : List ℕ := c.out :: (c.level - c.call.drop) :: c.special :: c.e :: c.call.code
/-- The kind of a key with its map, its level, its special primes and the first limb of each digit. -/
def keyLine (n : Name) : List ℕ := (match n.shape.1 with
  | .square => [0] | .switch => [1] | .moved m => [2, m.1, m.2.1, m.2.2.1, m.2.2.2] | _ => [3]) ++
    n.shape.2.1 :: n.shape.2.2.1 :: counted ([·]) n.shape.2.2.2
/-- A derived key, and the three numbers of its entry that `Derives` reads: the source, the count of switches and the
working level. -/
def deriveLine (i : Fin 17) : List ℕ := [keyCode (.made i), (derived i).2.1, (derived i).2.2.1, (derived i).2.2.2]
/-- The exponent of the root of order 512 that a diagonal takes at the index a. -/
def power (g b : ℕ) (a : Fin 256) : ℕ := slotExponent a * (giant g ^ 127 % 512) * rotate a b % 512
/-- The primes, the 25 keys, the 17 derivations, and the three factors of power at all places in use. -/
def front : List (List ℕ) := chainPrimes :: (List.finRange 8).map (keyLine <| .dealt ·) ++ (List.finRange 17).map (keyLine <| .made ·) ++
  (List.finRange 17).map deriveLine ++ (List.range 256).map slotExponent :: (List.range 16).map (giant · ^ 127 % 512) ::
    (List.range 16).map fun b => (List.finRange 256).map (rotate · b)
def wiresOf (O : Outputs) : List ℕ := [O.x 0, O.x 1] ++ List.ofFn O.u ++ List.ofFn O.heads ++ [O.holder]
/-- A checksum modulo the prime 2 ^ 127 - 1. It is linear in each number, so it guards against slips, and it is no hash
against an adversary. -/
def digest (lines : List (List ℕ)) : ℕ :=
  lines.foldl (fun h l => l.foldl (fun h x => (h * 3 ^ 75 + x + 2) % (2 ^ 127 - 1)) ((h * 3 ^ 75 + 1) % (2 ^ 127 - 1))) 0
/-- The numbers have the digest D, and each lies below the modulus, so that the digest reads it whole. -/
def Sums (lines : List (List ℕ)) (D : ℕ) : Prop := digest lines = D ∧ ∀ l ∈ lines, ∀ x ∈ l, x < 2 ^ 127 - 1
end Graupel.Trace
