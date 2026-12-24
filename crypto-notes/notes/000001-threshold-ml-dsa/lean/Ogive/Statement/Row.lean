import AllLive.Statement.Functions
import RimeCapped.Statement.Laws
import Rime.Proof.Figures.Spec
/-! # Forms, rows, images and the functions that call no hash

Sections 2 to 5 of specs/ogive.md. A string of bytes that is only hashed, compared or added by exclusive or is a vector of bits, and
its sum is the exclusive or. Steer and the accept test of a pair are Rime's functions, and the filter of three signers is that of the
all-live signer. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common
open Rime (Challenge PieceDist Cells)

abbrev Bits (n : ℕ) := Fin n → ZMod 2
/-- Strings of 32, 48 and 64 bytes, and a word of 64 bits. -/
abbrev Key := Bits 256
abbrev Salt := Bits 384
abbrev Hash := Bits 512
abbrev Word := Bits 64

/-! ## Places and groups -/
/-- Three signers under one test, or two pairs with local tests, in three rounds or with slots in two. -/
inductive Form | three | pairs (slots : Bool)
namespace Form
abbrev places : Form → ℕ | three => 3 | pairs _ => 4
abbrev groups : Form → ℕ | three => 3 | pairs _ => 2
/-- The place lies in the group. Among three signers the group g holds the places g and g + 1. -/
def Holds : (f : Form) → Fin f.places → Fin f.groups → Prop
  | three, p, g => p = g ∨ p = g + 1
  | pairs _, p, g => p.val / 2 = g.val
/-- Two places that share a group. -/
def Partners (f : Form) (p l : Fin f.places) : Prop := p ≠ l ∧ ∃ g, f.Holds p g ∧ f.Holds l g
variable {α β : Type}
/-- Part: what each place sends, from the halves I and II of the value of each group. A place reads its own groups alone. -/
def part [Add α] [AddGroup β] (br : α → β) : (f : Form) → (I II : Fin f.groups → α) → Fin f.places → β
  | three, I, II => ![br (I 0 + I 2) - br (II 2), br (II 0 + II 1) - br (I 1), br (I 1) + br (II 2)]
  | pairs _, I, II => ![br (I 0), br (II 0), br (I 1), br (II 1)]
/-- Add: both halves of the sum, from the parts of all places. -/
def add [Add β] : (f : Form) → (Fin f.places → β) → β × β
  | three, x => (x 0 + x 2, x 1 + x 2)
  | pairs _, x => (x 0 + x 2, x 1 + x 3)
end Form
/-- The first or the second half of a vector, and the vector with two given halves. -/
def half {α : Type} {m : ℕ} (n : ℕ) (upper : Bool) (v : Fin m → α) (h : n + n = m := by decide) : Fin n → α :=
  fun i => v ⟨i + if upper then n else 0, by split <;> omega⟩
def join {α : Type} {m n : ℕ} (x : (Fin n → α) × (Fin n → α)) (h : n + n = m := by decide) : Fin m → α :=
  fun i => if hi : i.val < n then x.1 ⟨i, hi⟩ else x.2 ⟨i - n, by omega⟩

/-! ## Rows -/
/-- A row. All rows give the law of a piece, the variance V, the deviation hid that steering reads, the number L of a grid (0 for cells) and
the constant c of its draw. Three signers read g, bits, a, bnd = 10^4 B and level = 10^3 Λ, and two pairs read Rime's constants. -/
structure Row where
  (dist : PieceDist) (V hid L c : ℕ) (g bits a bnd level : ℕ) (lnMZ nom tilt : ℕ) (off : ℤ) (nb : ℕ)
namespace Row
variable (ρ : Row)
/-! ### Images -/
/-- The modulus of the value of a nonce, and the modulus m of what is sent. -/
def span : ℕ := if ρ.L = 0 then q else 16 * ρ.L
def m : ℕ := if ρ.L = 0 then 1024 else 16 * ρ.L
instance : NeZero ρ.span := ⟨by unfold span q; split <;> omega⟩
instance : NeZero ρ.m := ⟨by unfold m; split <;> omega⟩
/-- The step D of the grid. -/
def step : ℕ := 523776 / ρ.L
/-- The values of the 1,536 places of an image, half of what is sent for them, and both halves. -/
abbrev Value := Vec 6 (ZMod ρ.span)
abbrev Half := Fin 768 → ZMod ρ.m
abbrev Wrap := ρ.Half × ρ.Half
/-- The value of an image: the image itself on cells, and the indices of its points on a grid. -/
def value (w : Vec 6 Fq) : ρ.Value := fun p => ((if ρ.L = 0 then (w p).val else (w p).val / ρ.step : ℕ) : ZMod _)
/-- The image of a value. -/
def point (x : ρ.Value) : Vec 6 Fq := fun p => ((if ρ.L = 0 then (x p).val else (x p).val * ρ.step : ℕ) : Fq)
/-- The bracket: Cell on cells, and nothing on a grid. -/
def bracket (x : Fin 768 → ZMod ρ.span) : ρ.Half := fun p =>
  ((if ρ.L = 0 then ((x p).val + (x p).val / 2 ^ 10) / 2 ^ 13 else (x p).val : ℕ) : ZMod _)
/-- Opened. -/
def opened (x : ρ.Wrap) : Vec 6 Fq := fun p => let y : ZMod ρ.m := join x (m := 6 * 256) (by decide) p
  ((if ρ.L = 0 then (2 * y.val + 2) * q / 2 ^ 11 else y.val * ρ.step : ℕ) : Fq)
/-- The part of a place, from the values of the groups. -/
def part (f : Form) (a : Fin f.groups → ρ.Value) : Fin f.places → ρ.Half :=
  f.part ρ.bracket (fun g => half 768 false (a g)) fun g => half 768 true (a g)
/-- The vector lies on the grid. On cells each vector does. -/
def OnGrid (w : Vec 6 Fq) : Prop := ρ.L = 0 ∨ ∀ p, RimeCapped.OnGrid ρ.step (w p)

/-! ### The circle of counts -/
/-- The circle has G values, and the ends of the range that a kit serves are -lo and hi. -/
abbrev G : ℕ := 2 ^ ρ.bits
def lo : ℕ := 2 ^ ρ.g * ρ.a
def hi : ℕ := ρ.G - 1 - ρ.lo
abbrev Circle := ZMod ρ.G
/-- The verdict bit b_v of a kit with the number E, where r is the sum of its masks. -/
def verdict (E : ℕ) (r v : ρ.Circle) : ZMod 2 := if (v - r).val ≤ E + ρ.lo then 1 else 0

/-! ### Key checks, steering and the test of a pair -/
/-- Passes, the key check of three signers on the integer vector 3 x_G. -/
def Passes (x : Pair) : Prop :=
  let a (d : Fin 256) : ℤ := ∑ l, Rime.times (Common.part x.1 l) (Rime.conj (Common.part x.1 l)) d +
    32 * ∑ l, Rime.times (Common.part x.2 l) (Rime.conj (Common.part x.2 l)) d
  let room : ℤ := 288 * ρ.bnd ^ 2 * (ρ.V - 1183 ^ 2) - 49 * 10 ^ 8 * a 0
  0 ≤ room ∧ 4 * 1250 * 10 ^ 16 * ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, a d ^ 2 ≤ room ^ 2
/-- Rime's key check on the piece of a team. -/
def Checked (x : Pair) : Prop := Rime.keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (Rime.scaled x)
/-- The second part of Steer, with the filter of the form. -/
def choose : Form → Vec 6 Fq → Cells → (Fin 8 → Challenge) → Option (Fin 8)
  | .three => AllLive.Row.choose ⟨.stock, 0, 0, 0, 0, 0, ρ.hid, 0, 0, [], 0, []⟩
  | .pairs _ => Rime.choose ρ.hid
/-- Accept, for the piece s of a pair. -/
def accept (s : Pair) (c : Challenge) (y : Pair) (coins : Fin 64 → Rime.B 8) : Bool :=
  Rime.accept (64 * ρ.V) 1 ρ.lnMZ c (Rime.scaled s) y coins
end Row
/-- What a party keeps of a pick: the commitment hash and the challenge. -/
structure Pick where (ctilde : Bytes) (c : Challenge)
/-- The eight challenge inputs. -/
def inputs (mu : Bytes) (C : Cells) (j : Fin 8) : Bytes := mu ++ w1Encode (C.w1 j)
/-- The pick from the eight values o of the hash of FIPS 204. -/
def Row.pickOn {Q : Type} {R : Q → Type} (ρ : Row) (f : Form) (hash : Bytes → Prog Q R Out) (t : Vec 6 Fq) (C : Cells) (o : Fin 8 → Out) :
    Prog Q R (Option Pick) := do
  let c ← each 8 fun j => sampleInBall <$> hash (take 48 (o j))
  pure ((ρ.choose f t C c).map fun j => ⟨take 48 (o j), c j⟩)
/-- Steer on w + A y⁺, with its sixteen calls of the hash. -/
def Row.steer {Q : Type} {R : Q → Type} (ρ : Row) (f : Form) (hash : Bytes → Prog Q R Out) (A : Mat) (t : Vec 6 Fq) (mu : Bytes)
    (w : Vec 6 Fq) (y : Vec 5 ℤ) : Prog Q R (Option Pick) := do
  let C := Rime.cells A ρ.hid (w + A.app (modq y))
  ρ.pickOn f hash t C (← each 8 fun j => hash (inputs mu C j))

/-! ## Responses -/
/-- The prime p' = 2^20 - 3, and half of a response. -/
abbrev p' : ℕ := 1048573
abbrev Resp := Fin 640 → ZMod p'
/-- Mask: ten bytes for each of 640 values, modulo p'. -/
def maskLaw : PMF Resp := (fun X i => (Rime.le (X i) : ℕ)) <$> unif (Fin 640 → Rime.B 10)
/-- pack20. -/
def pack20 (z : Resp) : Bits 12800 := fun b => if (z ⟨b / 20, by omega⟩).val.testBit (b % 20) then 1 else 0

/-! ## Samplers -/
/-- The samplers. A piece is one draw. A nonce is a function of the matrix and of the coins that a stream gives. The noise of a score (two pad
values and the dither) is one more draw, and count is the program Count on the noise, the nonce, the challenge and the integer share. kit is the law of
the number E. noPad and noShift say whether the bytes for a pad or for a shift run out. Statement/Integers and Statement/Grid have those of the specification. -/
structure Draws where
  (piece : PMF (Option Pair)) (Coins Noise : Type) (coins : PMF Coins) (nonce : Mat → Coins → Option Pair)
  (noise : PMF (Option Noise)) (count : Noise → Pair → Challenge → Pair → ℤ) (kit : PMF ℕ) (noPad noShift : PMF Bool)
  (countable : Countable Coins ∧ Countable Noise)
/-- A value of the law p, unless the bytes run out. -/
def unless' {β : Type} (out : PMF Bool) (p : PMF β) : PMF (Option β) := do if ← out then pure none else some <$> p
/-- The shift y⁺, uniform on [-4, 4]. -/
def Draws.shift (D : Draws) : PMF (Option (Vec 5 ℤ)) := unless' D.noShift (boxInt 5 (-4) 8)
end Ogive
