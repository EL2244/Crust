import Ogive.Statement.Exact
/-! # The integer programs of three signers: the score, its noise and the number of a kit

Sections 6 and 7 of specs/ogive.md. Integers are unbounded, and Lemma 1 of proofs/ogive-integers.md says that those of Count fit their words.
A shift to the right rounds down, also on a negative integer. The circuit of a kit enters through the law of its number E alone. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Real
open Rime (B le Challenge)
open Rime.Lemmas.Sampler (Blk blk bitsNat magOf ladSum)
open AllLive (wt shift Filter)

/-! ## The ladder and the table of Sample, on n lanes -/
namespace Lanes
variable (n : ℕ) (T : Blk)
/-- The number of words that a draw reads. -/
def words : ℕ := 48 * n + 177 + n * T.m.sum
section
variable (X : ℕ → Bool) (p : ℕ)
/-- What lane p reads in the string X: idx, hi and lo. -/
def idx : ℕ := bitsNat X (fun r => p + n * r) 8
def hi : ℕ := bitsNat X (fun r => 9 * n + p + n * r) 36
def lo : ℕ := bitsNat (fun r => (X (45 * n + r) ^^ X (45 * n + 60 + p + r)) ^^ X (46 * n + 119 + 2 * p + r)) id 60
/-- The value of lane p: a signed size from the table, and the fair bits of the ladder. -/
def value : ℤ := 2 ^ T.m.length * (magOf T (idx n X p) (hi n X p) (lo n X p) : ℤ) * (1 - 2 * if X (8 * n + p) then 1 else 0) +
  ladSum T.m (fun r => X (48 * n + 177 + p + n * r)) - Rime.Lemmas.Sampler.half T.m
def Tied : Prop := (hi n X p : ℤ) = T.thr.getD (idx n X p) 0 / 2 ^ 60
end
/-- Bit i of word x is bit x of string i. -/
def string {w : ℕ} (b : Fin w → B 8) (i x : ℕ) : Bool := if h : x < w then (le (b ⟨x, h⟩)).testBit i else false
/-- A draw of l polynomials on 4 l lanes. Lane p of string i gives value 64 p + i, and four ties in a string fail the draw. -/
def draw (l : ℕ) (b : Fin (words (4 * l) T) → B 8) : Option (Vec l ℤ) :=
  if ∃ i < 64, 4 ≤ #{p ∈ range (4 * l) | Tied (4 * l) T (string b i) p} then none
  else some fun k => value (4 * l) T (string b (k % 64)) (k / 64)
end Lanes

/-! ## The score -/
def RL : ℕ := 245461841629398282873184673143046618760
def RS : ℕ := 177063290163490348481642059157802705261
/-- KAP, at g = 3 and g = 4, which are the values that rows use. -/
def KAP (g : ℕ) : ℕ := if g = 3 then 15399092747990707263439768495925312656 else 7532793738471517003159606440586690994
def mul (a b : ℕ) : ℕ := 2 * (a / 2 ^ 64) * (b / 2 ^ 64) + (a / 2 ^ 64 * (b % 2 ^ 64)) >>> 63 + (a % 2 ^ 64 * (b / 2 ^ 64)) >>> 63
/-- The table at the variance 2^31, and the words that Four reads. -/
def padTable : Blk := blk (2 ^ 31) 1
abbrev PadWords := Fin (Lanes.words (4 * 1) padTable) → B 8
/-- Two pad values and the integer k of the dither. -/
abbrev Noise := ℤ × ℤ × ℕ
/-- Noise, on the bytes of its two streams. -/
def noise (b : PadWords) (d : B 8) : Option Noise := (Lanes.draw padTable 1 b).map fun x =>
  (x 0 + 2 ^ 14 * x 1 + 2 ^ 28 * x 2 + 2 ^ 42 * x 3, x 4 + 2 ^ 14 * x 5 + 2 ^ 28 * x 6 + 2 ^ 42 * x 7, le d)
/-- The value p of line 2 of Total after j steps. -/
def series (z : ℕ) : ℕ → ℕ
  | 0 => RL / 20
  | j + 1 => RL / (19 - j) - mul (series z j) z
namespace Row
variable (ρ : Row)
def C0 : ℕ := ((RL >>> 2) / (6 * 10 ^ 8) * (2 * 10 ^ 5 * ρ.level + 3 * ρ.bnd ^ 2)) >>> 60
def K1 : ℕ := (RL >>> 14) / (96 * ρ.V)
def M0 : ℕ := 288 * ρ.V * ρ.bnd ^ 2
def K2 : ℕ := RS / (225 * 10 ^ 6 * ρ.V)
/-- The argument of the root, the root T and the value z. -/
def square (S : ℤ) : ℤ := (ρ.M0 - 10 ^ 8 * S) * ρ.K2 - 2 ^ 118
def root (S : ℤ) : ℕ := (ρ.square S).toNat.sqrt
def slope (k : ℕ) : ℕ := mul (2 ^ 63 * k) (KAP ρ.g)
/-- Total. -/
def total (P S g₂ : ℤ) (k : ℕ) : ℤ :=
  ρ.C0 + (P * ρ.K1) >>> 48 - (ρ.root S * g₂) >>> 59 + (mul (series (ρ.slope k) 19) (ρ.slope k) >>> 62 : ℕ)
/-- Count, for the noise ξ, the nonce y, the challenge c and the integer share X. -/
def count (ξ : Noise) (y : Pair) (c : Challenge) (X : Pair) : ℤ :=
  (ρ.total (wt y (shift c X)) (wt (shift c X) (shift c X)) ξ.2.1 ξ.2.2 - ξ.1) >>> (65 - ρ.g)
/-- All terms of the count but the first pad value, in real numbers and in the unit u = ln 2 / 2^65, at the point U of the dither. -/
def exactTotal (P S g₂ U : ℝ) : ℝ := let u := log 2 / 2 ^ 65
  (ρ.Λ / 3 + ρ.B ^ 2 / 2) / u + P / (96 * ρ.V * u) - √((ρ.B ^ 2 - S / (288 * ρ.V)) / D₂ ^ 2 - 1) * g₂ + 2 ^ (65 - ρ.g) * dither ρ.g U
end Row

/-! ## The number of a kit -/
/-- The integers n_i, where n_0 gains what the sum lacks of 2^(80 + g). -/
def lowMasses (g : ℕ) : List ℕ :=
  let n := (List.range (2 ^ g)).map fun i : ℕ => ⌊(2 : ℝ) ^ (81 + g) * 2 ^ (-(i / 2 ^ g : ℝ)) * (1 - 2 ^ (-(1 / 2 ^ g : ℝ)))⌋₊
  n.set 0 (n.getD 0 0 + (2 ^ (80 + g) - n.sum))
/-- The state of the rule Table. The lists small and large have their last entries first. -/
structure Alias where (n thr «alias» small large : List ℕ)
/-- One turn of the loop, with 2^80 for 2^96. -/
def Alias.step (t : Alias) : Alias := match t.small, t.large with
  | s :: small, g :: large => let m := t.n.getD g 0 - (2 ^ 80 - t.n.getD s 0)
    ⟨t.n.set g m, t.thr.set s (t.n.getD s 0), t.alias.set s g, if m < 2 ^ 80 then g :: small else small, if m < 2 ^ 80 then large else g :: large⟩
  | _, _ => t
/-- Table. Each turn takes one index off the two lists, so there are fewer turns than indices. -/
def Alias.of (n : List ℕ) : Alias := let all := (List.range n.length).reverse
  step^[n.length] ⟨n, n.map fun _ => 0, List.range n.length, all.filter (n.getD · 0 < 2 ^ 80), all.filter (2 ^ 80 ≤ n.getD · 0)⟩
/-- The number of leading ones. -/
def ones {n : ℕ} (b : Fin n → Bool) : ℕ := ((List.ofFn b).takeWhile id).length
namespace Row
variable (ρ : Row)
/-- The number nc of bits in the chain. -/
def links : ℕ := 2 ^ (ρ.bits - ρ.g) - ρ.a
/-- The number E, from lines 1 to 6 of Kit in the clear, whose wires hold E + lo. The index is kept if the threshold has a one at the bit 79 - j, where j is
the place of the first zero of the coin. The chain gives the high part, and it sets the low bits to one if all its bits are one. -/
def number (idx : Fin (2 ^ ρ.g)) (coin : Fin 80 → Bool) (chain : Fin ρ.links → Bool) : ℕ :=
  let t := Alias.of (lowMasses ρ.g)
  let low := if ones coin < 80 ∧ (t.thr.getD idx 0).testBit (79 - ones coin) then idx.val else t.alias.getD idx 0
  (if ones chain = ρ.links then 2 ^ ρ.g - 1 else low) + 2 ^ ρ.g * min (ones chain) (ρ.links - 1)
/-- The law of E, on uniform bits. -/
def kitLaw : PMF ℕ := (fun x => ρ.number x.1 x.2.1 x.2.2) <$> unif (Fin (2 ^ ρ.g) × (Fin 80 → Bool) × (Fin ρ.links → Bool))

/-! ## Lemma 1 -/
/-- The inputs that may occur: a share that passes the key check, a challenge that the filter admits, a nonce with each coefficient inside 32 deviations,
and pad values from Noise. -/
structure Inputs (ξ : Noise) (y : Pair) (c : Challenge) (X : Pair) : Prop where
  (share : ρ.Passes X) (challenge : ∃ o, c = sampleInBall o ∧ Filter c) (pads : ∃ b d, noise b d = some ξ)
  nonce : (∀ i, y.1 i ^ 2 ≤ 32 ^ 2 * (32 * ρ.V)) ∧ ∀ i, y.2 i ^ 2 ≤ 32 ^ 2 * ρ.V
/-- Part (a): each integer of Count fits its word. The sum of the sizes of all terms of P bounds each partial sum. No subtraction of unsigned words goes
below zero, and each call mul(a, b) has a b < 2^255. -/
structure Fits (ξ : Noise) (y : Pair) (c : Challenge) (X : Pair) : Prop where
  noise : |ξ.1| < 2 ^ 62 ∧ |ξ.2.1| < 2 ^ 62 ∧ ξ.2.2 < 2 ^ 64 ∧ ρ.M0 < 2 ^ 55
  energy : 0 ≤ wt (shift c X) (shift c X) ∧ wt (shift c X) (shift c X) < 2 ^ 29
  cross : wt |y| |shift c X| < 2 ^ 41
  square : let s := ρ.square (wt (shift c X) (shift c X)); 2 ^ 118 ≤ s ∧ (s : ℝ) < 2 ^ (127.1 : ℝ)
  products : |wt y (shift c X) * ρ.K1| < 2 ^ 125 ∧ |ρ.root (wt (shift c X) (shift c X)) * ξ.2.1| < 2 ^ 125
  series : let z := ρ.slope ξ.2.2; 2 ^ 63 * ξ.2.2 * KAP ρ.g < 2 ^ 255 ∧ z < 2 ^ 128 ∧
    ∀ j ≤ 19, series z j ≤ RL ∧ series z j * z < 2 ^ 255 ∧ (j < 19 → mul (series z j) z ≤ RL / (19 - j))
  total : |ρ.total (wt y (shift c X)) (wt (shift c X) (shift c X)) ξ.2.1 ξ.2.2 - ξ.1| < 2 ^ 73
  count : |ρ.count ξ y c X| < 2 ^ 12
/-- Part (b): Total errs by under nine units. -/
def Errs (ξ : Noise) (y : Pair) (c : Challenge) (X : Pair) : Prop := let P := wt y (shift c X); let S := wt (shift c X) (shift c X)
  |ρ.total P S ξ.2.1 ξ.2.2 - ρ.exactTotal P S ξ.2.1 (ξ.2.2 / 2 ^ 64)| < 9
end Row
/-- RL, RS and KAP are their real values rounded down and fit 128 bits, and Four has 12 levels and 74 fair bits and reads 665 words. -/
def Constants : Prop := RL = ⌊2 ^ 127 / log 2⌋₊ ∧ RS = ⌊2 ^ 126 / (log 2 ^ 2 * (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84))⌋₊ ∧
  (∀ g ∈ [3, 4], KAP g = ⌊(2 : ℝ) ^ 127 * (2 ^ (1 / 2 ^ g : ℝ) - 1)⌋₊ ∧ KAP g < 2 ^ 128) ∧ RL < 2 ^ 128 ∧ RS < 2 ^ 128 ∧
  padTable.m.length = 12 ∧ padTable.m.sum = 74 ∧ Lanes.words 4 padTable = 665
end Ogive
