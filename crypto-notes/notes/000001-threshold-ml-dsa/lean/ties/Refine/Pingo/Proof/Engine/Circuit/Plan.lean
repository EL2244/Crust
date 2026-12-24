import Refine.Pingo.Proof.Engine.Small
import Refine.Pingo.Proof.Rows
/-! # The circuit on numbers of wires -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Cc
open Engine (Src Global Place CellName carries)

/-- An output on numbers of wires: its factors, its linear part and the new wire. -/
abbrev Out := List (List ℕ × List ℕ) × List ℕ × Option ℕ
def blk (b : ℕ) : ℕ := [8, 8, 9, 9, 9][b]!
def sta (b : ℕ) : ℕ := [0, 8, 16, 25, 34][b]!
def ones (x : ℕ) : ℕ := ((List.range 64).filter x.testBit).length
def low (x : ℕ) : ℕ := if x = 15 then 3 else x &&& (2 ^ 64 - x)
def one (x y o : ℕ) : Out := ([([x], [y])], [], some o)
def fold16 (f m s : ℕ) : ℕ := f ^^^ (f &&& m) <<< s % 2 ^ 16
def bits16 (vals : List ℕ) (b k : ℕ) : ℕ := (List.range k).foldl (fun f c => f ||| (vals[c]! >>> b % 2 ^ 16 &&& 1) <<< c % 2 ^ 16) 0
def formOf (vals : List ℕ) (b : ℕ) : ℕ := fold16 (fold16 (fold16 (fold16 (bits16 vals b 16) 21845 1) 13107 2) 3855 4) 255 8
def formList (t f : ℕ) : List ℕ := ((List.range 16).filter f.testBit).map (113 * t + ·)
def th (t : ℕ) : List ℕ := [List.ofFn Coin.low.th, List.ofFn Coin.high.th][t]!
def al (t : ℕ) : List ℕ := [List.ofFn (Coin.low.al · |>.val), List.ofFn (Coin.high.al · |>.val)][t]!
def zeros (t b : ℕ) : List (List ℕ × List ℕ) := (List.range (blk b)).map fun s =>
  ([if s = 0 then 113 * t else 113 * t + 59 + sta b + s - 1, 113 * t + 59 + sta b + s], formList t (formOf (th t) (42 - sta b - s)))
def none4 (t i : ℕ) : ℕ := [113 * t + 66, 113 * t + 108, 113 * t + 109, 113 * t + 110][i]!
def partA (t r k : ℕ) : List Out := ((List.range k).filter fun x => 1 < ones x ∧ r = (ones x + 1) / 2).map fun x =>
  one (113 * t + low x) (113 * t + (x ^^^ low x)) (113 * t + x)
def partB (t r k : ℕ) : List Out := ((List.range k).filter fun b => r < blk b).map fun b =>
  one (113 * t + 59 + sta b + r - 1) (113 * t + 16 + sta b + r) (113 * t + 59 + sta b + r)
def partC (t r k : ℕ) : List Out := ((List.range k).filter fun b => 1 ≤ b ∧ r = blk b).map fun b => (zeros t b, [], some (113 * t + 102 + b))
def partD (t r : ℕ) : List Out := if 8 ≤ r ∧ r ≤ 10 then
  [one (none4 t (r - 8)) (113 * t + 59 + sta (r - 7) + blk (r - 7) - 1) (113 * t + 107 + (r - 7))] else []
def kept (t k : ℕ) : List (List ℕ × List ℕ) := (List.range k).map fun b => ([none4 t b], [113 * t + 103 + b])
def partE (t r : ℕ) : List Out := if r = 11 then [(zeros t 0 ++ kept t 4, [], some (113 * t + 112))] else []
def aliases (t k : ℕ) : List Out := (List.range k).map fun b => let f := formList t (formOf (al t) b)
  ([([113 * t + 112], (113 * t + 2 ^ b) :: f)], f, some (226 + 4 * t + b))
def partF (t r : ℕ) : List Out := if r = 12 then aliases t 4 else []
def table (t r : ℕ) : List Out := partA t r 16 ++ partB t r 5 ++ partC t r 5 ++ partD t r ++ partE t r ++ partF t r

variable (a n far : ℕ)
def below (l : ℕ) : ℕ := ((List.range l).map (carries a)).sum
def maskAt : ℕ := 253 + 2 * n
def carryAt : ℕ := maskAt n + 13 * a
def total : ℕ := carryAt a n + below a 13
def colList (l : ℕ) : List ℕ := (List.range a).map (maskAt n + 13 * · + l) ++ (List.range (carries a l)).map (carryAt a n + below a l + ·)
def nth (w : List ℕ) (i : ℕ) : List ℕ := (w.drop i).take 1
def column (l k : ℕ) : List Out := if l + 1 < 13 then (List.range k).map fun j => let w := colList a n l
  ([(w.take (2 * j + 1) ++ nth w (2 * j + 2), nth w (2 * j + 1) ++ nth w (2 * j + 2))], nth w (2 * j + 2),
    some (carryAt a n + below a l + carries a l + j)) else []
def qSum (l k : ℕ) : List ℕ := ((List.range k).filter (·.testBit (l - 8))).flatMap fun s => [252 + n + s, 252 + n + s + 1]
def top (l : ℕ) : List ℕ := qSum n l n ++ if (far / 256).testBit (l - 8) then [252 + n + n] else []
/-- The masked outputs of round r. -/
def plan (r : ℕ) : List Out := table 0 r ++ table 1 r ++ (if r < n then [one (252 + n + r) (252 + r) (252 + n + r + 1)] else []) ++
  if r ≤ 13 then column a n (r - 1) ((colList a n (r - 1)).length / 2) else []

/-- The wire of the model that a number stands for. -/
def inTable (j : ℕ) : Engine.Local :=
  if j < 16 then Engine.mWire (.ofNat _ j) else if j < 59 then Engine.fairWire (j - 16)
  else if j < 102 then let b := ((List.range 5).filter fun b => sta b ≤ j - 59).length - 1; Engine.hWire (.ofNat _ b) (j - 58 - sta b)
  else if j < 107 then Engine.shownAt (.V (.ofNat _ (j - 102))) else if j < 112 then Engine.shownAt (.P (.ofNat _ (j - 107)))
  else Engine.shownAt .kp
def meaning (i : ℕ) : Global a n :=
  if i < 226 then Engine.lift (.ofNat _ (i / 113)) (inTable (i % 113)) else if i < 239 then Engine.eWire far (i - 226)
  else if i < 252 then Engine.column (.ofNat _ (i - 239)) else if i < 252 + n then Engine.chainWire (i - 252)
  else if i < maskAt n then Engine.qWire (i - 252 - n)
  else if h : (i - maskAt n) / 13 < a then [.drawn (.inr (⟨_, h⟩, .ofNat _ (i - maskAt n)))]
  else ((((List.range 12).flatMap Engine.carryWire).drop (i - carryAt a n)).take 1 : Global a n)
def number : Place a n → Option ℕ
  | .cell t c => some (match c.1 with
    | .m x => 113 * t + x | .h b s => 113 * t + 59 + sta b + s - 1 | .V b => 113 * t + 102 + b | .P b => 113 * t + 107 + b
    | .kp => 113 * t + 112 | .J e => 226 + 4 * t + e)
  | .q s => some (252 + n + s + 2)
  | .carry l k => some (carryAt a n + below a (l + 1) + k)
  | .d _ => none
def roundOf : Src (Engine.In (Engine.FairBit n) a) (Place a n) → ℕ | .shown p => p.round | _ => 0
/-- The first round that finds the wire set. -/
def since (i : ℕ) : ℕ := if 239 ≤ i ∧ i < 252 then i - 237 else if 234 ≤ i ∧ i < 239 then i - 212
  else ((meaning a n far i).map (roundOf a n)).foldl max 0 + 1
/-- Round r sets these wires while it lists its outputs. -/
def made (r i : ℕ) : Prop := (r ≤ 13 ∧ i + 1 = 239 + r) ∨ (21 ≤ r ∧ i + 13 = 226 + r)
def sent (r : ℕ) : List (Place a n) := (Engine.coinCircuit a n far).order.filter fun p => p.round = r
def mean (l : List ℕ) : Global a n := l.flatMap (meaning a n far)

variable (τ : Tower)
/-- The sum of some wires of a circuit. -/
def val (W : ℕ) (w : List small.Wire) (l : List ℕ) (k : ℕ) : τ.E := (l.map fun i => wireAt τ (w[i]!).val W k).sum
def IsOut (W m : ℕ) (w : List small.Wire) (o : circuit.Output) (x : Out) : Prop :=
  IsPairs τ W m o.products.val (x.1.map fun t => (val τ W w t.1, val τ W w t.2)) ∧ IsWire τ W m o.linear (val τ W w x.2.1) ∧
  o.out.map (·.val) = x.2.2
/-- All wires have W words to a plane. -/
structure Shape (W m : ℕ) (c : circuit.Circuit) : Prop where
  words : c.words.val = W
  small : W ≤ 2 ^ 10
  room : m ≤ 64 * W
  count : 252 ≤ c.wires.length
  each : ∀ u ∈ c.wires.val, u.val.length = 8 * W
end Cc

end Refine.Pingo.Eng
