import Pingo.Scores.Statement.Shells

/-! # Pingo: squares in fixed time (lemma S)

A signer shows that an integer `x` is not negative by three squares with the sum `4 x + 1`. It must find them in a time that
reads no secret. Three small programs serve. `Scan` takes a root from the top, `y = ⌊√n⌋ - j` for `j = 0, 1, …`, and
looks for two squares in `n - y²` by the classical walk, always for the same number of tries and steps. `Four` takes one even
root first, which leaves a number below `2³⁴` for the scan. `Rest` takes two roots and leaves a short rest.

The relation reads five such ranges. In one of them, named (R4), the number is `4 ϱ (H_l - ϱ) + 1` for the radius `ϱ` at 12 bits
and the printed end `H_l` of its shell.

**Model.** The programs are functions on integers, line by line as the proof prints them. The specification prints a form
whose walks stand still at a hit and may be longer, and `Standing` says that it returns the same integers. For the claim on
time, each program is written once more as a list of assignments with no branch and no loop, in which each choice is a
product with 0 or 1. This list reads `b` and `J` alone, and it computes the same values (`FixedSteps`). The integer root and the
comparison are single operations here. That each operation takes a fixed time on words of a fixed width is a duty of an
implementation, and `Widths` only bounds `m`, `u` and `v` in a walk of the first form.

**Premises.** None. The claims on counts are about the printed numbers, so a changed end `H_l` needs a new run. That an honest
signer's numbers lie in these ranges is stated with the entries of a proof (`Calls` and `Rounds`). -/
namespace Pingo.Squares
open Finset

/-- The integer root `⌊√x⌋`. It is zero on negative numbers, where no program of an honest signer reads it. -/
def isqrt (x : ℤ) : ℤ := Int.sqrt x

/-- What a scan carries from step to step: the flag and the output. -/
structure State where
  found : Bool
  out : Fin 3 → ℤ

/-- The state of a scan, with the two values `u` and `v` of its current walk. -/
structure Walker where
  state : State
  u : ℤ
  v : ℤ

/-- One step of the walk for two squares with the sum `m`, under the first root `y`: keep the first hit, then raise `u` or lower
`v`. -/
def Walker.step (y m : ℤ) (w : Walker) : Walker :=
  let e := w.u ^ 2 + w.v ^ 2 - m
  let hit := e = 0 ∧ w.state.found = false
  { state := { found := if hit then true else w.state.found, out := if hit then ![y, w.u, w.v] else w.state.out }
    u := if e ≤ 0 then w.u + 1 else w.u
    v := if e ≤ 0 then w.v else w.v - 1 }

/-- The number of steps of try `j`, a public value. -/
def length (b j : ℕ) : ℕ := Nat.sqrt (2 * (j + 1) * 2 ^ (b / 2)) + 1

/-- `k` steps of the walk from `u = 0` and `v = ⌊√m⌋`. -/
def walker (y m : ℤ) (k : ℕ) (s : State) : Walker := (Walker.step y m)^[k] ⟨s, 0, isqrt m⟩

/-- The state after these steps. -/
def walk (y m : ℤ) (k : ℕ) (s : State) : State := (walker y m k s).state

/-- The first root of try `j`. -/
def first (n : ℤ) (j : ℕ) : ℤ := max (isqrt n - j) 0

/-- The whole run of `Scan(n, b, J)`. -/
def run (n : ℤ) (b J : ℕ) : State :=
  (List.range J).foldl (fun s j => walk (first n j) (n - first n j ^ 2) (length b j) s) ⟨false, 0⟩

/-- `Scan(n, b, J)`. -/
def scan (n : ℤ) (b J : ℕ) : Fin 3 → ℤ := (run n b J).out

/-- The first root of `Four`: the integer root with its low bit cleared. -/
def evenRoot (n : ℤ) : ℤ := isqrt n - isqrt n % 2

/-- `Four(n)`. -/
def four (n : ℤ) : Fin 4 → ℤ := Fin.cons (evenRoot n) (scan (n - evenRoot n ^ 2) 34 98)

/-- `Rest(x)`, the values `y₁`, `y₂` and `z`. -/
def rest (x : ℤ) : ℤ × ℤ × ℤ :=
  let y₁ := isqrt x
  let y₂ := isqrt (x - y₁ ^ 2)
  (y₁, y₂, x - y₁ ^ 2 - y₂ ^ 2)

/-! ## The form of the specification -/

/-- One step of a walk that stands still at a hit. -/
def still (m : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  let e := p.1 ^ 2 + p.2 ^ 2 - m
  (if e < 0 then p.1 + 1 else p.1, if 0 < e then p.2 - 1 else p.2)

/-- The scan with `L j` such steps in try `j`. It returns the values of the first try that ends at a hit. -/
def standing (n : ℤ) (L : ℕ → ℕ) (J : ℕ) : Option (Fin 3 → ℤ) :=
  (List.range J).findSome? fun j =>
    let y := first n j
    let p := (still (n - y ^ 2))^[L j] (0, isqrt (n - y ^ 2))
    if p.1 ^ 2 + p.2 ^ 2 = n - y ^ 2 then some ![y, p.1, p.2] else none

/-! ## The programs as lists of assignments -/

/-- The registers. -/
inductive Reg
  | n | s | y | m | u | v | e | low | hit | found | out0 | out1 | out2 | even
  deriving DecidableEq

/-- The operations. None of them chooses what is computed next. -/
inductive Term
  | reg (r : Reg)
  | num (z : ℤ)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  /-- The integer root. -/
  | root (a : Term)
  /-- 1 if the value is at most zero, and 0 otherwise. -/
  | atMost (a : Term)
  /-- The low bit. -/
  | odd (a : Term)

/-- The value of a term. -/
def Term.eval (ρ : Reg → ℤ) : Term → ℤ
  | reg r => ρ r
  | num z => z
  | add a b => a.eval ρ + b.eval ρ
  | sub a b => a.eval ρ - b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ
  | root a => isqrt (a.eval ρ)
  | atMost a => if a.eval ρ ≤ 0 then 1 else 0
  | odd a => a.eval ρ % 2

/-- A program assigns terms to registers, in order. -/
abbrev Code := List (Reg × Term)

/-- The registers after a run. -/
def Code.exec (c : Code) (ρ : Reg → ℤ) : Reg → ℤ := c.foldl (fun ρ l => Function.update ρ l.1 (l.2.eval ρ)) ρ

section Code
open Term

/-- `r` takes the value of `x` if the register hit holds 1, and keeps its own if it holds 0. -/
def keep (r x : Reg) : Reg × Term := (r, add (reg r) (mul (reg .hit) (sub (reg x) (reg r))))

/-- One step of the walk, in nine assignments. -/
def stepCode : Code := [
  (.e, sub (add (mul (reg .u) (reg .u)) (mul (reg .v) (reg .v))) (reg .m)),
  (.low, atMost (reg .e)),
  (.hit, mul (mul (reg .low) (atMost (sub (num 0) (reg .e)))) (sub (num 1) (reg .found))),
  keep .out0 .y, keep .out1 .u, keep .out2 .v,
  (.found, add (reg .found) (reg .hit)),
  (.u, add (reg .u) (reg .low)),
  (.v, sub (reg .v) (sub (num 1) (reg .low)))]

/-- Try `j`: four assignments with one root, then the steps. -/
def tryCode (b j : ℕ) : Code := [
  (.y, mul (sub (reg .s) (num j)) (sub (num 1) (atMost (sub (reg .s) (num j))))),
  (.m, sub (reg .n) (mul (reg .y) (reg .y))),
  (.u, num 0),
  (.v, root (reg .m))] ++ (List.replicate (length b j) stepCode).flatten

/-- `Scan`: five assignments with one root, then the tries. -/
def scanCode (b J : ℕ) : Code :=
  [(.s, root (reg .n)), (.found, num 0), (.out0, num 0), (.out1, num 0), (.out2, num 0)] ++ (List.range J).flatMap (tryCode b)

/-- `Four`. -/
def fourCode : Code := [(.even, root (reg .n)), (.even, sub (reg .even) (odd (reg .even))),
  (.n, sub (reg .n) (mul (reg .even) (reg .even)))] ++ scanCode 34 98

/-- `Rest`. -/
def restCode : Code := [(.out0, root (reg .n)), (.n, sub (reg .n) (mul (reg .out0) (reg .out0))), (.out1, root (reg .n)),
  (.out2, sub (reg .n) (mul (reg .out1) (reg .out1)))]
end Code

/-! ## Claims -/

/-- The values `x` are not negative, and their squares sum to `n`. -/
def Roots {k : ℕ} (x : Fin k → ℤ) (n : ℤ) : Prop := ∑ i, x i ^ 2 = n ∧ ∀ i, 0 ≤ x i

/-- One of the first `J` tries leaves a sum of two squares. -/
def Reaches (n : ℤ) (J : ℕ) : Prop := ∃ j < J, ∃ u v : ℤ, n - first n j ^ 2 = u ^ 2 + v ^ 2

/-- The counts `b` and `J` serve each `n ≡ 1 (mod 4)` below `2^b`. -/
def Serves (b J : ℕ) : Prop := ∀ n : ℤ, 0 ≤ n → n < 2 ^ b → n % 4 = 1 → Roots (scan n b J) n

/-- The lower end of the range of the radius at 12 bits in shell `l`. The upper end is `H_l`. In shell 0 the programs draw no
radius below 8. -/
def least (l : ℕ) : ℕ := if l = 0 then 2 ^ 15 else Scores.ends (l - 1) - 1

/-- The number of steps in all walks of a scan. -/
def steps (b J : ℕ) : ℕ := ∑ j ∈ range J, length b j

/-- **The walk finds two squares if there are any.** Let `m` be a sum of two squares and `k > ⌊√m⌋`. A walk of `k` steps
from a state that has found nothing ends with `y` and two values, not negative, whose squares sum to `m`. If `m` is no sum of
two squares, or the state has found its output before, then a walk of any length keeps flag and output. -/
def Finds : Prop := ∀ (y m : ℤ) (k : ℕ) (s : State),
  (s.found = false → (∃ u v : ℤ, m = u ^ 2 + v ^ 2) → isqrt m < k →
    (walk y m k s).found = true ∧ ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ m = u ^ 2 + v ^ 2 ∧ (walk y m k s).out = ![y, u, v]) ∧
  (s.found = true ∨ (¬∃ u v : ℤ, m = u ^ 2 + v ^ 2) →
    (walk y m k s).found = s.found ∧ (walk y m k s).out = s.out)

/-- **The scan returns three squares as soon as one try leaves two.** For `0 ≤ n < 2^b` and even `b` each walk is long
enough. If no try leaves two squares, the scan returns three zeros. -/
def Returns : Prop := ∀ (n : ℤ) (b J : ℕ), Even b → 0 ≤ n → n < 2 ^ b →
  (Reaches n J → Roots (scan n b J) n) ∧ (¬Reaches n J → scan n b J = 0)

/-- **Lemma S (a), short ranges.** -/
def Short : Prop := Serves 20 32 ∧ Serves 24 43

/-- **Lemma S (a), the range below `2³⁴`.** -/
def Long : Prop := Serves 34 98

/-- **Lemma S (a), the radius.** For each shell `l` and each radius `ϱ` at 12 bits in its range, 34 tries serve the number of
(R4). These are 65,640 pairs. -/
def Radii : Prop := (∀ l < 16, ∀ ϱ : ℤ, least l ≤ ϱ → ϱ ≤ Scores.ends l →
    Roots (scan (4 * ϱ * (Scores.ends l - ϱ) + 1) 34 34) (4 * ϱ * (Scores.ends l - ϱ) + 1)) ∧
  ∑ l ∈ range 16, (Scores.ends l + 1 - least l) = 65640

/-- **Lemma S (b).** `Four` returns four squares with the sum `n`, and the last three sum to under `4 √n + 4`. -/
def FourSquares : Prop := ∀ n : ℤ, 0 ≤ n → n < 2 ^ 64 → n % 4 = 1 →
  Roots (four n) n ∧ ((∑ i : Fin 3, four n i.succ ^ 2 : ℤ) : ℝ) < 4 * √n + 4

/-- **Lemma S (c).** The second root is at most `√(2 y₁)`, and the rest lies in `[0, 2 y₂]`. -/
def RestSmall : Prop := ∀ x : ℤ, 0 ≤ x →
  x = (rest x).1 ^ 2 + (rest x).2.1 ^ 2 + (rest x).2.2 ∧ 0 ≤ (rest x).1 ∧ 0 ≤ (rest x).2.1 ∧
  (rest x).2.1 ^ 2 ≤ 2 * (rest x).1 ∧ 0 ≤ (rest x).2.2 ∧ (rest x).2.2 ≤ 2 * (rest x).2.1

/-- **Lemma S (d).** From any registers, the lists of assignments compute the three programs on the value in the register `n`.
The list for a scan has `5 + 4 J` assignments and nine more for each step. At the printed lengths the five scans of a proof take
442,947 steps. -/
def FixedSteps : Prop :=
  (∀ (b J : ℕ) (ρ : Reg → ℤ), let ρ' := (scanCode b J).exec ρ; ![ρ' .out0, ρ' .out1, ρ' .out2] = scan (ρ .n) b J) ∧
  (∀ ρ : Reg → ℤ, let ρ' := fourCode.exec ρ; ![ρ' .even, ρ' .out0, ρ' .out1, ρ' .out2] = four (ρ .n)) ∧
  (∀ ρ : Reg → ℤ, let ρ' := restCode.exec ρ; (ρ' .out0, ρ' .out1, ρ' .out2) = rest (ρ .n)) ∧
  (∀ b J : ℕ, (scanCode b J).length = 5 + 4 * J + 9 * steps b J) ∧
  steps 20 32 = 5600 ∧ steps 34 98 = 333633 ∧ steps 34 34 = 69082 ∧ steps 24 43 = 17316 ∧
  steps 20 32 + steps 34 98 + steps 34 34 + 2 * steps 24 43 = 442947

/-- **The form of the specification returns the same integers**, for walks of at least the printed lengths. It returns nothing
exactly if no try leaves two squares. -/
def Standing : Prop := ∀ (n : ℤ) (b J : ℕ) (L : ℕ → ℕ), Even b → 0 ≤ n → n < 2 ^ b → (∀ j, length b j ≤ L j) →
  (Reaches n J → standing n L J = some (scan n b J)) ∧ (¬Reaches n J → standing n L J = none)

/-- **The values of a walk are short.** In try `j` the number `m` lies in `[0, 2 (j + 1) 2^(b/2))`, and after `k` steps `u` lies in
`[0, k]` and `v` in `[⌊√m⌋ - k, ⌊√m⌋]`. -/
def Widths : Prop :=
  (∀ (n : ℤ) (b j : ℕ), Even b → 0 ≤ n → n < 2 ^ b → 0 ≤ n - first n j ^ 2 ∧ n - first n j ^ 2 < 2 * (j + 1) * 2 ^ (b / 2)) ∧
  ∀ (y m : ℤ) (k : ℕ) (s : State), 0 ≤ (walker y m k s).u ∧ (walker y m k s).u ≤ k ∧
    isqrt m - k ≤ (walker y m k s).v ∧ (walker y m k s).v ≤ isqrt m

end Pingo.Squares
