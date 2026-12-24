import MirroredPick.Statement.Prime
import MirroredPick.Statement.Table
/-! # The mirrored pick: forms that compare by characters

A step of the mirrored pick compares the `n - 1` secret bits `b` under the top bit of a mask with a public
number `τ`. There is one form for each group of bits, and this file states that the forms are affine in the bits and never zero, and that the number of squares
among them is odd exactly if `b > τ`.

* `Place` gives the run of characters at `N` and the counts of groups.
* `Table` is the table of the pooled pick on eight bits, which the top group takes.
* `Forms` states these three facts on the forms, for all `11 ≤ n ≤ 27`, all `τ` and all `b`.

A form is a function of the number `b`, so that "affine" is a part of the claim. Which
bits a form reads, those of its group and above, shows in its definition and is no part of a claim. -/
noncomputable section
namespace MirroredPick
open Classical Finset

/-- Bit `i` of `x`, as 0 or 1. -/
def bit (x i : ℕ) : ℕ := x / 2 ^ i % 2

/-- The counts `(p, q)` after the lowest `i` bits of `t`, from the start `s`: a bit 1 adds `q` to `p`, and a bit 0 adds
`p` to `q`. -/
def counts (s : ℕ × ℕ) (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => s
  | i + 1 => let c := counts s t i; if bit t i = 1 then (c.1 + c.2, c.2) else (c.1, c.1 + c.2)

/-- The weight of bit `i`: `q` where `t` has 1, and `p` where it has 0. -/
def weight (s : ℕ × ℕ) (t i : ℕ) : ℕ := if bit t i = 1 then (counts s t i).2 else (counts s t i).1

/-- The weighted sum of the lowest `k` bits of `x`. -/
def weighted (s : ℕ × ℕ) (t k x : ℕ) : ℕ := ∑ i ∈ range k, weight s t i * bit x i

/-- Row `τ` of the table on seven bits `x`. Bits 0 to 4 take their weights from the start `(1, 1)`. -/
def row (τ x : ℕ) : ℤ :=
  let r := table.getD τ 0
  r.1 + weighted (1, 1) τ 5 x + r.2.1 * bit x 5 + r.2.2 * bit x 6

/-- The form for `x ≥ t` on eight bits: row `⌊t/2⌋` on bits 1 to 7, plus bit 0 if `t` is odd and plus 1 if it is even,
and the constant 3 at `t = 256`. -/
def topForm (t x : ℕ) : ℤ := if t = 256 then 3 else row (t / 2) (x / 2) + if t % 2 = 1 then (bit x 0 : ℤ) else 1

/-- The place of the later forms. -/
def N : ℤ := -1516225127

/-- The form of the group of `k` bits over `l` lower ones, among `m` bits, at the place `N` and with the value `e` from
the group below, and the value `e` for the group above. -/
def groupForm (N : ℤ) (m τ l k e : ℕ) : (ℕ → ℤ) × ℕ :=
  let a := m - l - k
  let t := τ / 2 ^ l % 2 ^ k + e
  let c := if t = 2 ^ k then (1, 0) else counts (0, 1) t k
  let w (b : ℕ) : ℤ := weighted (0, 1) t k (b / 2 ^ l)
  let largest : ℤ := weighted (0, 1) t k (2 ^ k - 1)
  let h (b : ℕ) : ℕ := #{i ∈ Ico (l + k) m | bit b i = bit τ i}
  let form (p q : ℕ) (w : ℕ → ℤ) (b : ℕ) : ℤ := if q = 0 then 3 else N - a * q - p + q * h b + w b
  if c.1 < c.2 then (form c.2 c.1 fun b => largest - w b, 0) else (form c.1 c.2 w, 1)

/-- The forms from the lowest group up. The list holds the sizes of the groups under the top one, lowest first. -/
def formsUp (N : ℤ) (m τ : ℕ) : List ℕ → ℕ → ℕ → List (ℕ → ℤ)
  | [], l, e => [fun b => topForm (τ / 2 ^ l + e) (b / 2 ^ l)]
  | k :: ks, l, e => (groupForm N m τ l k e).1 :: formsUp N m τ ks (l + k) (groupForm N m τ l k e).2

/-- Sizes from a list, the last one cut to fit `m` bits. -/
def fit : List ℕ → ℕ → List ℕ
  | [], _ => []
  | k :: ks, m => if m = 0 then [] else min k m :: fit ks (m - k)

/-- The sizes of the groups of a mask with `n` bits, from above. -/
def groups (n : ℕ) : List ℕ := fit [8, 4, 3, 3, 2, 2, 2, 2] (n - 1)

/-- The forms `F₁, …, F_g` for the public `τ`, from the top group down. The lowest group starts with `e = 1`. -/
def forms (n τ : ℕ) : List (ℕ → ℤ) := (formsUp N (n - 1) τ (groups n).tail.reverse 0 1).reverse

/-- **The place.** The 36 integers under `N` are non-squares modulo `P`, and so is 3. `N`, `N + 1` and `N + 2` are nonzero
squares. The groups fill the `n - 1` bits, and their number is 2 up to `n = 13`, 3 up to 16, 4 up to 19, 7 at 25 and
8 at 27. -/
def Place : Prop :=
  (∀ i ∈ Icc (1 : ℤ) 36, ¬ IsSquare ((N - i : ℤ) : ZMod P)) ∧ ¬ IsSquare (3 : ZMod P) ∧
  (∀ i ∈ Icc (0 : ℤ) 2, ((N + i : ℤ) : ZMod P) ≠ 0 ∧ IsSquare ((N + i : ℤ) : ZMod P)) ∧
  (∀ n ∈ Icc 11 27, (groups n).sum = n - 1) ∧
  (List.range' 11 17).map (fun n => (groups n).length) = [2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8]

/-- **The table.** For `0 ≤ t ≤ 256` and eight bits `x`, the form is nonzero, and it is a square exactly if `x ≥ t`. -/
def Table : Prop := ∀ t ≤ 256, ∀ x < 256, (topForm t x : ZMod P) ≠ 0 ∧ (IsSquare (topForm t x : ZMod P) ↔ t ≤ x)

/-- **The forms.** For each `τ` there is one form for each group. Each form is affine in the bits and nonzero on all of
them, and the number of forms that are squares is odd exactly if `b > τ`. -/
def Forms : Prop := ∀ n, 11 ≤ n → n ≤ 27 → ∀ τ < 2 ^ (n - 1),
  (forms n τ).length = (groups n).length ∧
  (∀ F ∈ forms n τ, ∃ (c : ℤ) (w : ℕ → ℤ), ∀ b < 2 ^ (n - 1), F b = c + ∑ i ∈ range (n - 1), w i * bit b i) ∧
  ∀ b < 2 ^ (n - 1), (∀ F ∈ forms n τ, (F b : ZMod P) ≠ 0) ∧
    (Odd ((forms n τ).countP fun F => IsSquare (F b : ZMod P)) ↔ τ < b)

end MirroredPick
