import MirroredPick.Statement.Tests
import MirroredPick.Statement.Residue
/-! # The mirrored pick: the mirror

A point `u` is uniform on a line of `RΛ` residues, on which challenge `k` holds the interval from `S_(k-1)` to `S_k`. A coarse
test of a boundary shifts it by an amount `x_i` that the adversary knows. One secret sign `σ` mirrors the line, so the
shifts cancel. This file states the masses and the order of the outcomes, for *form A*, in
which the point turns with the sign. A *low input*
is a small value that each party adds to a mask or to the point.

* `Threshold`: off Wrap the top bit of a step is 0 exactly if `σ(u - S_i) > x_i`, and `|x_i| ≤ ζ/2`.
* `Masses`: no outcome passes its length, and long intervals get just their lengths.
* `Order`: off Cross and Wrap each pattern is in order, and the path is a function of the outcome.

**Model.** The game is the one after the hop of `Residue`. Lengths, openings `v_i` and the low inputs of all parties but one honest one
are fixed, so the bounds hold for each choice of them. The sign, the honest part of the point and the second part `a` of the
honest low input of each step are drawn. The verdict is read from the mask, and the file `View` joins it to the public
count. A boundary is tested at one place of the tree of levels, so `kit i` is the kit that tests boundary `i`, with the
opening that it shows there. Verdicts are drawn for all boundaries, and a run reads those on its path. The row has
`T ≤ 17` and `l ≤ 6`, and a cheater's low input passes its end by at most `2^15`.

**Left out.** The types give three facts that no claim derives from a protocol. Lengths are integers from zero up. Lengths and the cheaters' low inputs are
independent of sign and point, which rests on the secrecy of kits. The openings `v_i` are independent of sign, point and lengths (the game
after the hop draws them so). Also left out are the chances of Cross and Wrap, and zero tests and openings `P - 1`, at which a real run ends with no
answer. -/
noncomputable section
namespace MirroredPick
open Classical Finset Common

/-- The numbers of a row: the bits `n` and `l` of a step, the count `T` of parties and the circle of `ϰ R`. -/
structure Row where
  (n l T ϰ : ℕ)

namespace Row
variable (r : Row)
def Ok : Prop := 11 ≤ r.n ∧ r.n ≤ 27 ∧ r.l ≤ 6 ∧ 1 ≤ r.T ∧ r.T ≤ 17 ∧ r.T - 1 ≤ 2 ^ r.l ∧ (r.ϰ = 4 ∨ r.ϰ = 8)
/-- A cell, `U = (P - 1)/2^n`. -/
def U : ℕ := (P - 1) / 2 ^ r.n
/-- The line has `RΛ = (P - 1)/ϰ` residues. -/
def line : ℕ := (P - 1) / r.ϰ
/-- The zone `ζ = (1 + (T - 1)/2^l + 2^-6) U`. All divisions are exact, since `2^26` divides `U`. -/
def zone : ℕ := r.U + (r.T - 1) * (r.U / 2 ^ r.l) + r.U / 2 ^ 6
/-- The centre `c = ⌊ζ/2⌋`. -/
def c : ℕ := r.zone / 2
end Row

/-- What is fixed of a step: the opening `v`, and the sum `s` of the low inputs of all parties but one honest one. -/
structure Kit where
  v : ZMod P
  s : ℕ

namespace Kit
variable (r : Row) (κ : Kit)
/-- Each of `T - 1` low inputs of a step ends at `U/2^l + 2^34`, and a cheater passes this end by at most `2^15`. -/
def Ok : Prop := κ.s ≤ (r.T - 1) * (r.U / 2 ^ r.l + 2 ^ 34 + 2 ^ 15)
/-- The value under the mask and `a`, for `d = σ(u - S)`: the opening is `v = d - c + s + a + ρ`, where `ρ` holds the `n + l` bits
and the first part of the honest low input. -/
def masked (d : ℤ) : ZMod P := (d - r.c + κ.s : ℤ)
/-- The shift `x = (v mod U) - U - (s + a) + c`. -/
def shift (a : ℤ) : ℤ := (κ.v.val % r.U : ℕ) - r.U - (κ.s + a) + r.c
/-- The top bit of `v_hi - ρ_hi` is 0. At `v = P - 1` the definition puts `d > x` in its place. -/
def Zero (d a : ℤ) : Prop :=
  if κ.v = -1 then κ.shift r a < d else TopZero r.n (κ.v.val / r.U) ((κ.v - κ.masked r d - a).val / r.U)
/-- The second part `a` of the honest low input: uniform below `2^34`, among the values that leave the mask a preimage. -/
def second (d : ℤ) : PMF ℤ := further (↑) (κ.masked r d) (interval 0 (2 ^ 34 - 1)) κ.v
/-- The verdict on a boundary `S` at the point `u`: true for *above*. -/
def verdict (σ : ℤˣ) (u S : ℤ) : PMF Bool :=
  (κ.second r (σ * (u - S))).map fun a => decide (κ.Zero r (σ * (u - S)) a ↔ σ = 1)
end Kit

/-- How a nonce ends: at a challenge `k`, high, or refused for a pattern out of order. -/
inductive Outcome
  | pass (k : ℕ)
  | high
  | refused

/-- An outcome and its path, the list of the tested boundaries with their verdicts. -/
abbrev Run : Type := Outcome × List (ℕ × Bool)

/-- A level tests the `w` boundaries `lo + i · part`. If its verdicts fall once from above to not above, the run goes on
with the count of those that say above, and otherwise it is refused. -/
def level (above : ℕ → Bool) (lo part w : ℕ) (next : ℕ → Run) : Run :=
  let j := #{i ∈ Icc 1 w | above (lo + i * part)}
  let rest := if ∀ i ∈ Icc 1 w, above (lo + i * part) = decide (i ≤ j) then next j else (.refused, [])
  (rest.1, (List.range' 1 w).map (fun i => (lo + i * part, above (lo + i * part))) ++ rest.2)

/-- The later levels, on the range over `lo` that the verdicts leave. A radix `b` cuts it into `b` equal parts and tests the
`b - 1` boundaries between them. At the end `lo + 1` is the least tested boundary that does not say above. -/
def later (above : ℕ → Bool) : List ℕ → ℕ → Run
  | [], lo => (.pass (lo + 1), [])
  | b :: bs, lo => level above lo bs.prod (b - 1) fun j => later above bs (lo + j * bs.prod)

/-- The search on the radices `b₁, b₂, …`. The first level tests the `b₁` boundaries `i K/b₁`, up to `K`. -/
def search (b₁ : ℕ) (bs : List ℕ) (above : ℕ → Bool) : Run :=
  level above 0 bs.prod b₁ fun j => if j = b₁ then (.high, []) else later above bs (j * bs.prod)

/-- What is fixed of a nonce: radices, lengths `L₁, …, L_K`, kits, and the low inputs `s₀` of the point but for one honest
one. -/
structure Nonce extends Row where
  b₁ : ℕ
  bs : List ℕ
  L : ℕ → ℕ
  kit : ℕ → Kit
  s₀ : ℕ

namespace Nonce
variable (ν : Nonce)
def K : ℕ := ν.b₁ * ν.bs.prod
/-- Each of `T - 1` low inputs of the point ends at `U/2^l`, and a cheater passes this end by at most `2^15`. -/
def Ok : Prop := ν.toRow.Ok ∧ 1 ≤ ν.b₁ ∧ (∀ b ∈ ν.bs, 2 ≤ b) ∧ (∀ i, (ν.kit i).Ok ν.toRow) ∧
  ν.s₀ ≤ (ν.T - 1) * (ν.U / 2 ^ ν.l + 2 ^ 15)
/-- The boundaries `S_k = L₁ + ⋯ + L_k`. -/
def S (k : ℕ) : ℤ := ∑ i ∈ Icc 1 k, ν.L i
/-- The point `u = RΛ/2 + σ a`, where `a` is `y`, uniform on the line, plus `s₀`, less `RΛ/2 + (T - 1) U/2^(l+1)`. -/
def point (σ : ℤˣ) (y : ℤ) : ℤ :=
  (ν.line / 2 : ℕ) + σ * (y + ν.s₀ - (ν.line / 2 : ℕ) - ((ν.T - 1) * (ν.U / 2 ^ (ν.l + 1)) : ℕ))
/-- A run under the sign `σ`. It returns the point and the result of the search. -/
def under (σ : ℤˣ) : PMF (ℤ × Run) := do
  let y ← interval 0 (ν.line - 1)
  let above ← each (ν.K + 1) fun i => (ν.kit i).verdict ν.toRow σ (ν.point σ y) (ν.S i)
  pure (ν.point σ y, search ν.b₁ ν.bs fun i => above (Fin.ofNat _ i))
/-- The game: a uniform sign, and a run under it. -/
def game : PMF (ℤ × Run) := (unif ℤˣ).bind ν.under
/-- Cross: `L_k ≤ ζ` for some `k` with `u` within `ζ` of `[S_(k-1), S_k]`. -/
def Cross (u : ℤ) : Prop := ∃ k ∈ Icc 1 ν.K, ν.L k ≤ ν.zone ∧ ν.S (k - 1) - ν.zone ≤ u ∧ u ≤ ν.S k + ν.zone
/-- Wrap: `S_K - u > (ϰ/2 - 0.01) RΛ`. -/
def Wrap (u : ℤ) : Prop := ((ν.ϰ : ℚ) / 2 - 0.01) * ν.line < ν.S ν.K - u
/-- The mass of an outcome with neither Cross nor Wrap. -/
def mass (o : Outcome) : ℝ := (ν.game.toOuterMeasure {z | z.2.1 = o ∧ ¬ ν.Cross z.1 ∧ ¬ ν.Wrap z.1}).toReal
/-- The path of the pattern that says above just under `k`. -/
def path (k : ℕ) : List (ℕ × Bool) := (search ν.b₁ ν.bs (· < k)).2
end Nonce

/-- **The threshold.** Let `|d| ≤ (ϰ/2 - 0.01) RΛ`, and let `a` be a value that the game can draw. Then the top bit is 0
exactly if `d > x` (by definition at `v = P - 1`), and `|x| ≤ ζ/2`. -/
def Threshold : Prop := ∀ (r : Row) (κ : Kit), r.Ok → κ.Ok r → ∀ d : ℤ, |(d : ℚ)| ≤ ((r.ϰ : ℚ) / 2 - 0.01) * r.line →
  ∀ a ∈ (κ.second r d).support, (κ.Zero r d a ↔ κ.shift r a < d) ∧ 2 * |κ.shift r a| ≤ r.zone

/-- **The masses.** The mass of `k` is at most `L_k/RΛ`, and that of high at most `1 - S_K/RΛ + (S_K + ζ - RΛ)₊/RΛ`. If all
`L_k > ζ` and `S_K + ζ ≤ RΛ`, both are equalities. -/
def Masses : Prop := ∀ ν : Nonce, ν.Ok →
  (∀ k ∈ Icc 1 ν.K, ν.mass (.pass k) ≤ ν.L k / ν.line) ∧
  ν.mass .high ≤ 1 - ν.S ν.K / ν.line + max 0 (ν.S ν.K + ν.zone - ν.line : ℝ) / ν.line ∧
  ((∀ k ∈ Icc 1 ν.K, ν.zone < ν.L k) → ν.S ν.K + ν.zone ≤ ν.line →
    (∀ k ∈ Icc 1 ν.K, ν.mass (.pass k) = ν.L k / ν.line) ∧ ν.mass .high = 1 - ν.S ν.K / ν.line)

/-- **The order.** Off Cross and Wrap a run is not refused. It ends at some `k ≤ K` or high, on the path that this
outcome fixes. -/
def Order : Prop := ∀ ν : Nonce, ν.Ok → ∀ z ∈ ν.game.support, ¬ ν.Cross z.1 → ¬ ν.Wrap z.1 →
  (∃ k ∈ Icc 1 ν.K, z.2 = (.pass k, ν.path k)) ∨ z.2 = (.high, ν.path (ν.K + 1))

end MirroredPick
