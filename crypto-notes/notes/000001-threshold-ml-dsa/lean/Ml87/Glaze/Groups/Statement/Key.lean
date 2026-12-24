import Ml87.Glaze.Centred.Game.Statement.Key
/-! # Glaze on small groups: the key

Sections 2 to 4 of specs/glaze-groups.md and section 2 of proofs/glaze-groups.md. Each set `Z` of 1 to `m = N - T + 1` parties has *copies*, one for each of its windows, and the members of a window hold its copy.
A party rounds its own copy plus a noise to its *part*, and the key is the sum of all parts. The first part of the key lies on a polynomial modulo `p' = 2²⁰ - 3`, and a party answers with its value.
It runs its test on its *rest*, a weighted sum of the copies that it holds. Copies and noises count steps of `2⁻⁵`.

A class is a `Row` whose field `α` holds the size `h` of a group and whose field `groups` holds `α₁, …, α_m`. The fields `α₀` and `fixed` are not read. The names `Deal`, `deal`, `keyed` and `Dealer` of this file
stand in place of those for replicated pieces. Draws are exact here. A party also holds its noise, which the store of the specification leaves out, so a corrupt party shows more here. -/
noncomputable section
namespace Glaze.Game
open Common Finset Classical

namespace Row
variable (ρ : Row)
/-- The size of a group. -/
def h : ℕ := ⌊ρ.α⌋₊
/-- `ω_z`, the windows of a set of `z` parties, and `κ_z`, the windows that hold one member. -/
def windows (z : ℕ) : ℕ := if z ≤ ρ.h then 1 else z / z.gcd ρ.h
def fold (z : ℕ) : ℕ := if z ≤ ρ.h then 1 else ρ.h / z.gcd ρ.h
/-- `κ̄`, and the denominator `2²⁴ D κ̄` of the weights. -/
def folds : ℕ := (Icc 1 ρ.m).lcm ρ.fold
def whole : ℕ := 2 ^ 24 * ρ.D * ρ.folds
/-- The variance of a copy in squared steps, on a part of width `w`. -/
def steps (z : ℕ) (w : ℚ) : ℕ := ⌈1024 * ρ.groups.getD (z - 1) 0 * w ^ 2⌉₊
/-- `2²⁴ γ₂₂, 2²⁴ γ₃₂, 2²⁴ γ₃₃` by `T`, `N`, `h` and the count of signers: Table 2 of the specification, and for 21 and 16 signers Table 2 of proofs/glaze-finished-coins.md. -/
def shared : List ((ℕ × ℕ × ℕ × ℕ) × ℤ × ℤ × ℤ) := [
  ((7, 10, 2, 7), 466034, 0, 0), ((7, 10, 2, 10), 699051, 0, 0), ((7, 10, 3, 7), 484635, 90956, 118835), ((7, 10, 3, 10), 684180, 0, 153005),
  ((13, 19, 2, 13), 133055, 0, 0), ((13, 19, 2, 19), 199656, 0, 0), ((13, 19, 3, 13), 136320, 13826, 15738), ((13, 19, 3, 19), 190488, 0, 21049),
  ((17, 25, 3, 17), 79107, 6154, 6771), ((17, 25, 3, 25), 110274, 0, 9140), ((17, 25, 4, 17), 79102, 6155, 6771), ((17, 25, 4, 25), 110269, 0, 9141),
  ((17, 25, 5, 17), 79095, 6158, 6771), ((17, 25, 5, 25), 110259, 0, 9142), ((17, 25, 4, 21), 100279, 14028, 7109), ((13, 19, 3, 16), 173533, 33147, 16181)]
/-- The weights `W[z][j]` with `j ≥ 2`, for sets of `t'` signers. -/
def many (t' z j : ℕ) : ℤ :=
  let g := (shared.lookup (ρ.T, ρ.N, ρ.h, t')).getD 0
  (if z = 2 ∧ j = 2 then g.1 else if z = 3 ∧ j = 2 then g.2.1 else if z = 3 ∧ j = 3 then g.2.2 else 0) * ρ.D * ρ.folds
/-- The list `W[1][1], …, W[N - t' + 1][1]`, by the program of the specification. -/
def single (t' : ℕ) : List ℤ := (List.range' 1 (ρ.N - t' + 1)).foldl (init := []) fun W z =>
  let t := ρ.m - z + 1
  let left : ℤ := ρ.whole / t - ∑ y ∈ Icc 2 3, ∑ j ∈ Icc 2 y, ρ.many t' y j * (t - 1).choose (j - 1) * (ρ.m - t).choose (y - j)
  W ++ [(left - ∑ y ∈ Ico 1 z, W.getD (y - 1) 0 * ρ.fold y * (ρ.m - t).choose (y - 1)) / ρ.fold z]
/-- The weight of a copy of a set of `z` parties, of which `j` sign. -/
def weight (t' z j : ℕ) : ℤ := if j = 1 then (ρ.single t').getD (z - 1) 0 else ρ.many t' z j
/-- **Equation (1)** for sets of `t'` signers, in units of the weights. -/
def Balanced (t' : ℕ) : Prop := ∀ t ∈ Icc (t' - ρ.T + 1) ρ.m,
  t * ∑ z ∈ Icc 1 ρ.m, ∑ j ∈ Icc 1 z, ρ.fold z * ρ.weight t' z j * (t - 1).choose (j - 1) * (ρ.m - t).choose (z - j) = ρ.whole
/-- The count of inner copies, and the budget (2) on a part of width `w`, with each variance less `e` squared steps. -/
def inner : ℕ := ∑ z ∈ Icc 1 ρ.m, ρ.m.choose z * ρ.windows z
def spent (w : ℚ) (e : ℕ) : ℚ := ∑ z ∈ Icc 1 ρ.m, ρ.m.choose z * ρ.windows z * (1024 * w ^ 2) / (ρ.steps z w - e)
/-- **The conditions on a class** in section 4 of proofs/glaze-groups.md that the lemmas on the key read. -/
structure Class : Prop where
  sizes : 1 ≤ ρ.T ∧ ρ.T ≤ ρ.N ∧ ρ.N ≤ 25 ∧ 2 ≤ ρ.h ∧ ρ.h ≤ min 5 ρ.m ∧ ρ.m ≤ 9
  widths : ∀ w ∈ [ρ.width.1, ρ.width.2], 0 < w ∧ (∀ z ∈ Icc 1 ρ.m, 4 < ρ.steps z w) ∧ ρ.spent w 4 ≤ 1
end Row

namespace Joined
variable {ρ : Row}
/-- A vector modulo the prime `p'`, and an integer vector read modulo it. -/
abbrev Response := Common.Vec 7 (ZMod 1048573)
def modp (v : Common.Vec 7 ℤ) : Response := fun i => v i
/-- The name of a copy: a set of 1 to `m` parties and the number of a window. -/
abbrev Copy (ρ : Row) := {x : Finset (Party ρ) × Fin ρ.m // x.1.Nonempty ∧ #x.1 ≤ ρ.m ∧ x.2.val < ρ.windows #x.1}
namespace Copy
abbrev set (x : Copy ρ) : Finset (Party ρ) := x.1.1
/-- Window `w` holds the members at the places `w d, …, w d + h - 1` modulo `z`, for `d = gcd(z, h)`. -/
def window (x : Copy ρ) : Finset (Party ρ) := let z := #x.set
  {i ∈ x.set | (#{j ∈ x.set | j < i} + z - x.1.2.val * z.gcd ρ.h) % z < ρ.h}
/-- The copy of a single party. -/
def own (i : Party ρ) : Copy ρ := ⟨({i}, ⟨0, Nat.succ_pos _⟩), singleton_nonempty i, Nat.succ_le_succ (Nat.zero_le _), by simp [Row.windows]⟩
end Copy
/-- The point `x_i = i + 1`. -/
def xAt (i : Party ρ) : ZMod 1048573 := i.val + 1

/-- Copies, noises `ψ`, and the values of the polynomial `f` at the points. -/
structure Deal (ρ : Row) where (copy : Copy ρ → Pair) (noise : Party ρ → Pair) (point : Party ρ → Response)
/-- `⌊(x + a)/b⌋` in each coefficient. -/
def divided (x : Pair) (a b : ℤ) : Pair := (fun k => (x.1 k + a) / b, fun k => (x.2 k + a) / b)
namespace Deal
variable (d : Deal ρ)
/-- The part of a party, and the key. -/
def part (i : Party ρ) : Pair := divided (d.copy (.own i) + d.noise i) (16 * ρ.m) (32 * ρ.m)
def secret : Pair := ∑ i, d.part i
/-- What party `i` holds. -/
def heldBy (i : Party ρ) : Deal ρ :=
  ⟨fun x => if i ∈ x.window then d.copy x else 0, fun j => if j = i then d.noise j else 0, fun j => if j = i then d.point j else 0⟩
/-- `D` times the rest of `i` in the signer set `S`. -/
def rest (S : Finset (Party ρ)) (i : Party ρ) : Pair :=
  divided (∑ x with i ∈ x.window, ρ.weight #S #x.set #(x.set ∩ S) • d.copy x) (2 ^ 28 * ρ.folds) (2 ^ 29 * ρ.folds)
/-- The scaled share `D λ f(x_i)` modulo `p'`, centred, with the Lagrange weight at 0 on all points of `S`. Its second part is zero. -/
def share (S : Finset (Party ρ)) (i : Party ρ) : Pair :=
  (fun k => (ρ.D * (∏ j ∈ S.erase i, xAt j * (xAt j - xAt i)⁻¹) * d.point i k).valMinAbs, 0)
end Deal
/-- One deal: exact draws, and a polynomial of degree under `T` with uniform coefficients beside `f(0) = s₁`. -/
def deal (ρ : Row) : PMF (Deal ρ) := do
  let n ← indep fun x : Copy ρ => gauss₂ √(ρ.steps #x.set ρ.width.1) √(ρ.steps #x.set ρ.width.2)
  let ψ ← indep fun _ : Party ρ => gauss₂ √(8192 * ρ.m ^ 2) √(8192 * ρ.m ^ 2)
  let c ← Common.unif (Fin (ρ.T - 1) → Response)
  pure ⟨n, ψ, fun i => modp (Deal.mk n ψ 0).secret.1 + ∑ e, xAt i ^ (e.val + 1) • c e⟩
def keyed (ρ : Row) : PMF (Deal ρ × Pair) := (deal ρ).map fun d => (d, d.secret)

/-- The rules that are fixed before the key is made: `κ` from the number of a row and a rest, the dealer's check, the listed sets with their rows, and the row that each number names. -/
structure Dealer (ρ : Row) where
  shape : ℕ → Pair → Fin 128 → ℤ
  pass : Deal ρ → Prop
  listed : Finset (Party ρ) → ℕ → Prop
  size : ℕ → Size
abbrev Dealer.row (Δ : Dealer ρ) (r : ℕ) : Row := ρ.sized (Δ.size r)
/-- Some set signs at the row `r`. -/
def Dealer.Uses (Δ : Dealer ρ) (r : ℕ) : Prop := ∃ S, #S = (Δ.row r).T' ∧ Δ.listed S r
/-- The rest, from what `i` holds. -/
def Dealer.rest (_ : Dealer ρ) (d : Deal ρ) (S : Finset (Party ρ)) (i : Party ρ) : Pair := (d.heldBy i).rest S i

/-! ## What the proof hands out

Fix a set `U` of `T - 1` parties that holds the corrupt ones. A copy is *inner* if its set misses `U`. -/
variable (U : PieceSet ρ)
/-- `s*`, the sum of the parts of the other `m` parties. -/
def Deal.hidden (d : Deal ρ) : Pair := ∑ i with i ∉ U.1, d.part i
/-- The deal less `s*`. It holds the offsets `n - s*` of the inner copies and all other copies. For a party outside `U`, copy plus noise is its residue and its part is zero. The polynomial is `f - L s*₁`,
where `L` is 1 at 0 and zero on `U`, so its values at 0 and on `U` fix it. -/
def seen (d : Deal ρ) : Deal ρ where
  copy x := if Disjoint x.set U.1 then d.copy x - 32 • d.hidden U else d.copy x
  noise i := if i ∈ U.1 then d.noise i else d.noise i + 32 • d.hidden U - (32 * ρ.m) • d.part i
  point i := d.point i - (∏ u ∈ U.1, (xAt u - xAt i) * (xAt u)⁻¹) • modp (d.hidden U).1
/-- One deal with no check, as the forger sees it, beside the key. -/
def shownDeal : PMF (Deal ρ × Pair) := (keyed ρ).map fun d => (seen U d.1, d.2)

end Joined
end Glaze.Game
