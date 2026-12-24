import Glaze.Lasting.Statement.Lane

/-!
# A lane for a coin on wires

Part (c) of Lemma E3 of proofs/glaze-menu.md. A coin has `n` sources and masks, and plain slots. Each
opened value has a formula of degree 2 in the sources and masks, with any products, and of degree 1 in the plain slots.
A lane takes a weighted sum of all formulas. A fixed rule writes its terms of degree 2 as `n` squares of linear forms
with weight 1 and one with weight `ν`, and each form meets a spare slot. All is modulo a prime `p` with a number `ν` that is
no square. That file takes the prime `P` of 44 bits and `ν = 7`.

The hash that gives the weights is read as a uniform draw. Where two forms of factor `ν` are turned, `x` is the later one.
No claim tests the order of forms or the choice of roots, so none shows that they match that file.

Not in Lean: the plans and formulas of the coins of that file, that formulas, slots, opened values and spare sums are fixed before
the draw (`PassClaim` fixes them, and is false if a spare sum follows the weights), the factor for hash calls, that
differences hide the slots, that the linear claims are tested, and parts (a), (b) and (d).
-/

noncomputable section

namespace Glaze.Menu

open Matrix
open Glaze.Lasting (root chance)
open scoped Classical

/-- A vector, or a linear form by its factors. -/
abbrev Form (p n : ℕ) : Type := Fin n → ZMod p
/-- The matrix `A` of the quadratic form `aᵀ A a`. -/
abbrev Quad (p n : ℕ) : Type := Matrix (Fin n) (Fin n) (ZMod p)

section
variable {p n : ℕ} [Fact p.Prime]

/-- The unit vectors in order, and then the sums of two. -/
def tries (p n : ℕ) : List (Form p n) :=
  ((List.finRange n).map fun i => Pi.single i 1) ++
    (List.finRange n).flatMap fun i => ((List.finRange n).filter (i < ·)).map fun j => Pi.single i 1 + Pi.single j 1

/-- The first of them with `vᵀ A v ≠ 0`. -/
def pivot (A : Quad p n) : Option (Form p n) := (tries p n).find? fun v => v ⬝ᵥ A *ᵥ v ≠ 0

/-- One step subtracts `A v vᵀ A / vᵀ A v`. -/
def lower (A : Quad p n) (v : Form p n) : Quad p n := A - (v ⬝ᵥ A *ᵥ v)⁻¹ • vecMulVec (A *ᵥ v) (v ᵥ* A)

/-- The loop, cut at `k` steps. Each step puts out the factor `1/vᵀ A v` and the form `A v`. -/
def steps : ℕ → Quad p n → List (ZMod p × Form p n)
  | 0, _ => []
  | k + 1, A => match pivot A with
    | none => []
    | some v => ((v ⬝ᵥ A *ᵥ v)⁻¹, A *ᵥ v) :: steps k (lower A v)

variable (ν : ZMod p)

/-- The forms whose factor is a square, scaled to the factor 1. -/
def plain (A : Quad p n) : List (Form p n) := ((steps n A).filter fun x => IsSquare x.1).map fun x => root x.1 • x.2

/-- The other forms, scaled to the factor `ν`. -/
def odd (A : Quad p n) : List (Form p n) :=
  ((steps n A).filter fun x => ¬ IsSquare x.1).map fun x => root (x.1 / ν) • x.2

/-- The least positive number `α` for which `ν - α²` is a square. -/
def alpha : ℕ := sInf {a : ℕ | 0 < a ∧ IsSquare (ν - (a : ZMod p) ^ 2)}

/-- The root `β'` of `ν - α²`. -/
def beta : ZMod p := root (ν - (alpha ν : ZMod p) ^ 2)

/-- Turns forms of factor `ν` two by two into forms of factor 1. It gives the turned forms, and the form that is left or 0. -/
def turn : List (Form p n) → List (Form p n) × Form p n
  | x :: y :: l => (((alpha ν : ZMod p) • x + beta ν • y) :: (beta ν • x - (alpha ν : ZMod p) • y) :: (turn l).1, (turn l).2)
  | [x] => ([], x)
  | [] => ([], 0)

/-- The forms of factor 1 in their order, and then the turned pairs, taken from the last. -/
def ones (A : Quad p n) : List (Form p n) := plain A ++ (turn ν (odd ν A).reverse).1

/-- The form of each spare slot: `some i` is slot `i` of weight 1, and `none` is the slot of weight `ν`. A slot with no form
takes the form 0. -/
def form (A : Quad p n) : Option (Fin n) → Form p n
  | some i => (ones ν A).getD i 0
  | none => (turn ν (odd ν A).reverse).2

/-- The weight of a spare slot. -/
def weight : Option (Fin n) → ZMod p
  | some _ => 1
  | none => ν

end

/-- **The rule lowers the rank.** Let `p` be odd and `A` symmetric. (a) The rule finds a vector just if `A ≠ 0`. (b) A step keeps
the matrix symmetric, lowers the rank by one and is an identity of quadratic forms. (c) The loop ends by itself within `n`
steps. It puts out as many forms as the rank, and their squares under their factors add up to the quadratic form. -/
def RuleClaim : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (A : Quad p n), p ≠ 2 → A.IsSymm →
    (pivot A = none ↔ A = 0) ∧
    (∀ v, pivot A = some v → (lower A v).IsSymm ∧ (lower A v).rank + 1 = A.rank ∧
      ∀ a, a ⬝ᵥ A *ᵥ a = (v ⬝ᵥ A *ᵥ v)⁻¹ * (A *ᵥ v ⬝ᵥ a) ^ 2 + a ⬝ᵥ lower A v *ᵥ a) ∧
    (∀ k ≥ n, steps k A = steps n A) ∧ (steps n A).length = A.rank ∧ A.rank ≤ n ∧
    ∀ a, ((steps n A).map fun x => x.1 * (x.2 ⬝ᵥ a) ^ 2).sum = a ⬝ᵥ A *ᵥ a

/-- **The forms fit the spare slots.** Let `ν` be no square and `A` symmetric. Then `α² + β'² = ν`, at most `n` forms have the
factor 1, and the weighted squares of the forms of all `n + 1` spare slots add up to the quadratic form. -/
def SlotsClaim : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (ν : ZMod p) (A : Quad p n), ¬ IsSquare ν → A.IsSymm →
    (alpha ν : ZMod p) ^ 2 + beta ν ^ 2 = ν ∧ (ones ν A).length ≤ n ∧
    ∀ a, ∑ s, weight ν s * (form ν A s ⬝ᵥ a) ^ 2 = a ⬝ᵥ A *ᵥ a

/-- The public factors of the `no` opened values (squares of sources and the last opening among them), on a coin with `n`
sources and masks and `np` plain slots. -/
structure Wired (p n np no : ℕ) where
  /-- the factor of the product of two slots, for each ordered pair -/
  quad : Fin no → Quad p n
  /-- factors of sources and masks -/
  lin : Fin no → Form p n
  /-- factors of plain slots -/
  plain : Fin no → Form p np
  const : Fin no → ZMod p

namespace Wired

variable {p n np no : ℕ} [Fact p.Prime] (κ : Wired p n np no)

/-- The terms of degree under 2. -/
def rest (a : Form p n) (b : Form p np) (j : Fin no) : ZMod p := κ.lin j ⬝ᵥ a + κ.plain j ⬝ᵥ b + κ.const j

/-- The true value of each opening, on the slots `a` and `b`. -/
def truth (a : Form p n) (b : Form p np) (j : Fin no) : ZMod p := a ⬝ᵥ κ.quad j *ᵥ a + κ.rest a b j

/-- The symmetric matrix of the terms of degree 2 in the sum under the weights `ψ`. -/
def matrix (ψ : Form p no) : Quad p n := (2 : ZMod p)⁻¹ • ∑ j, ψ j • (κ.quad j + (κ.quad j)ᵀ)

/-- `Lf`: the weighted sum of the opened values `t`, less the weighted terms of degree under 2. -/
def Lf (ψ t : Form p no) (a : Form p n) (b : Form p np) : ZMod p := ∑ j, ψ j * t j - ∑ j, ψ j * κ.rest a b j

end Wired

/-- **Lemma Q2 (b) and (c) of proofs/glaze-lasting-pool.md, on wires.** Let `ν` be no square.
(b) Let `sp` be the spare slots, `u` the plain slot of the lane, `t` and `ss` the opened values, and let each difference
`df s = form s (a) - sp s` be true. Then the left side of the lane's equation less the right is the weighted sum of the
errors less the error of the spare sum.
(c) For fixed errors `e ≠ 0` and fixed values `δ`, the weighted sums of the errors meet `δ` in all of `L` lanes with chance
`p^-L`, under uniform weights. One lane gives `1/p`. -/
def WiredLaneClaim : Prop :=
  ∀ (p n np no : ℕ) [Fact p.Prime] (κ : Wired p n np no) (ν : ZMod p), ¬ IsSquare ν →
    (∀ (ψ t : Form p no) (a : Form p n) (b : Form p np) (sp : Option (Fin n) → ZMod p) (u ss : ZMod p),
      let df := fun s => form ν (κ.matrix ψ) s ⬝ᵥ a - sp s
      let ssTrue := ∑ s, weight ν s * sp s ^ 2 - u
      (κ.Lf ψ t a b - 2 * ∑ s, weight ν s * df s * sp s - u) - (∑ s, weight ν s * df s ^ 2 + ss) =
        ∑ j, ψ j * (t j - κ.truth a b j) - (ss - ssTrue)) ∧
    ∀ (L : ℕ) (e : Form p no) (δ : Fin L → ZMod p), e ≠ 0 →
      chance (fun ψ : Fin L → Form p no => ∀ l, ∑ j, ψ l j * e j = δ l) = (1 / (p : ℝ)) ^ L

/-- **A false opening passes rarely.** Fix the coin, its slots, its opened values `t` with a false one among them, and the spare
slots, plain slot and spare sum of each of `L` lanes. Under uniform weights all `L` equations hold on true differences with
chance `p^-L`. The number `P` is prime, 7 is no square modulo `P`, and five lanes give under `2^-219.5` for one draw. -/
def PassClaim : Prop :=
  (∀ (p n np no L : ℕ) [Fact p.Prime] (κ : Wired p n np no) (ν : ZMod p), ¬ IsSquare ν →
    ∀ (t : Form p no) (a : Form p n) (b : Form p np) (sp : Fin L → Option (Fin n) → ZMod p) (u ss : Fin L → ZMod p),
      t ≠ κ.truth a b →
      chance (fun ψ : Fin L → Form p no => ∀ l,
        let df := fun s => form ν (κ.matrix (ψ l)) s ⬝ᵥ a - sp l s
        κ.Lf (ψ l) t a b - 2 * ∑ s, weight ν s * df s * sp l s - u l = ∑ s, weight ν s * df s ^ 2 + ss l) =
        (1 / (p : ℝ)) ^ L) ∧
  (240 * 2 ^ 13 * 8380417 + 1 : ℕ).Prime ∧ ¬ IsSquare (7 : ZMod (240 * 2 ^ 13 * 8380417 + 1)) ∧
  (1 / (240 * 2 ^ 13 * 8380417 + 1 : ℝ)) ^ 5 < 2 ^ (-219.5 : ℝ)

end Glaze.Menu

end
