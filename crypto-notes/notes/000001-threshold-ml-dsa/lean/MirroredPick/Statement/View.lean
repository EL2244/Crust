import MirroredPick.Statement.Mirror
/-! # The mirrored pick: how the parts join

The claims on the mirror read verdicts from masks, and those on tests take the top parts of masks as given. This file joins
them for form A, in which the point turns with the sign.

* `Masks`: the mask that a kit builds from a fresh sign, bits and the first part of one honest low input is the uniform one
  of the file `Residue`, whatever sign the kit holds, and the drawn part of the point (bits and one honest low input) is uniform on
  the line.
* `TopParts`: off the opening `P - 1` the top parts of opening and mask have `n` bits, so `Tests` applies to them.
* `Simulated`: in the game after the hop of `Residue`, what the steps show beside the openings `v_i` is drawn from the path alone. With
  `Order` it is drawn from the outcome alone, off Cross and Wrap.

**Model.** That of the files on the mirror and on tests. The run follows the true verdicts, which the public count gives
unless a test is zero. The link opens also where a real run ends before it.

**Left out.** What those files leave out. No claim holds the openings of the weights, a cover or a false report. -/
noncomputable section
namespace MirroredPick
open Classical Finset Common

namespace Row
variable (r : Row)
/-- The mask of a step whose kit holds `σ'`, without the other low inputs: the top bit `(1 + η σ')/2`, then `n - 1` bits `b`, then
`l` bits and the first part of the honest low input. The result also holds `η` and `b`. -/
def mask (σ' : ℤˣ) : PMF (ℤ × ℤˣ × ℤ) := do
  let η ← unif ℤˣ
  let b ← interval 0 (2 ^ (r.n - 1) - 1)
  let low ← interval 0 (2 ^ r.l - 1)
  let first ← interval 0 (r.U / 2 ^ r.l - 1)
  pure (r.U * (2 ^ (r.n - 1) * ((1 + η * σ') / 2) + b) + (r.U / 2 ^ r.l : ℕ) * low + first, η, b)
/-- The drawn part `y` of the point: `U/2^l` times the bits that fill `RΛ`, plus the honest low input. -/
def fill : PMF ℤ := do
  let bits ← interval 0 (2 ^ (r.n + r.l) / r.ϰ - 1)
  let low ← interval 0 (r.U / 2 ^ r.l - 1)
  pure ((r.U / 2 ^ r.l : ℕ) * bits + low)
end Row

/-- **Masks.** The mask is uniform on `0, …, P - 2`, and `η` and `b` are the values that `tests` reads back from it. The drawn part
of the point is uniform on the line. -/
def Masks : Prop := ∀ r : Row, r.Ok →
  (∀ σ', r.mask σ' = (interval 0 (P - 2)).map fun ρ : ℤ =>
    (ρ, if ρ / r.U / 2 ^ (r.n - 1) = 1 then σ' else -σ', ρ / r.U % 2 ^ (r.n - 1))) ∧
  r.fill = interval 0 (r.line - 1)

/-- **Top parts.** For an opening other than `P - 1` and a value `a` that the game can draw, `v_hi` and `ρ_hi` lie under `2^n`. -/
def TopParts : Prop := ∀ (r : Row) (κ : Kit), r.Ok → κ.v ≠ -1 → ∀ d, ∀ a ∈ (κ.second r d).support,
  κ.v.val / r.U < 2 ^ r.n ∧ (κ.v - κ.masked r d - a).val / r.U < 2 ^ r.n

/-- The tests in the front, `σ σ'`, `σ - r` and the tests in the search. -/
abbrev View : Type := List (List (ZMod P)) × ℤˣ × ZMod P × List (List (ZMod P))

namespace Nonce
variable (ν : Nonce)
/-- The top part `v_hi` of the opening at boundary `i`. -/
def top (i : ℕ) : ℕ := (ν.kit i).v.val / ν.U
/-- What the steps on a path show, for the top parts `ρ i` of their masks. The first `b₁` steps lie in the front. -/
def view (path : List (ℕ × Bool)) (ρ : ℕ → ℕ) (σ : ℤˣ) : PMF View :=
  let at' : Fin (path.take ν.b₁).length ⊕ Fin (path.drop ν.b₁).length → ℕ :=
    Sum.elim (fun i => ((path.take ν.b₁).get i).1) fun i => ((path.drop ν.b₁).get i).1
  (shown ν.n (ν.top ∘ at') (ρ ∘ at') σ).map fun z => (List.ofFn z.1, z.2.1, z.2.2.1, List.ofFn z.2.2.2)
/-- The game with its tests. It returns the point, the run and what the steps on its path show. -/
def whole : PMF (ℤ × Run × View) := do
  let σ ← unif ℤˣ
  let y ← interval 0 (ν.line - 1)
  let d (i : ℕ) : ℤ := σ * (ν.point σ y - ν.S i)
  let a ← each (ν.K + 1) fun i => (ν.kit i).second ν.toRow (d i)
  let ρ (i : ℕ) : ℕ := ((ν.kit i).v - (ν.kit i).masked ν.toRow (d i) - a (Fin.ofNat _ i)).val / ν.U
  let run := search ν.b₁ ν.bs fun i => decide (Above ν.n (ν.top i) (ρ i) σ)
  let w ← ν.view run.2 ρ σ
  pure (ν.point σ y, run, w)
/-- The simulator reads the path and the openings. It takes the sign 1 and, for each step, a mask that gives its verdict. -/
def simulate (path : List (ℕ × Bool)) : PMF View :=
  ν.view path (fun i => if (i, true) ∈ path then ν.top i else (ν.top i + 2 ^ (ν.n - 1)) % 2 ^ ν.n) 1
end Nonce

/-- **The view.** If no opening is `P - 1`, the game with its tests is the game of `Masses` and `Order`, followed by the
simulator on its path. -/
def Simulated : Prop := ∀ ν : Nonce, ν.Ok → (∀ i, (ν.kit i).v ≠ -1) →
  ν.whole = ν.game.bind fun z => (ν.simulate z.2.2).map fun w => (z.1, z.2, w)

end MirroredPick
