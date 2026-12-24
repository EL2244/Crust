import MomentMatching.Statement
/-! A degenerate instance: two honest signers, the zero key, a trivial group and the rule that always accepts. It shows
only that the premises of the masked-sum claim can hold together. No instance at the sizes of a real table is
proved. -/
noncomputable section
namespace MomentMatching.Witness
open MomentMatching

/-- The rule that always accepts. -/
def ruleOne : Rule := ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
/-- Its envelopes, for exact scores. -/
def envOne : Env ruleOne.ψ 0 :=
  ⟨fun _ => 1, fun _ => 1, measurable_const, measurable_const, fun _ _ _ => ⟨le_rfl, le_rfl⟩,
    fun _ => ⟨zero_le_one, le_rfl⟩⟩
/-- The map onto the trivial group. -/
def Ab0 : (Unit → ℤ) →+ Unit := 0
/-- Tail bounds `e^(By)` and cut points `y_n = n + 1`. -/
def XT : XiData :=
  ⟨fun _ y => ENNReal.ofReal (Real.exp (1 / 100 * y)), fun y => ENNReal.ofReal (Real.exp (1 / 100 * y)),
    fun n => (n : ℝ) + 1⟩
/-- Widths, shares and scores of the instance. -/
def σT : Unit → ℝ := fun _ => 4
def xT : Fin 2 → Unit → ℝ := 0
def θT : Fin 2 → (Unit → ℤ) → ℝ → ℝ := fun i r ξ =>
  score σT (cR (0 : Matrix Unit Unit ℤ) (xT i)) (1 / 100) (fun k => (r k : ℝ)) ξ

/-- The premises of `MaskedSum` that are not plain inequalities on numbers, at `h = 2`, `B = 1/100`, `ϖ = 3/4`, `ε = 1/100`. -/
def ToyPremises : Prop :=
  Function.Surjective Ab0 ∧ Good Ab0 (fun _ : Unit => (3 / 4 : ℝ) / √2 * 4) (1 / 100) ∧
    0 < pr ruleOne.ψ ∧ D0 (1 / 100) ruleOne envOne ≤ 0.4 ∧
    Lsum 2 (1 / 100) ruleOne + LD 2 (1 / 100) ruleOne envOne / 2 ≤ 1 ∧ XiOK 2 (1 / 100) ruleOne envOne XT ∧
    ∀ i, NearS σT (cR (0 : Matrix Unit Unit ℤ) (xT i)) (1 / 100) 0 (θT i)

/-- The two unit vectors of the plane. -/
def eb : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1

/-- The bound on the length of shares is attained by two orthogonal unit shares, with `f = 1`: both sides equal 2. -/
def ShareLengthTight : Prop :=
  let s := ∑ i, eb i
  let r : Finset (Fin 2) → ℝ := fun C => Metric.infDist s (Submodule.span ℝ (eb '' (C : Set (Fin 2))))
  let rbar := (∑ C ∈ Finset.powersetCard 1 Finset.univ, r C) / ((2 : ℕ).choose 1 : ℝ)
  rbar ^ 2 / (2 : ℕ) * (1 + √((((2 : ℕ) : ℝ) - 1) * (1 : ℕ) / (((2 : ℕ) : ℝ) - (1 : ℕ)))) ^ 2 = ∑ i, ‖eb i‖ ^ 2

end MomentMatching.Witness
