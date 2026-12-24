import LowerBounds.Reject.Checked.Statement
import LowerBounds.Reject.Discrete.Statement
/-! # Coins, dealt material and a partly joint nonce

The models of `LowerBounds.Reject.Gauss` and `LowerBounds.Reject.Discrete` let a test read the public data and the parties' states, and
let a pass show the responses. A proof is *key-free* if it simulates the honest party's accepted response without its
key part. Inputs are *free* if corrupt parties may pick their states, and *checked* if not. A real test may read more: coins, values dealt in advance, shares of a jointly secret
term. We call all of this the *material* `w`. Its distribution may depend on the data and not on the states. Corrupt
parties choose their states from the data alone and leave the material as drawn, which only lowers what a proof must
cover.

The parties that are corrupt against `j` see a part `i` of the material, their *sight*. It holds what they know and what a
pass shows them beside `j`'s response. The simulation is a density in the response and in `i` together. Where `i` is known in
advance it acts as an input of the simulation, and where `i` is shown on a pass it is an output.

* `Averages`: replace the test by its mean over the material. Pass rates stay, and a key-free proof stays key-free with the
  same error. So the bounds of `LowerBounds.Reject.Gauss` for free inputs and of `LowerBounds.Reject.Checked` hold, and `LowerBound` and
  `CheckedBound` state the two closed forms. The bounds for local tests under honest play need a local mean, which
  shared material can break. `Integers.Averages` is the step for free inputs in `LowerBounds.Reject.Discrete`.
* `ErrorMixes`: the one inequality behind it. To sum two densities over a coordinate does not raise their squared Hellinger
  distance, whether the coordinate is averaged or dropped.

**A partly joint nonce.** Let a jointly secret term join the nonce on some polynomials. The polynomials of the model are
then those that stay local. The material holds all that lies on the joint ones: key parts, pieces and shares of the joint
term, with any dependence among them. The sight is what the corrupt parties hold of it, with `j`'s response on the joint
polynomials. The bounds then count the shift on the local polynomials alone. This is a reading of the claims, and no
definition names a joint polynomial. A polynomial is dropped whole, however narrow its joint term is. No count at
ML-DSA-65 is stated for it, and with all polynomials joint the claims are empty.

What lies outside: material that depends on the states, such as commitments that bind inputs and openings under masks
that are not exactly uniform, and all that lies outside the two models. How short the local shift of a hard key part can be is an estimate, and enters as the premise `Wide`. -/
noncomputable section
namespace LowerBounds.Reject.Dealt
open MeasureTheory ProbabilityTheory Real Function Common
open Gauss (hell Weights level discount)
open scoped ENNReal

/-- Material of type `W`, and a test that reads the data, the states `x` of type `X` and the material. -/
structure Material (D X W : Type) [MeasurableSpace W] where
  /-- The distribution of the material under the data `d`. It does not read the states. -/
  dist : D → Measure W
  /-- The chance of a pass. -/
  test : D → X × W → ℝ

/-- What the corrupt parties see of the material. -/
structure Sight (D W I : Type) [MeasurableSpace W] [MeasurableSpace I] where
  /-- A reference measure: the distribution of what is known in advance, times Lebesgue or counting measure on what a
  pass shows. -/
  base : D → Measure I
  /-- The density of the sight against `base`. It is 1 if nothing further is shown, and negative values count as 0. -/
  dens : D → I → ℝ
  /-- The distribution of the material given the sight. -/
  rest : D → Kernel I W

section
variable {D X W I : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace I]

/-- The material has a distribution, and the test is a measurable chance. -/
def Material.Ok (m : Material D X W) : Prop :=
  ∀ d, IsProbabilityMeasure (m.dist d) ∧ Measurable (m.test d) ∧ ∀ p, 0 ≤ m.test d p ∧ m.test d p ≤ 1

/-- The test's mean over the material. -/
def Material.mean (m : Material D X W) (d : D) (x : X) : ℝ := ∫ w, m.test d (x, w) ∂m.dist d

/-- To draw the sight and then the material given the sight is to draw the material. -/
def Sight.Ok (s : Sight D W I) (m : Material D X W) : Prop :=
  ∀ d, SFinite (s.base d) ∧ Measurable (s.dens d) ∧ IsMarkovKernel (s.rest d) ∧
    ((s.base d).withDensity fun i => ENNReal.ofReal (s.dens d i)).bind (s.rest d) = m.dist d

/-- The density, against `base`, of a pass with the sight `i` when the states are `x`. -/
def Sight.passes (s : Sight D W I) (m : Material D X W) (d : D) (i : I) (x : X) : ℝ :=
  s.dens d i * ∫ w, m.test d (x, w) ∂s.rest d i

end

/-- **Summing over a coordinate does not raise the error.** For any measure `μ`, if `f` has a finite integral. -/
def ErrorMixes : Prop :=
  ∀ (I : Type) [MeasurableSpace I] (μ : Measure I) (f g : I → ℝ), Measurable f → Measurable g →
    ∫⁻ i, ENNReal.ofReal (f i) ∂μ ≠ ⊤ →
    ENNReal.ofReal (hell (∫⁻ i, ENNReal.ofReal (f i) ∂μ).toReal (∫⁻ i, ENNReal.ofReal (g i) ∂μ).toReal) ≤
      ∫⁻ i, ENNReal.ofReal (hell (f i) (g i)) ∂μ

/-! ## Real Gaussians -/

section
open Gauss
variable {T R n : ℕ} {D W I : Type} [MeasurableSpace W] [MeasurableSpace I] (M : Model T R n D)
  (m : Material D (Fin T → State R n) W) (s : Fin T → Sight D W I)

/-- The chance of a pass when party `i` plays `B i`. States and material are drawn independently. -/
def pass (B : Fin T → Strategy R n D) : ℝ≥0∞ :=
  mean M.data fun d => ∫⁻ p, ENNReal.ofReal (m.test d p) ∂(M.playDist B d).prod (m.dist d)

/-- The error of a simulation `G` of party `j`'s accepted response together with the sight. It is `Model.simError` with one
more integral. The simulation reads the data and the states in `x`, and not `j`'s key part `u`. -/
def simError (j : Fin T) (B : Fin T → Strategy R n D) (G : D → I × (Fin T → State R n) × Vec R n → ℝ) : ℝ≥0∞ :=
  mean M.data fun d => ∫⁻ x, ∫⁻ u, ∫⁻ z, ∫⁻ i, ENNReal.ofReal (hell
    (M.pieceDensity j (z - M.mul d u) * (s j).passes m d i (update x j (u, z - M.mul d u))) (G d (i, x, z)))
    ∂(s j).base d ∂volume ∂M.keyDist j ∂M.playDist B d

/-- A key-free proof with error `ε` for each accepted response, under free inputs. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ (j : Fin T) (B : Fin T → Strategy R n D), (∀ i, M.Allowed i (B i)) → B j = honest →
    ∃ G, (∀ d, Measurable (G d)) ∧
      simError M m s j B G ≤ ENNReal.ofReal ε * max (pass M m fun _ => honest) (pass M m B)

/-- The same under checked inputs. -/
def KeyFreeChecked (ε : ℝ) : Prop :=
  ∀ j : Fin T, ∃ G, (∀ d, Measurable (G d)) ∧
    simError M m s j (fun _ => honest) G ≤ ENNReal.ofReal ε * pass M m fun _ => honest

/-- The material and the sights are well formed, and the test of `M` is the mean of the true test. -/
def Ok : Prop := m.Ok ∧ (∀ j, (s j).Ok m) ∧ M.acc = m.mean

end

/-- **Material averages into the test.** -/
def Averages : Prop :=
  ∀ (T R n : ℕ) (D W I : Type) [MeasurableSpace W] [MeasurableSpace I] (M : Gauss.Model T R n D)
    (m : Material D (Fin T → Gauss.State R n) W) (s : Fin T → Sight D W I) (ε : ℝ), Ok M m s →
    M.TestOk ∧ (∀ B, pass M m B = M.pass B) ∧ (KeyFree M m s ε → M.KeyFree ε) ∧
      (KeyFreeChecked M m s ε → M.KeyFreeChecked ε)

/-- **The bound for free inputs holds with material**, in the form of `Gauss.LowerBound`. -/
def LowerBound : Prop :=
  ∀ (T R n : ℕ) (D W I : Type) [MeasurableSpace W] [MeasurableSpace I] (M : Gauss.Model T R n D)
    (m : Material D (Fin T → Gauss.State R n) W) (s : Fin T → Sight D W I) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    Ok M m s → M.PiecesOk → 0 < τ → M.ChallengesOk τ → Weights n τ w → M.Wide τ w b₀ → 0 < ε → KeyFree M m s ε →
    0 < K → Gauss.gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    (pass M m fun _ => Gauss.honest) ≤ ENNReal.ofReal ((exp (-κ) / (1 - Gauss.gain ε K) ^ 2) ^ T)

/-- **The bound for checked inputs holds with material**, in the form of `Checked.LowerBound`. -/
def CheckedBound : Prop :=
  ∀ (T R n : ℕ) (D W I : Type) [MeasurableSpace W] [MeasurableSpace I] (M : Gauss.Model T R n D)
    (m : Material D (Fin T → Gauss.State R n) W) (s : Fin T → Sight D W I) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ) (k : ℕ),
    Ok M m s → M.PiecesOk → 0 < τ → M.ChallengesOk τ → 2 ≤ k → Weights (n * T) (k * τ) w → M.Wide τ w b₀ → 0 < ε →
    KeyFreeChecked M m s ε → 0 < K → Gauss.gain (T * ε) K < 1 → 0 ≤ κ → κ ≤ 2 * k →
    κ ≤ Checked.depth k K * √(discount (n * T) (k * τ) w) * T * b₀ →
    (pass M m fun _ => Gauss.honest) ≤ ENNReal.ofReal (exp (-κ) / (1 - Gauss.gain (T * ε) K) ^ 2)

/-! ## The integers -/

namespace Integers
section
open Discrete
variable {T R n : ℕ} {D W I : Type} [MeasurableSpace W] [MeasurableSpace I] (M : Model T R n D)
  (m : Material D (Fin T → State R n) W) (s : Fin T → Sight D W I)

/-- The chance of a pass when party `i` plays `B i`. -/
def pass (B : Fin T → Strategy R n D) : ℝ≥0∞ :=
  mean M.data fun d => ∫⁻ p, ENNReal.ofReal (m.test d p) ∂(M.playDist B d).prod (m.dist d)

/-- The error of a simulation `G` of party `j`'s accepted response together with the sight. -/
def simError (j : Fin T) (B : Fin T → Strategy R n D) (G : D → (Fin T → State R n) → Vec R n → I → ℝ) : ℝ≥0∞ :=
  mean M.data fun d => ∫⁻ x, ∫⁻ u, ∑' z, ∫⁻ i, ENNReal.ofReal (hell
    ((gaussVec n (M.piece j)).real {z - M.mul d u} * (s j).passes m d i (update x j (u, z - M.mul d u))) (G d x z i))
    ∂(s j).base d ∂M.keyDist j ∂M.playDist B d

/-- A key-free proof with error `ε` for each accepted response, under free inputs. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ (j : Fin T) (B : Fin T → Strategy R n D), (∀ i, M.Allowed i (B i)) → B j = honest →
    ∃ G, (∀ d x z, Measurable (G d x z)) ∧
      simError M m s j B G ≤ ENNReal.ofReal ε * max (pass M m fun _ => honest) (pass M m B)

end

/-- **Material averages into the test, on the integers.** So `Discrete.LowerBound` and `Discrete.TiltBound` hold. -/
def Averages : Prop :=
  ∀ (T R n : ℕ) (D W I : Type) [MeasurableSpace W] [MeasurableSpace I] (M : Discrete.Model T R n D)
    (m : Material D (Fin T → Discrete.State R n) W) (s : Fin T → Sight D W I) (ε : ℝ),
    m.Ok → (∀ j, (s j).Ok m) → M.acc = m.mean →
    M.TestOk ∧ (∀ B, pass M m B = M.pass B) ∧ (KeyFree M m s ε → M.KeyFree ε)

end Integers
end LowerBounds.Reject.Dealt
