import LowerBounds.Reject.Statement
/-! # An error and the verifier's check, together

The claims of `LowerBounds.Reject.Statement` treat an error (`FreeInputs`) and the verifier's check (`BoxExact`,
`BoxAnyWidths`) apart. Here both act at once, under the premise of `FreeInputs`: the proof is key-free with error `ε`
for each accepted response, whatever the other parties feed the test (`Game.KeyFreeWithin`).

The bound for one party is weighted by the response: a test that keeps each state with chance at most `M z`, where `z`
is the response that the state shows, keeps at most `Σ_z w z · M z`, plus `λ` times the error. Corrupt parties then feed,
one after another, the states that make a pass likeliest for each response, and the check is applied to the responses
at the end. The pass rate, less the share `2 ε Σ_j λ_j` of it, is at most the mass of the product of the weights on the
accepted responses.

For boxes the weight is uniform on the box that lies `b` inside, where the shift of a coefficient reaches `b` and `-b`
for key parts of mass at least `π`, and `λ = 1 + 1/π`. The mass `π` falls fast with `b`: for the stock key it is about
`2^-26`, `2^-56` and `2^-155` at `b = 98`, `142` and `196`. So an error of `2^-63` allows `b` near 140, and the largest shift
needs an error far below `2^-155`.

**The class** is that of `LowerBounds.Reject.Statement` with free inputs. The data are independent of the states, so they
hold neither the commitment nor the public key, and the challenge does not depend on the nonce. The box claims test
`z` alone. The error `l1Error` is an `L¹` distance, twice the statistical distance. -/
noncomputable section
namespace LowerBounds.Reject.Check
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z D : Type} {T : ℕ}

/-- A bound for one party, weighted by the response. If a test keeps each possible state with chance at most
`M z`, where `z` is the response that the state shows, it keeps at most `Σ_z w z · M z` of the mass, plus `λ` times the
error of its simulation. With `M` constant this is `OneParty` with `ρ = Σ_z w z`. -/
def Weighted (A : Party U R Z) (E : ErrorMeasure U Z) (w : Z → ℝ≥0∞) (lam : ℝ≥0∞) : Prop :=
  ∀ (ψ : U × R → ℝ≥0∞) (M : Z → ℝ≥0∞), (∀ x ∈ A.state.support, ψ x ≤ M (A.resp x.1 x.2)) →
    mean A.state ψ ≤ ∑' z, w z * M z + lam * E.err (A.shown ψ)

/-- **The weighted bound in `L¹` distance.** If at each response `z` the key parts that give `z` a chance of at most
`w z` have mass at least `π`, the party obeys the weighted bound with weights `w` and `λ = 1 + 1/π`. -/
def WeightedQuantile : Prop :=
  ∀ (U R Z : Type) (A : Party U R Z) (E : ErrorMeasure U Z), E.err = l1Error A.key →
    ∀ (w : Z → ℝ≥0∞) (π : ℝ≥0∞), π ≠ 0 → (∀ z, π ≤ mean A.key fun u => if A.shown 1 u z ≤ w z then 1 else 0) →
      Weighted A E w (1 + π⁻¹)

/-- The mass on `V` of the product of the weights. -/
def ceilingOf (w : Fin T → Z → ℝ≥0∞) (V : Set (Fin T → Z)) : ℝ≥0∞ :=
  ∑' z : Fin T → Z, if z ∈ V then ∏ j, w j (z j) else 0

/-- **An error and a check together.** Let party `j` obey the weighted bound `(w_j, λ_j)` under each value of the data,
with weights that do not read the data and have mass at most 1. Let every pass show responses in `V d`, whatever
possible states the parties hold, and let the proof be key-free with error `ε` under free inputs. Then the honest pass
rate `p` has `p (1 - 2 ε Σ_j λ_j)` at most the mean over the data of the mass on `V d` of the product of the weights. -/
def ErrorAndCheck : Prop :=
  ∀ (D U R Z : Type) (T : ℕ) (g : Game D U R Z T) (E : D → Fin T → ErrorMeasure U Z) (w : Fin T → Z → ℝ≥0∞)
    (lam : Fin T → ℝ≥0∞) (V : D → Set (Fin T → Z)) (ε : ℝ≥0∞),
    (∀ d j, Weighted (g.party d j) (E d j) (w j) (lam j)) → (∀ j, ∑' z, w j z ≤ 1) →
    (∀ d, Lands (g.party d) (g.acc d) (V d)) → g.KeyFreeWithin E ε →
    g.pass * (1 - 2 * ε * ∑ j, lam j) ≤ mean g.chal fun d => ceilingOf w (V d)

/-! ## Boxes -/

/-- One coefficient of the exact formula at any shifts: the chance that `T` independent values, value `j` uniform on
`[-a_j + 1, a_j]`, each lie `b_j` inside their intervals, and that their sum passes the verifier's bound. At
`b_j = 49 η_j` this is `boxFactor`. -/
def boxFactorAt (a b : Fin T → ℕ) : ℝ≥0∞ :=
  ∑' v : Fin T → ℤ, if (∀ j, -(a j : ℤ) + 1 + b j ≤ v j ∧ v j ≤ a j - b j) ∧ |∑ j, v j| < 524092
    then ∏ j, ((2 * a j : ℕ) : ℝ≥0∞)⁻¹ else 0

/-- The shift of each coefficient reaches `b`, and `-b`, for key parts of mass at least `π`. -/
def Reaches (c : Fin 256 → ℤ) (κ : PMF (Vec 5 ℤ)) (b : ℕ) (π : ℝ≥0∞) : Prop :=
  ∀ i, π ≤ mean κ (fun s => if (b : ℤ) ≤ scale c s i then 1 else 0) ∧
    π ≤ mean κ fun s => if scale c s i ≤ -(b : ℤ) then 1 else 0

/-- A game of boxes with an error and the verifier's check. Under each value of the data there is a challenge `c`, and
party `j` draws its nonce piece from a box of half-width `a_j` and a key part whose shift reaches `b_j` and `-b_j` with
mass at least `π`. Every pass verifies, whatever possible states the parties hold. The proof is key-free under free
inputs, with error `ε` in `L¹` distance for each accepted response. -/
def Boxes (g : Game D (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) T) (a b : Fin T → ℕ) (π ε : ℝ≥0∞) : Prop :=
  π ≠ 0 ∧ (∀ j, 1 ≤ a j ∧ b j ≤ a j) ∧
  (∀ d j, ∃ c κ, g.party d j = boxParty c κ (a j) ∧ Reaches c κ (b j) π) ∧
  (∀ d, Lands (g.party d) (g.acc d) Verifies) ∧
  ∃ E : D → Fin T → ErrorMeasure (Vec 5 ℤ) (Vec 5 ℤ), (∀ d j, (E d j).err = l1Error (g.party d j).key) ∧
    g.KeyFreeWithin E ε

/-- **Boxes with an error and the verifier's check.** The pass rate `p` has `p (1 - 2 ε T (1 + 1/π))` at most the exact
formula at the shifts `b_j`. -/
def BoxErrorAndCheck : Prop :=
  ∀ (D : Type) (T : ℕ) (g : Game D (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) T) (a b : Fin T → ℕ) (π ε : ℝ≥0∞),
    Boxes g a b π ε → g.pass * (1 - 2 * ε * T * (1 + π⁻¹)) ≤ boxFactorAt a b ^ 1280

/-- At the largest shift the new factor is the old one. -/
def BoxFactorAtLargest : Prop := ∀ (T : ℕ) (a η : Fin T → ℕ), boxFactor a η = boxFactorAt a fun j => 49 * η j

/-- **Boxes of any widths, in closed form.** Let the shifts be at least `b₀ ≤ 196` and let `T ≤ 1000`. For any
half-widths, `p (1 - 2 ε T (1 + 1/π))` is at most `exp(-min(b₀ T^1.5 / 784, 17.5))`. The exponent is `0.18 T^1.5` at
`b₀ = 142`, against `0.25 T^1.5` in `BoxAnyWidths` at size 4. -/
def BoxErrorAnyWidths : Prop :=
  ∀ (D : Type) (T : ℕ) (g : Game D (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) T) (a b : Fin T → ℕ) (b₀ : ℕ) (π ε : ℝ≥0∞),
    Boxes g a b π ε → T ≤ 1000 → b₀ ≤ 196 → (∀ j, b₀ ≤ b j) →
    g.pass * (1 - 2 * ε * T * (1 + π⁻¹)) ≤ ENNReal.ofReal (Real.exp (-min (b₀ * T * √T / 784) (35 / 2)))

end LowerBounds.Reject.Check
