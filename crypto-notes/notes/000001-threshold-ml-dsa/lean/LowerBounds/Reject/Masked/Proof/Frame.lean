import LowerBounds.Reject.Masked.Proof.Defs
/-! # The model in standard units -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec discount)
open scoped ENNReal NNReal InnerProductSpace

/-- The column of a vector at the coefficient `c`. -/
def slice {κ σ : Type} (c : σ) : Euc (κ × σ) →ₗ[ℝ] Euc κ where
  toFun g := WithLp.toLp 2 fun k => g (k, c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vectors whose columns all lie in `W`. -/
def tens {κ : Type} (σ : Type) (W : Submodule ℝ (Euc κ)) : Submodule ℝ (Euc (κ × σ)) := ⨅ c : σ, W.comap (slice c)

/-- A matrix as a map of Euclidean spaces. -/
def asMap {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) : Euc β →L[ℝ] Euc α :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι]

/-- The vectors that are constant on the blocks of level `r`. -/
def Chain.flat (X : Chain T M L ι) (r : Fin (L + 1)) : Submodule ℝ (Euc (Fin T)) where
  carrier := {u | ∀ i j, X.block r i = X.block r j → u i = u j}
  add_mem' hu hv i j h := by simp [hu i j h, hv i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' c u hu i j h := by simp [hu i j h]

/-- The hidden vectors that standard values `g` give. The pads are not read. -/
def Model.hiddenOf (S : Model T R n M D) (g : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) : Fin M → Vec R n :=
  fun k rk => S.spread rk.1 * g (Sum.inl k, rk)

/-- The pieces that standard values `y` give. -/
def Model.piecesOf (S : Model T R n M D) (y : Euc (Fin T × (Fin R × Fin n))) : Fin T → Vec R n :=
  fun h rk => S.width rk.1 / √T * y (h, rk)

/-- The model and its chain in standard units. -/
def frame (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) :
    Frame ((Fin M ⊕ ι) × (Fin R × Fin n)) (Fin T × (Fin R × Fin n)) ι D T L where
  data := S.data
  B d := asMap fun p q =>
    if p.2.1 = q.2.1 then S.spread p.2.1 * √T / S.width p.2.1 * Ξ q.1 p.1 * S.chal d q.2.2 p.2.2 else 0
  acc d g y := S.acc d (S.hiddenOf g) (S.piecesOf y)
  P r := tens _ (X.fresh r)
  V r := tens _ (X.flat r)
  U J := tens _ (ℝ ∙ X.padded J)
  level := X.level
  first := X.first
  term J := asMap fun p q => if q = (Sum.inr J, p.2) then X.padded J p.1 / √(X.pad J) else 0
  cost J := 1 + 1 / X.pad J

/-- The chance of a pass is the same in standard units. -/
def PassSame : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → Euc (Fin M ⊕ ι)) (τ : ℝ), S.Ok τ → (frame S X Ξ).pass = S.pass

/-- The frame is sound, with the shares, discounts and lengths of the claim. -/
def FrameSound : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → Euc (Fin M ⊕ ι)) (τ ς j l : ℝ), S.Ok τ → X.Ok S.key → X.Shift Ξ → X.Peak Ξ ς → ς ≤ 1 → 1 ≤ j →
    0 < T ^ 2 * (value Ξ * S.base τ) → 0 < X.share Ξ 0 → (∀ r, T ^ 2 * (value Ξ * S.base τ) * τ * S.weight τ r / n ≤ l) →
    (∀ r, 2 * j * τ * S.weight τ r < n) →
    (frame S X Ξ).Sound (X.share Ξ) (fun r => discount n (j * τ * if r = 0 then ς else 1) (S.weight τ))
      (T ^ 2 * (value Ξ * S.base τ)) l j

/-- The errors against the coalitions of level 0. -/
def FrameEarly : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → Euc (Fin M ⊕ ι)) (τ ε lam : ℝ), S.Ok τ → X.Ok S.key → X.Shift Ξ → 0 < lam → X.Gap lam →
    KeyFree S X.miss X.lack ε → (frame S X Ξ).Early lam ε

/-- The geometry of the later levels. -/
def FrameShape : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → Euc (Fin M ⊕ ι)), X.Ok S.key → (∀ J, 0 < X.pad J) → X.Shift Ξ → (frame S X Ξ).LateShape

/-- The errors against all coalitions. -/
def FrameLate : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → Euc (Fin M ⊕ ι)) (τ ε : ℝ), S.Ok τ → X.Ok S.key → X.Shift Ξ → 0 < ε →
    KeyFree S X.miss X.lack ε → (frame S X Ξ).LateError ε

/-- The bound with smaller losses. Any numbers `j`, `l`, `ω`, `x₁` and `x₂` above the stated ones serve. -/
def Sharp : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → Euc (Fin M ⊕ ι)) (τ ε K κ lam ς α α' s j l ω x₁ x₂ : ℝ),
    S.Ok τ → X.Ok S.key → (∀ J, 0 < X.pad J) → X.Shift Ξ → 0 < ε → KeyFree S X.miss X.lack ε →
    0 < K → 0 < κ → 0 < lam → X.Gap lam → X.Peak Ξ ς → ς ≤ 1 → α.HolderConjugate α' → 1 < s →
    let b := T * √(value Ξ * S.base τ)
    let late := 1 - X.share Ξ 0
    let ϱ := (s + 1) / (s - 1) * late
    1 ≤ j → κ * α / 2 ≤ j → (∀ r, b ^ 2 * τ * S.weight τ r / n ≤ l) → (∀ r, 2 * j * τ * S.weight τ r < n) →
    2 * α' * l < 1 → ϱ < 1 → 1 / √(1 - α' * l) + 1 / √(1 - 2 * α' * l) - 1 ≤ exp (α' * ω) →
    √(1 / tail K) * √(2 * T * ε / lam) ≤ x₁ →
    2 * √(ε * exp κ) * exp ((s - 1) * b ^ 2 / 4) *
      √(both K ϱ * ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J)) ≤ x₂ →
    κ ≤ depth K κ * b * (discount n (j * τ * ς) (S.weight τ) ^ ((1 - late) / 2) * discount n (j * τ) (S.weight τ) ^ (late / 2)) →
    x₁ + x₂ < 1 → S.pass ≤ ENNReal.ofReal (exp (-κ + ω) / ((1 - x₁) * (1 - x₁ - x₂)))

end LowerBounds.Reject.Masked
