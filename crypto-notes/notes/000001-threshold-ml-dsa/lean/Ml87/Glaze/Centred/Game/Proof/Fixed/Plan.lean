import Ml87.Glaze.Centred.Game.Statement.Fixed
import Ml87.Glaze.Common.Ladder.Proof.InterleaveSpec
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Plan` at the constants of ML-DSA-87.
/-! # Samplers in fixed point: the parts of the proof -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory ProbabilityTheory Function Classical JointTest Real
open Finset hiding image
open scoped Matrix ENNReal
variable {ρ : Row} {R : Rotation}

/-! ## The game over independent units, one for each party and attempt -/
/-- The number of the row, and the rest. -/
abbrev Rest := ℕ × Pair
/-- Draws under one matrix, which may read the row, the rest and `κ` at each step. -/
structure Kit (R : Rotation) where
  (F L : Type)
  listed : Rest → (Fin 128 → ℤ) → PMF (Entry × F)
  committed : Rest → (Fin 128 → ℤ) → Entry × F → Twist R → PMF ((ℤ × L) × Pair)
  scored : Rest → (Fin 128 → ℤ) → L → Chal → PMF ℤ
def kit {Δ : Dealer ρ} (D : Draws Δ R) (A : Mat) : Kit R :=
  ⟨D.Fixed, D.Latent, fun x => D.listed x.1, fun x _ => D.committed x.1 A x.2, fun x => D.scored x.1 x.2⟩
def Kit.shows (K : Kit R) (x : Rest) (κ : Fin 128 → ℤ) (w : Entry → Twist R) (c : Entry → ℤ × Pair → Option Chal) :
    PMF (Entry × (ℤ × Pair) × ℤ) := do
  let p ← K.listed x κ; let d ← K.committed x κ p (w p.1)
  pure (p.1, (d.1.1, d.2), ← (c p.1 (d.1.1, d.2)).elim (pure 0) (K.scored x p.1.κ d.1.2))
inductive Use (R : Rotation) | list (x : Rest) (κ : Fin 128 → ℤ) | commit (w : Twist R) | score (c : Chal)
abbrev Use.Ans : Use R → Type | list .. => Option Entry | commit _ => Option (ℤ × Pair) | score _ => Option ℤ
inductive St (F L : Type) | fresh | listed (x : Rest) (κ : Fin 128 → ℤ) (p : Entry × F) | drawn (x : Rest) (κ : Fin 128 → ℤ) (l : L) | done
/-- One unit: the entry, then radius and nonce, then the score, each at most once. -/
def Kit.unit (Δ : Dealer ρ) (K : Kit R) : (y : Use R) → St K.F K.L → PMF (y.Ans × St K.F K.L)
  | .list x κ, .fresh => if (Δ.Uses x.1 ∧ (Δ.row x.1).Passes x.2 κ) then (K.listed x κ).map fun p => (some p.1, .listed x κ p) else .pure (none, .fresh)
  | .list .., s => .pure (none, s)
  | .commit w, .listed x κ p => (K.committed x κ p w).map fun d => (some (d.1.1, d.2), .drawn x p.1.κ d.1.2)
  | .commit _, s => .pure (none, s)
  | .score c, .drawn x κ l => if Fit c then (K.scored x κ l c).map fun n => (some n, .done) else .pure (none, .drawn x κ l)
  | .score _, s => .pure (none, s)
abbrev Over (ι : Type) (R : Rotation) := Prog (Σ _ : ι, Use R) fun y => y.2.Ans
/-- The chance that a program over fresh units returns a true proposition. -/
def Kit.odds {ι : Type} (Δ : Dealer ρ) (K : Kit R) (p : Over ι R Prop) : ℝ≥0∞ :=
  (lawWith (Ladder.joint (Q := fun _ : ι => Use R) (σ := fun _ => St K.F K.L) (R := fun _ => Use.Ans) fun _ => K.unit Δ) p
    fun _ => .fresh).toOuterMeasure {y | y.1}
def starts {ι : Type} (y : Σ _ : ι, Use R) : Bool := y.2 matches .list ..
/-- Party, pool and attempt. -/
abbrev Slot (Γ : Setting) := Party Γ.ρ × B32 × Fin (2 ^ 16)
/-- All games with other draws are one program over units. -/
def Factors : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ), Γ.Δ.Sound n.R →
  ∃ env : Adversary (scheme₃ Γ) (Forgery (types Γ)) → Rho × Mat → Over (Slot Γ) Γ.R Prop,
    (∀ A a, Law.Calls starts (env A a) (n.Qa * honest C)) ∧ ∀ (D : Draws Γ.Δ Γ.R) A,
      D.advantage C n Qr A = (mean (Common.unif (Rho × Mat)) fun a => (kit D a.2).odds Γ.Δ (env (D.recast A) a)).toReal
/-- The bound for one unit gives the bound for all units that start. -/
def Composes : Prop := ∀ (ι : Type) [Fintype ι] (ρ : Row) (Δ : Dealer ρ) (R : Rotation) (K E : Kit R) listed committed (ε a d : ℝ) (N : ℕ)
  (p : Over ι R Prop), 0 ≤ ε → 1 < a → 0 ≤ d → Law.Calls starts p N →
  (∀ x κ, (Δ.Uses x.1 ∧ (Δ.row x.1).Passes x.2 κ) → ∃ ε₁ ε₂, ε₁ + ε₂ ≤ ε ∧ statDist (K.listed x κ) (listed x κ) ≤ ε₁ ∧
    (∀ q w, statDist (K.committed x κ q w) (committed x κ q w) ≤ ε₂) ∧ ∀ w c, (∀ e y, ∀ c' ∈ c e y, Fit c') →
      renyi a (Kit.shows { K with listed, committed } x κ w c) (E.shows x κ w c) ≤ .ofReal (exp ((a - 1) * d))) →
  (K.odds Δ p).toReal ≤ N * ε + exp (N * d) * (E.odds Δ p).toReal ^ (1 - 1 / a)

/-! ## One attempt -/
/-- Behind each value of `law` lies a real draw, and the mixture of these draws has at most the density `f` against `μ`. -/
def Behind {S X : Type} [MeasurableSpace X] (law : PMF S) (behind : S → Measure X) (μ : Measure X) (f : X → ℝ≥0∞) : Prop :=
  (∀ s, IsProbabilityMeasure (behind s)) ∧ Measurable f ∧ ∀ t, MeasurableSet t → mean law (fun s => behind s t) ≤ ∫⁻ x in t, f x ∂μ
/-- The chain rule through a real draw. -/
def Chains : Prop := ∀ (S X β : Type) [MeasurableSpace X] [Inhabited β] [Countable β] (a : ℝ) (law : PMF S) behind (μ : Measure X)
  [IsProbabilityMeasure μ] f (k' : S → PMF β) (k : X → PMF β) (m : X → ℝ≥0∞), 1 < a → Behind law behind μ f →
  (∀ b, Measurable fun x => k x b) → Measurable m → (∀ s ∈ law.support, ∀ᵐ x ∂(behind s), renyi a (k' s) (k x) ≤ m x) →
  renyi a (law.bind k') (mix μ k) ≤ ∫⁻ x, f x ^ a * m x ∂μ
/-- A word is the cell of a normal value. -/
def NormalCells : Prop := ∃ W : ℝ → Word 192, Measurable W ∧ (∀ x, gaussianReal 0 1 (W ⁻¹' {x}) = 2⁻¹ ^ 192) ∧
  ∀ z, ((W z).Kept → |normalAt (W z) - z| ≤ 2⁻¹ ^ 98 ∧ |z| ≤ 11.3) ∧ (|z| ≤ 11.2 → (W z).Kept)
def ShortRare : Prop := stdGaussian (Vec 257) {z | ‖z‖ < 6.0001} ≤ .ofReal (2 ^ (-209.5 : ℝ))
/-- Some point of the sphere lies at least `1/8` inside the cube around `a`. -/
def Deep (a : Fin 257 → ℤ) : Prop := ∃ p : Vec 257, ‖p‖ = 1 ∧ ∀ t, |2 ^ 12 * p t - a t| ≤ 3 / 8
def DeepRare : Prop := sphereLaw 257 {u | ∃ a, ¬ Deep a ∧ ∀ t, |2 ^ 12 * u t - a t| ≤ 1 / 2 + 2⁻¹ ^ 60} ≤ 2⁻¹ ^ 212
/-- Two sets that an injection maps into each other are in bijection by the map on one part and its inverse on the other. -/
def Swaps : Prop := ∀ (X : Type) [MeasurableSpace X] (T : X ≃ᵐ X) (A C : Set X), MeasurableSet A → MeasurableSet C →
  T '' A ⊆ C → T '' C ⊆ A → ∃ A₁ C₂, MeasurableSet A₁ ∧ MeasurableSet C₂ ∧ A = A₁ ∪ T '' C₂ ∧ Disjoint A₁ (T '' C₂) ∧
    C = T '' A₁ ∪ C₂ ∧ Disjoint (T '' A₁) C₂
/-- A measure within `1 ± η` of `μ` has a density whose moment is of second order in `η`. -/
def Second : Prop := ∀ (X : Type) [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] (η : X → ℝ) (p : ℝ), Measurable η →
  (∀ x, 0 ≤ η x ∧ η x ≤ 2⁻¹ ^ 30) → 0 ≤ p → ν Set.univ ≤ .ofReal (1 + p) →
  (∀ t, MeasurableSet t → ∫⁻ x in t, .ofReal (1 - η x) ∂μ ≤ ν t ∧ ν t ≤ ∫⁻ x in t, .ofReal (1 + η x) ∂μ) →
  ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ .ofReal (1 + η x)) ∧ (∀ t, MeasurableSet t → ν t = ∫⁻ x in t, f x ∂μ) ∧
    ∫⁻ x, f x ^ (16384 : ℝ) ∂μ ≤ .ofReal (exp (16383 * (1.001 * (8192 * ∫ x, η x ^ 2 ∂μ + p))))
def words : PMF (Fin 257 → Word 192) := each 257 fun _ => normalWord
/-- A unit vector behind the words of the direction, with the same rounding. -/
def DirectionPart : Prop := ∀ dir : (Fin 257 → Word 192) → Vec 257, (∀ z, Long z → ‖dir z - directionAt z‖ ≤ 2⁻¹ ^ 75) →
  ∃ (good : (Fin 257 → Word 192) → Prop) (behind : _ → Measure (Vec 257)) (f : Vec 257 → ℝ≥0∞),
    words.toOuterMeasure {z | ¬ good z} ≤ .ofReal (2 ^ (-209.2 : ℝ)) ∧ Behind (given words good) behind (sphereLaw 257) f ∧
    ∫⁻ u, f u ^ (16384 : ℝ) ∂sphereLaw 257 ≤ .ofReal (exp (16383 * 2 ^ (-86.7 : ℝ))) ∧ ∀ z ∈ words.support, good z → Long z ∧
      ∀ᵐ u ∂(behind z), ‖u‖ = 1 ∧ (∀ t, round (2 ^ 12 * u t) = round (2 ^ 12 * dir z t)) ∧ ‖u - directionAt z‖ ≤ 2 ^ (-67.5 : ℝ)
/-- The ends of the shells keep away from the points at which the rounding of the radius steps. -/
def EndsApart : Prop := ∀ s ≤ 63, ∀ k : ℤ, 2⁻¹ ^ 8 ≤ |2 ^ 10 * endAt s - (k + 1 / 2)|
/-- A radius behind the word, with the same rounding. -/
def RadiusPart : Prop := ∀ s < 63, within s (Set.Icc 12 21)ᶜ ≤ 2⁻¹ ^ 20 ∧
  ∀ rad : Word 128 → ℝ, (∀ u, |rad u - radiusAt s u| ≤ 2⁻¹ ^ 64) → ∃ (behind : _ → Measure ℝ) (f : ℝ → ℝ≥0∞),
    Behind (Common.unif (Word 128)) behind (within s) f ∧ (∀ r, f r ^ (16384 : ℝ) ≤ 2) ∧
    ∫⁻ r, f r ^ (16384 : ℝ) ∂within s ≤ .ofReal (exp (16383 * 2 ^ (-86.5 : ℝ))) ∧ ∀ u, ∀ᵐ r ∂(behind u), 0 ≤ r ∧ r ≤ 23.6 ∧
      round (2 ^ 10 * r) = round (2 ^ 10 * rad u) ∧ |r - radiusAt s u| ≤ if r ∈ Set.Icc 12 21 then 1.01 * 2⁻¹ ^ 64 else 2⁻¹ ^ 57
def ScorePart : Prop := ∀ (θ θ' η : ℝ) (sum : Word 192 → ℝ), |θ' - θ| ≤ η → η ≤ 2⁻¹ ^ 58 →
  (∀ v : Word 192, v.Kept → ∃ z, |z - normalAt v| ≤ 2⁻¹ ^ 78 ∧ |sum v - (θ' + 2⁻¹ ^ 14 * z - 2⁻¹ ^ 29) / unit| ≤ 2⁻¹ ^ 56) →
  renyi 16384 ((fun v => round (sum v)) <$> normalWord) (dithered θ) ≤ .ofReal (exp (16383 * (1.01 * 2 ^ 42 * η ^ 2 + 2 ^ (-88.5 : ℝ))))
/-- What the key check gives the nonce and the score. -/
def KeyPart : Prop := ∀ ρ ∈ rows, ∀ x κ, ρ.Passes x κ → let K := ρ.checked x κ
  (∀ v, ∑ i, ((K.party 0).lift *ᵥ v) i ^ 2 ≤ 46958 ^ 2 * ∑ t, v t ^ 2) ∧
  (∀ c, Fit c → ‖(K.party fun k => c k).key‖ ≤ 0.129) ∧
  ∀ A M, Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A → ρ.Fills x κ M →
    Shapes (images A) (K.party 0) ρ.devs M ∧ (noise (K.party 0)).PosDef
def RegularRare : Prop := ∀ ρ ∈ rows, ∀ x, (gaussVec ρ.devs).toOuterMeasure {n | ¬ ρ.Regular x n} ≤ 2⁻¹ ^ 230
/-- The exact nonce and score at the latent `g`. -/
def exactAt (ρ : Row) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (c : Pair → Option Chal) (g : Vec 257) : PMF (Pair × ℤ) := do
  let y := parts (← nonceLaw (images A) ((ρ.checked x κ).party 0) g)
  pure (y, ← (c y).elim (pure 0) fun c => dithered (((ρ.checked x κ).party fun k => c k).padded g))
instance : Inhabited Entry := ⟨⟨0, 0, 0, 0⟩⟩
/-- The exact attempt, as one draw of direction and radius. -/
def ExactForm : Prop := ∀ ρ ∈ rows, ∀ (R : Rotation) A x κ w c, Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A → ρ.Passes x κ →
  (RowDraws.exact ρ R).shows A x κ w c = (Common.unif (ZMod 32 × ZMod 32)).bind fun j => mix (sphereLaw 257) fun u =>
    let e : Entry := ⟨κ, fun t => round (2 ^ 12 * u t), j.1, j.2⟩
    mix (within (e.shell (w e))) fun r => (exactAt ρ A x κ (fun y => c e (round (2 ^ 10 * r), y)) (r • R.exact (w e).word u)).map
      fun y => (e, (round (2 ^ 10 * r), y.1), y.2)

/-! ## The printed programs -/
def at80 (g : Fin 257 → ℤ) : Vec 257 := WithLp.toLp 2 fun t => g t / 2 ^ 80
/-- Direction and latent. -/
def LatentProgram : Prop := ∀ (ρ : Row) (σ : Series), σ.Sharp ρ → ∀ z, Long z → let f := (programs ρ σ).fix z
  ‖at80 f - directionAt z‖ ≤ 2⁻¹ ^ 75 ∧ ∀ ω, ∀ s < 63, ∀ u, let g' := radiusAt s u • Spec.exact ω (directionAt z)
    ‖g'‖ ≤ 23.6 ∧ ‖at80 ((programs ρ σ).draw f ω s u).2 - g'‖ ≤ 1.8 * 2⁻¹ ^ 64
/-- Score and dither. -/
def ScoreProgram : Prop := ∀ ρ ∈ rows, ∀ x κ c g (g' : Vec 257), ρ.Passes x κ → Fit c → ‖g'‖ ≤ 23.6 → ‖at80 g - g'‖ ≤ 1.8 * 2⁻¹ ^ 64 →
  let θ := Spec.padded ρ κ g c
  |θ / 2 ^ 80 - ((ρ.checked x κ).party fun k => c k).padded g'| ≤ 2⁻¹ ^ 65 ∧ ∀ z : ℤ, |z| ≤ 12 * 2 ^ 80 →
    |Spec.inUnits θ z / 2 ^ 56 - (θ / 2 ^ 80 + 2⁻¹ ^ 14 * (z / 2 ^ 80) - 2⁻¹ ^ 29) / unit| ≤ 2⁻¹ ^ 56
/-- The map `M` and the centres. -/
def CentreProgram : Prop := ∀ ρ ∈ rows, ∀ σ : Series, σ.Sharp ρ → ∀ x κ, ρ.Passes x κ → ∃ M, ρ.Fills x κ M ∧
  ∀ g (g' : Vec 257) n, ‖g'‖ ≤ 23.6 → ‖at80 g - g'‖ ≤ 1.8 * 2⁻¹ ^ 64 → ρ.Regular x n →
    ∑ i, ((Spec.centre ρ x (σ.inverse x κ) (σ.phi x κ) g n i : ℝ) / 2 ^ 64 -
      (((ρ.checked x κ).party 0).lift *ᵥ (Party.head (m := 256) g').ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ (2 ^ (-44.4 : ℝ)) ^ 2
def BaseProgram : Prop := ∀ ρ ∈ rows, renyi 16384 (Spec.sampled ρ) (gaussVec ρ.devs) ≤ .ofReal (exp (16383 * 2 ^ (-81.7 : ℝ)))

end Glaze.Game.Fixed
