import Mathlib
/-! # Local rejection under masks, and moment matching

Each of `h` honest signers draws a Gaussian nonce on a coset of the lattice, computes a score `θ` that measures how far its
share of the shift `c s` moves its response, and raises a flag with chance `ψ(θ)` for a public rule `ψ`. Pairwise masks
show only the sum of the responses. The first claim bounds the Rényi divergence between that sum, given that all flags
are raised, and a Gaussian on its coset. Its main term is `𝖫 = ∑_r C(h, r) N_r^r`, where `N_r² = ∑_{j ≥ 1} (r/h)^j R̂_j²` and the
`R̂_j` are the Hermite coefficients of the rule's density ratio: when `r` of the `h` summands carry the deviation, order `j`
is damped by `(r/h)^(j/2)`, and not at all at `r = h`. This identity for `N_r` is read from the definitions and is no claim here,
and no claim ties the floors to the masked sum. So a rule that cancels its low coefficients, a moment-matched table, can
pass more attempts at the same bound, as computed for our tables. Further claims bound what one flag shows, what the
masks leave, how low the exponent of a matched rule can go, and how long shares must be.

The claims are statements about distributions, which a proof of unforgeability uses in its hops; the commitment, the hash
and the rest of a protocol are left out, and no claim joins the masks to the masked sum. The smoothing error `ε` enters the
bound linearly and no claim bounds it; at order `α = 128`, a loss of one bit over `2^64` signatures needs `ε` of at most about
`2^-73`.
No claim of this file evaluates `Ξ` or `D₀` at a concrete table. -/
noncomputable section
namespace MomentMatching
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators Nat Classical Matrix

/-! ## The normal distribution and Hermite polynomials -/

/-- The standard normal distribution on `ℝ`. -/
abbrev γ1 : Measure ℝ := gaussianReal 0 1
/-- The probabilists' Hermite polynomial `He_k` at `x`. -/
def He (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)
/-- The Hermite polynomial `h_k`, orthonormal for the standard normal distribution. -/
def h (k : ℕ) (x : ℝ) : ℝ := He k x / √(k ! : ℝ)

/-! ## Discrete Gaussians and divergences -/

/-- The distribution with masses in proportion to `f`, or a point mass if `f` has no finite positive sum. -/
def wP {α : Type} [Inhabited α] (f : α → ℝ≥0∞) : PMF α :=
  if h : ∑' a, f a ≠ 0 ∧ ∑' a, f a ≠ ∞ then PMF.normalize f h.1 h.2 else PMF.pure default
/-- `p` given the event `E`. -/
def cond {α : Type} [Inhabited α] (p : PMF α) (E : α → Prop) : PMF α := wP fun a => if E a then p a else 0
/-- `∑ (x i / σ i)²`, the squared length in the metric of the widths `σ`. -/
def nsq {κ : Type} [Fintype κ] (σ x : κ → ℝ) : ℝ := ∑ i, (x i / σ i) ^ 2
/-- The Gaussian weight `exp(-nsq σ x / 2)`. -/
def rho {κ : Type} [Fintype κ] (σ x : κ → ℝ) : ℝ := Real.exp (-nsq σ x / 2)
/-- The discrete Gaussian on `ℤ^κ` with widths `σ` and real centre `u`. -/
def DG {κ : Type} [Fintype κ] (σ u : κ → ℝ) : PMF (κ → ℤ) := wP fun z => ENNReal.ofReal (rho σ fun i => z i - u i)
/-- `∑ p(x)^a q(x)^(1-a)`, the power `a - 1` of the Rényi divergence of order `a`. -/
def SR {α : Type} (a : ℝ) (p q : PMF α) : ℝ≥0∞ := ∑' x, p x ^ a * q x ^ (1 - a)
/-- A coin that shows true with chance `min p 1`. -/
def coin (p : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min p 1 else 1 - min p 1) (by simp [add_tsub_cancel_of_le (min_le_right p 1)])
/-- Independent draws from finite sets, one for each index. -/
def piPMF {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] (p : ι → PMF α) : PMF (ι → α) :=
  PMF.ofFintype (fun f => ∏ i, p i (f i)) (by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => by simpa [tsum_fintype] using PMF.tsum_coe (p i))

/-- The dual of the kernel lattice of `Ab`: real vectors with integer products with each kernel vector. -/
def dualLat {ι G : Type} [Fintype ι] [AddCommGroup G] (Ab : (ι → ℤ) →+ G) : Set (ι → ℝ) :=
  {ξ | ∀ x, Ab x = 0 → ∃ n : ℤ, ∑ i, (x i : ℝ) * ξ i = n}
/-- The smoothing sum `∑ exp(-2π² ∑ s_i² ξ_i²)` over the nonzero dual vectors. It is small when the widths `s` smooth the
kernel lattice, and then a Gaussian on a coset is close to a Gaussian on all of `ℤ^ι`. -/
def smoothing {ι G : Type} [Fintype ι] [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) : ℝ≥0∞ :=
  ∑' ξ : {ξ : ι → ℝ // ξ ∈ dualLat Ab ∧ ξ ≠ 0}, ENNReal.ofReal (Real.exp (-2 * Real.pi ^ 2 * ∑ i, s i ^ 2 * ξ.1 i ^ 2))
/-- The map `Ab` (for the signature, `[A | I]`) is good for the widths `s` if the smoothing sum is at most `ε`. -/
def Good {ι G : Type} [Fintype ι] [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (ε : ℝ) : Prop :=
  smoothing Ab s ≤ ENNReal.ofReal ε

/-! ## The rule and its Hermite coefficients -/

/-- A rule: a measurable acceptance chance `ψ` with values in `[0, 1]`. A moment-matched table is one. -/
structure Rule where
  ψ : ℝ → ℝ
  meas : Measurable ψ
  mem : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1

/-- `e₁ = (1 + ε)/(1 - ε)`, the smoothing factor. -/
def e1r (ε : ℝ) : ℝ := (1 + ε) / (1 - ε)
/-- The pass rate `p = E ψ(Z)` for a standard normal `Z`. -/
def pr (ψ : ℝ → ℝ) : ℝ := ∫ x, ψ x ∂γ1
/-- The density ratio of a passed score to a standard normal one, for a shift of `B` nonce widths:
`R(u) = ψ(u - B) e^(Bu - B²/2) / p`. A rule that hid the shift exactly would have `R = 1`. -/
def Rf (B p : ℝ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ := ψ (u - B) * Real.exp (B * u - B ^ 2 / 2) / p
/-- The Hermite coefficient `R̂_j = E R(Z) h_j(Z)`. -/
def Rhat (B : ℝ) (ψ : ℝ → ℝ) (j : ℕ) : ℝ := ∫ u, Rf B (pr ψ) ψ u * h j u ∂γ1
/-- The Ornstein–Uhlenbeck operator `T_ρ g(x) = E g(ρ x + √(1 - ρ²) ξ)`, which damps order `j` by `ρ^j`. -/
def Tr (ρ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ ξ, g (ρ * x + √(1 - ρ ^ 2) * ξ) ∂γ1
/-- The norm of `g` in `L²` of the normal distribution, in `[0, ∞]`. -/
def n2 (g : ℝ → ℝ) : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂γ1) ^ (1 / 2 : ℝ)

/-- Envelopes of `ψ` on windows of half-width `η`, for scores known to within `η`. -/
structure Env (ψ : ℝ → ℝ) (η : ℝ) where
  ψp : ℝ → ℝ
  ψm : ℝ → ℝ
  mp : Measurable ψp
  mm : Measurable ψm
  le : ∀ x y, |x - y| ≤ η → ψm x ≤ ψ y ∧ ψ y ≤ ψp x
  bd : ∀ x, 0 ≤ ψm x ∧ ψp x ≤ 1

/-- `D₀ = E (R⁺ - R⁻)(Z)`, the width of the envelope in the ratio. -/
def D0 (B : ℝ) (ψ : Rule) {η : ℝ} (E : Env ψ.ψ η) : ℝ :=
  ∫ u, (Rf B (pr ψ.ψ) E.ψp u - Rf B (pr ψ.ψ) E.ψm u) ∂γ1

/-! ## The constant `Ξ(h)` -/

/-- The free choices in `Ξ`: tail bounds `D̄_r` and `R̄`, and a sequence `y₀ < y₁ < ⋯` that cuts the tail into pieces. -/
structure XiData where
  Dbar : ℕ → ℝ → ℝ≥0∞
  Rbar : ℝ → ℝ≥0∞
  y : ℕ → ℝ

section xi
variable (h : ℕ) (ε α B : ℝ) (ψ : Rule) {η : ℝ} (E : Env ψ.ψ η) (X : XiData)

/-- `δ = R - 1`. -/
def δf : ℝ → ℝ := fun u => Rf B (pr ψ.ψ) ψ.ψ u - 1
/-- `δ⁺ = R⁺ - 1`. -/
def δp : ℝ → ℝ := fun u => Rf B (pr ψ.ψ) E.ψp u - 1
/-- `δ⁻ = R⁻ - 1`. -/
def δm : ℝ → ℝ := fun u => Rf B (pr ψ.ψ) E.ψm u - 1
/-- `ρ_r = √(r/h)`: the damping when `r` of `h` summands carry a deviation. -/
def ρr (r : ℕ) : ℝ := √((r : ℝ) / h)
/-- `N_r = ‖T_{ρ_r} δ‖₂`. -/
def Nr (r : ℕ) : ℝ≥0∞ := n2 (Tr (ρr h r) (δf B ψ))
/-- `d_r = ‖T_{ρ_r}(R⁺ - R⁻)‖₂`. -/
def dr (r : ℕ) : ℝ≥0∞ := n2 (Tr (ρr h r) fun u => Rf B (pr ψ.ψ) E.ψp u - Rf B (pr ψ.ψ) E.ψm u)
/-- `l₁ = e₁^h (1 - D₀)^(-h)`. -/
def l1 : ℝ≥0∞ := ENNReal.ofReal (e1r ε ^ h / (1 - D0 B ψ E) ^ h)
/-- `𝖫 = ∑_r C(h, r) N_r^r`: the main term. Its `r = 1` part is `h N_1`; by reading, not by a claim here,
`N_1² = ∑_j h^(-j) R̂_j²`. -/
def Lsum : ℝ≥0∞ := ∑ r ∈ Finset.Icc 1 h, (h.choose r : ℝ≥0∞) * Nr h B ψ r ^ r
/-- `𝖫_D = 2 ∑_r C(h, r) ((N_r + d_r)^r - N_r^r)`: the cost of scores known only to within `η`. -/
def LD : ℝ≥0∞ :=
  2 * ∑ r ∈ Finset.Icc 1 h, (h.choose r : ℝ≥0∞) * ((Nr h B ψ r + dr h B ψ E r) ^ r - Nr h B ψ r ^ r)
/-- `𝖫' = √(e₁ 𝖫² + 6.1 ε) + √e₁ (𝖫_D + 2(l₁ - 1))`. -/
def Lp : ℝ≥0∞ :=
  (ENNReal.ofReal (e1r ε) * Lsum h B ψ ^ 2 + ENNReal.ofReal (6.1 * ε)) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (√(e1r ε)) * (LD h B ψ E + 2 * (l1 h ε B ψ E - 1))
/-- `T₁(y) = ∑_r C(h, r) E D̄_r(y/√h + ρ_r |ξ|)^r`. -/
def T1 (y : ℝ) : ℝ≥0∞ :=
  ∑ r ∈ Finset.Icc 1 h, (h.choose r : ℝ≥0∞) * ∫⁻ ξ, X.Dbar r (y / √h + ρr h r * |ξ|) ^ r ∂γ1
/-- `T₂(y) = E R̄(y/√h + |ξ|)^h - 1`. -/
def T2 (y : ℝ) : ℝ≥0∞ := (∫⁻ ξ, X.Rbar (y / √h + |ξ|) ^ h ∂γ1) - 1
/-- `𝖣⁺(y) = l₁ (1 + min(T₁, T₂)(y)) - 1`. -/
def Dp (y : ℝ) : ℝ≥0∞ := l1 h ε B ψ E * (1 + min (T1 h X y) (T2 h X y)) - 1
/-- `𝖣⁻(y) = min(1, T₁(y) + l₁ - 1)`. -/
def Dm (y : ℝ) : ℝ≥0∞ := min 1 (T1 h X y + l1 h ε B ψ E - 1)
/-- `Ψ(x) = x^α - 1 - α(x - 1)`, with `Ψ(∞) = ∞`. -/
def PsiE (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (x.toReal ^ α - 1 - α * (x.toReal - 1))
/-- `e^x` on `[0, ∞]`. -/
def expE (x : ℝ≥0∞) : ℝ≥0∞ := if x = ⊤ then ⊤ else ENNReal.ofReal (Real.exp x.toReal)
/-- `g(y) = max(Ψ(1 + 𝖣⁺(y)), Ψ(1 - 𝖣⁻(y)))`. -/
def gg (y : ℝ) : ℝ≥0∞ := max (PsiE α (1 + Dp h ε B ψ E X y)) (PsiE α (1 - Dm h ε B ψ E X y))
/-- The bound `Ξ` for one choice of `X`: a main term `(α²/2) e^(α 𝖣⁺(y₀)) 𝖫'²` and a sum over the pieces of the tail. -/
def XiB : ℝ≥0∞ :=
  ENNReal.ofReal (α ^ 2 / 2) * expE (ENNReal.ofReal α * Dp h ε B ψ E X (X.y 0)) * Lp h ε B ψ E ^ 2 +
    4 * h * ENNReal.ofReal (e1r ε) * ∑' i, γ1 (Set.Ioi (X.y i)) * gg h ε α B ψ E X (X.y (i + 1))

/-- What `Ξ` asks of its choices: `D̄_r` and `R̄` nondecreasing and bounding the smoothed `δ⁺`, `δ⁻` and `R⁺`, and a
strictly increasing sequence from `y₀ > 0` to `∞`. -/
structure XiOK : Prop where
  dmono : ∀ r, MonotoneOn (X.Dbar r) (Set.Ici 0)
  rmono : MonotoneOn X.Rbar (Set.Ici 0)
  dbar : ∀ r ∈ Finset.Icc 1 h, ∀ x : ℝ,
    ENNReal.ofReal |∫ ξ, δp B ψ E (x + √(1 - (r : ℝ) / h) * ξ) ∂γ1| ≤ X.Dbar r |x| ∧
    ENNReal.ofReal |∫ ξ, δm B ψ E (x + √(1 - (r : ℝ) / h) * ξ) ∂γ1| ≤ X.Dbar r |x|
  rbar : ∀ x : ℝ, ENNReal.ofReal (Rf B (pr ψ.ψ) E.ψp x) ≤ X.Rbar |x|
  y0 : 0 < X.y 0
  ymono : StrictMono X.y
  ytop : Filter.Tendsto X.y Filter.atTop Filter.atTop
end xi

/-! ## Scores, flags and the masked sum -/

section lattice
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The inner product `⟨x, y⟩_Σ` for `Σ = diag(σ²)`. -/
def ipS (σ x y : ι → ℝ) : ℝ := ∑ k, x k * y k / σ k ^ 2
/-- The score of the nonce `r` of a signer whose share of the shift is `v`: `(⟨r, v⟩_Σ + √(B² - b²) ξ)/B`, `b² = nsq σ v`, with `ξ` standard
normal. The added noise makes every share score as if its shift had length `B`. -/
def score (σ v : ι → ℝ) (B : ℝ) (r : ι → ℝ) (ξ : ℝ) : ℝ := (ipS σ r v + √(B ^ 2 - nsq σ v) * ξ) / B
/-- `θ'` is a measurable function of the nonce and `ξ` within `η` of the score. -/
def NearS (σ v : ι → ℝ) (B η : ℝ) (θ' : (ι → ℤ) → ℝ → ℝ) : Prop :=
  (∀ r, Measurable (θ' r)) ∧ ∀ r ξ, |θ' r ξ - score σ v B (fun k => (r k : ℝ)) ξ| ≤ η
/-- The chance that a signer with nonce `r` raises its flag. -/
def acc (ψ : Rule) (θ' : (ι → ℤ) → ℝ → ℝ) (r : ι → ℤ) : ℝ := ∫ ξ, ψ.ψ (θ' r ξ) ∂γ1
/-- `c x` as a real vector, for the integer matrix of `c`. -/
def cR (C : Matrix ι ι ℤ) (x : ι → ℝ) : ι → ℝ := C.map (Int.cast : ℤ → ℝ) *ᵥ x

variable {G κ : Type} [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]

/-- The distribution of the masked sum `𝐙 = ∑_i 𝐫_i + c 𝐬` given that all flags are raised, for nonces drawn from the
discrete Gaussian on the cosets `Ab r = w_i` (`Cs` is `c 𝐬` as an integer vector). -/
def lawP (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ψ : Rule) (θ' : κ → (ι → ℤ) → ℝ → ℝ) (w : κ → G) (Cs : ι → ℤ) :
    PMF (ι → ℤ) :=
  wP fun Z => ∑' r : κ → ι → ℤ, if (∑ i, r i) + Cs = Z ∧ ∀ i, Ab (r i) = w i then
    ∏ i, DG σ 0 (r i) * ENNReal.ofReal (acc ψ (θ' i) (r i)) else 0
/-- The target: a discrete Gaussian of widths `√h σ` on the coset `Ab 𝐙 = W`, centred at `-c 𝐨`, where `𝐨` is the part of the key
that the adversary may know. The target is known to a simulator, not free of the key: its coset reads `Ab (C 𝐬)`, which
for the signature, where `C` multiplies by `c`, is `c` times the public image of `𝐬`; the claim admits any `C`. -/
def lawQ (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (W : G) : PMF (ι → ℤ) :=
  cond (DG (fun k => √hh * σ k) (-co)) fun Z => Ab Z = W

/-- **The masked sum.** For `h ≥ 2` honest signers with independent nonces on cosets, shares `x_i` that add up to `𝐬 + 𝐨`
with shifts of squared length at most `(1 - ϖ²) B²` in the metric of `σ`, an `Ab` that is good at the widths `ϖ σ/√2`, `D₀ ≤ 0.4` and `𝖫 + 𝖫_D/2 ≤ 1`, the Rényi
power of order `α` between the
masked sum and the target, which a simulator knows, is at most `1 + Ξ(h)`. Nothing is assumed about the angles between
the shares, and `Ξ(h)` may be infinite: the witness shows that the premises can hold, not that the bound is finite. -/
def MaskedSum : Prop :=
  ∀ (ι G κ : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
    (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ϖ ε B η α : ℝ) (ψ : Rule) (E : Env ψ.ψ η) (X : XiData)
    (C : Matrix ι ι ℤ) (x : κ → ι → ℝ) (s : ι → ℤ) (o : ι → ℝ) (θ' : κ → (ι → ℤ) → ℝ → ℝ) (w : κ → G),
    Function.Surjective Ab → (∀ k, 0 < σ k) → 0 < ϖ → ϖ < 1 → 0 ≤ ε → ε ≤ 1 / 100 →
    Good Ab (fun k => ϖ / √2 * σ k) ε → 0 < B → 2 ≤ α → 2 ≤ Fintype.card κ → 0 < pr ψ.ψ →
    D0 B ψ E ≤ 0.4 →
    Lsum (Fintype.card κ) B ψ + LD (Fintype.card κ) B ψ E / 2 ≤ 1 → XiOK (Fintype.card κ) B ψ E X →
    (∀ i, nsq σ (cR C (x i)) ≤ (1 - ϖ ^ 2) * B ^ 2) → (∑ i, x i = fun k => (s k : ℝ) + o k) →
    (∀ i, NearS σ (cR C (x i)) B η (θ' i)) →
    SR α (lawP Ab σ ψ θ' w (C *ᵥ s)) (lawQ Ab σ (Fintype.card κ) (cR C o) (∑ i, w i + Ab (C *ᵥ s))) ≤
      1 + XiB (Fintype.card κ) ε α B ψ E X

/-- `f_F = α² e^(α y') y²/(2(M - 1))`, with `y = D₀ + 3ε` and `y' = y max(1, 1/(M - 1))`. -/
def fF (α M D0 ε : ℝ) : ℝ :=
  α ^ 2 * Real.exp (α * ((D0 + 3 * ε) * max 1 (1 / (M - 1)))) * (D0 + 3 * ε) ^ 2 / (2 * (M - 1))

/-- **One flag.** The flag of one signer whose nonce is drawn on a coset is within Rényi power `1 + f_F` of a coin of bias
`p`. The term `f_F` is small when `D₀` and `ε` are, and then the accept bits that are sent before the responses show
little. -/
def OneFlag : Prop :=
  ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (σ v : ι → ℝ) (ϖ ε B η α : ℝ) (ψ : Rule) (E : Env ψ.ψ η)
    (θ' : (ι → ℤ) → ℝ → ℝ) (w : G),
    Function.Surjective Ab → (∀ k, 0 < σ k) → 0 < ϖ → ϖ < 1 → 0 ≤ ε → ε ≤ 1 / 100 →
    Good Ab (fun k => ϖ / √2 * σ k) ε → 0 < B → 2 ≤ α → 0 < pr ψ.ψ → pr ψ.ψ < 1 →
    D0 B ψ E ≤ 0.4 → nsq σ v ≤ (1 - ϖ ^ 2) * B ^ 2 → NearS σ v B η θ' →
    SR α (coin (∑' r, cond (DG σ 0) (fun r => Ab r = w) r * ENNReal.ofReal (acc ψ θ' r)))
        (coin (ENNReal.ofReal (pr ψ.ψ))) ≤ 1 + ENNReal.ofReal (fF α (1 / pr ψ.ψ) (D0 B ψ E) ε)
end lattice

/-! ## Masks -/

/-- The pairs `i < j` of `h` parties. -/
abbrev Pairs (h : ℕ) := {p : Fin h × Fin h // p.1 < p.2}
/-- The mask of party `i`: `o_i = ∑_{j ≠ i} ± o_{ij}`, from one draw for each pair. The masks add up to zero. -/
def oSum {m h : ℕ} (u : Pairs h → ZMod m) (i : Fin h) : ZMod m :=
  (∑ p : Pairs h, if p.1.1 = i then u p else 0) - ∑ p : Pairs h, if p.1.2 = i then u p else 0
/-- The distribution of all masks when each pair draws from `ν`. -/
def maskLaw {m h : ℕ} [NeZero m] (ν : PMF (ZMod m)) : PMF (Fin h → ZMod m) := (piPMF fun _ : Pairs h => ν).map oSum
/-- `|ν̂(k)|` for the additive characters of `ZMod m`. -/
def fhat {m : ℕ} [NeZero m] (ν : PMF (ZMod m)) (k : ZMod m) : ℝ :=
  ‖∑ x, ((ν x).toReal : ℂ) * (ZMod.toCircle (k * x) : ℂ)‖

/-- **Masks.** If each nontrivial character of the distribution of each pair's draw is at most `ε_m` in size, the masks of `h` parties are uniform on the
hyperplane `∑ o_i = 0` up to a ratio `(m ε_m)^(h-1)` at each point, and up to `(m ε_m²)^(h-1)` in the `χ²` sense. This is one
coordinate; a vector of masks takes one draw for each coordinate. -/
def Masks : Prop :=
  ∀ (m h : ℕ) [NeZero m] (ν : PMF (ZMod m)) (εm : ℝ), 2 ≤ h → 0 ≤ εm → (∀ k : ZMod m, k ≠ 0 → fhat ν k ≤ εm) →
    (∀ o : Fin h → ZMod m, ∑ i, o i = 0 →
      |(m : ℝ) ^ (h - 1) * (maskLaw (h := h) ν o).toReal - 1| ≤ ((m : ℝ) * εm) ^ (h - 1)) ∧
    (∑ o : Fin h → ZMod m, if ∑ i, o i = 0 then
      ((m : ℝ) ^ (h - 1))⁻¹ * ((m : ℝ) ^ (h - 1) * (maskLaw (h := h) ν o).toReal - 1) ^ 2 else 0) ≤
      ((m : ℝ) * εm ^ 2) ^ (h - 1)

/-! ## The floor -/

/-- **The floor, first part.** A rule that cancels its Hermite coefficients of orders 1 to `2j - 2` keeps, for every polynomial
`q` of degree below `j`, the ratio `E q(Z)² / E q(Z + B)²` below `M = 1/p`. -/
def Floor : Prop :=
  ∀ (j : ℕ) (B : ℝ) (ψ : Rule) (q : Polynomial ℝ), 1 ≤ j → 0 < B → 0 < pr ψ.ψ →
    (∀ k ∈ Finset.Icc 1 (2 * j - 2), Rhat B ψ.ψ k = 0) → q.natDegree < j → q ≠ 0 →
    Real.log ((∫ z, q.eval z ^ 2 ∂γ1) / ∫ z, q.eval (z + B) ^ 2 ∂γ1) ≤ Real.log (1 / pr ψ.ψ)

/-- **The floor, second part.** So the slope of `ln M` in `B` is at least each root `x` of `He_j`, the largest root included,
uniformly in the rule, up to a term `K B²` whose constant is not given, so the claim gives no figure at a fixed `B`. The largest
root grows with `j` (computed: 1 at `j = 2`, about 5.2 at `j = 11`). No stored table is known to cancel these coefficients
exactly, and no witness with `j ≥ 2` is given. The file `Near/Statement` has both parts for every rule, with a written
constant. -/
def FloorSlope : Prop :=
  ∀ (j : ℕ) (x : ℝ), 1 ≤ j → He j x = 0 → ∃ K : ℝ, ∀ B : ℝ, 0 < B → B ≤ 1 → ∀ ψ : Rule, 0 < pr ψ.ψ →
    (∀ k ∈ Finset.Icc 1 (2 * j - 2), Rhat B ψ.ψ k = 0) → x * B - K * B ^ 2 ≤ Real.log (1 / pr ψ.ψ)

/-- **Shares that `f` parties miss are long.** For shares `x_i` of `s = ∑ x_i`, let `r̄` be the mean distance from `s` to the span of
`f` of them. Then `∑ ‖x_i‖² ≥ r̄²/κ (1 + √((κ - 1) f/(κ - f)))²`, so a key that every `f` parties miss has long shares. -/
def ShareLength : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (κ f : ℕ) (x : Fin κ → V), 1 ≤ f → f < κ →
    let s := ∑ i, x i
    let r : Finset (Fin κ) → ℝ := fun C => Metric.infDist s (Submodule.span ℝ (x '' (C : Set (Fin κ))))
    let rbar := (∑ C ∈ Finset.powersetCard f Finset.univ, r C) / (κ.choose f : ℝ)
    rbar ^ 2 / κ * (1 + √(((κ : ℝ) - 1) * f / ((κ : ℝ) - f))) ^ 2 ≤ ∑ i, ‖x i‖ ^ 2

end MomentMatching
