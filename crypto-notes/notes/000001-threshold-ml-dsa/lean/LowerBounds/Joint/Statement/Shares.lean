import LowerBounds.Joint.Statement.Nonce

/-!
# Shamir shares are blind, and short shares are many or wide

Statements only; `LowerBounds.Joint.Main` proves each claim.

FROST answers on Shamir shares: party `h` sends `yₕ + c λₕ sₕ`. For ML-DSA this fails in three ways.
* `ClaimOpenCommitment`: the commitment `A yₕ` is not one-way, since `A` has more rows than columns. A second nonce,
  `A y + y'`, repairs this.
* `ClaimShamirBlind`, `ClaimInsider`: a share is uniform whatever the key, so its holder cannot test against the key,
  while the other signers turn its response into `yₕ + c s`.
* `ClaimMasks`: masks that are uniform among zero sums hide the parts and show the sum, whether the sum passes the rejection test or not.

A sharing with short shares and short coefficients avoids this, at a price.
* `ClaimSlackTest`, `ClaimSlackVar`: short shares cannot wrap, so they leak in proportion to key over width. A leak
  follows when each part of the signer set may be corrupt, so has at most `f` parties.
* `ClaimPieces`: a key that is a sum of whole pieces needs binomially many.
* `ClaimOneShare`: one share for each party with scalar weights costs a factor `T (N - T + 1) / N` in variance.
* `ClaimRingOneShare`, `ClaimRingOntoF2`: over `ℤ[X]/(X^n + 1)`, one share for each party needs slack or leaks modulo
  `1 - X`. The slack may be `1 - X` itself, and `R_q` has no such map.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-! ## Responses on Shamir shares -/

/-- The share at the point `x` of the secret `a`: the value of `a + b₁ x + … + b_d x^d`. The threshold is `T = d + 1`. The
values lie in a vector space `M` over the field `F` of points, such as `R_q^ℓ` over `ℤ_q`. -/
def share {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {d : ℕ} (a : M) (b : Fin d → M) (x : F) : M :=
  a + ∑ k, x ^ (k.1 + 1) • b k

/-- **An opened commitment gives the share.** If `A` has a left inverse, one fixed map takes the commitment `A y` and
the response `y + u s` to `s`, for any unit `u` (here `c λₕ`). -/
def ClaimOpenCommitment : Prop :=
  ∀ {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (A : V →ₗ[R] W) (L : W →ₗ[R] V), (∀ y, L (A y) = y) → ∀ (u : Rˣ) (y s : V),
    (u⁻¹ : Rˣ) • ((y + u • s) - L (A y)) = s

/-- **Shamir shares are blind to the key.** Take at most `d = T - 1` parties at distinct nonzero points, and uniform
coefficients `b`. Their shares take every value equally often under every secret. So any rule on these shares, such as
a decision to answer, holds equally often under every secret. -/
def ClaimShamirBlind : Prop :=
  ∀ {F M ι : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype M] [DecidableEq M] [Fintype ι] [DecidableEq ι]
    (d : ℕ) (x : ι → F), Function.Injective x → (∀ i, x i ≠ 0) → Fintype.card ι ≤ d → ∀ a a' : M,
    (∀ v v' : ι → M, #{b : Fin d → M | (fun i => share a b (x i)) = v} =
      #{b : Fin d → M | (fun i => share a' b (x i)) = v'}) ∧
    ∀ (R : (ι → M) → Prop) [DecidablePred R],
      #{b : Fin d → M | R fun i => share a b (x i)} = #{b : Fin d → M | R fun i => share a' b (x i)}

/-- **What the other signers see.** For `T` signers at distinct points there are weights `λ` that rebuild the secret.
Let signer `h` answer `z = y + c (λₕ sₕ)` under pairwise masks, where `μ i j` is known to `i` and `j` and the challenge
`c` acts as a linear map. The other signers know their shares and all masks of `h`, and they obtain `y + c s`. -/
def ClaimInsider : Prop :=
  ∀ {F M : Type} [Field F] [AddCommGroup M] [Module F M] (d : ℕ) (x : Fin (d + 1) → F), Function.Injective x →
    ∃ lam : Fin (d + 1) → F, ∀ (s : M) (b : Fin d → M), ∑ i, lam i • share s b (x i) = s ∧
      ∀ (h : Fin (d + 1)) (c : M →ₗ[F] M) (y : M) (μ : Fin (d + 1) → Fin (d + 1) → M),
        let z := y + c (lam h • share s b (x h)) + ∑ j, (μ j h - μ h j)
        z - ∑ j, (μ j h - μ h j) + ∑ j ∈ univ.erase h, c (lam j • share s b (x j)) = y + c s

/-- **Zero-sum masks show the sum and nothing else.** Masked parts add up to the sum of the parts, and two lists of
parts with one sum take every masked value equally often. -/
def ClaimMasks : Prop :=
  ∀ {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι] (v v' : ι → G),
    (∀ m : ι → G, ∑ i, m i = 0 → ∑ i, (v + m) i = ∑ i, v i) ∧
    (∑ i, v i = ∑ i, v' i → ∀ u : ι → G,
      #{m : ι → G | ∑ i, m i = 0 ∧ v + m = u} = #{m : ι → G | ∑ i, m i = 0 ∧ v' + m = u})

/-! ## Short sharings -/

/-- Weights that form a distribution on a finite set. -/
def IsProb {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) : Prop := (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1

/-- The variance of `f` under the weights `w`. -/
def variance {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ ω, w ω * (f ω - ∑ ω', w ω' * f ω') ^ 2

/-- No test on `g` with values in `[0, 1]` tells `p₀` from `p₁` with advantage above `ε`. -/
def Close {Ω : Type*} [Fintype Ω] (ε : ℝ) (p₀ p₁ g : Ω → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) → |∑ ω, p₀ ω * φ (g ω) - ∑ ω, p₁ ω * φ (g ω)| ≤ ε

/-- **Short shares leak.** Split a signer set into parts, with contributions `g j` of widths `W j` whose sum is congruent
modulo `q` to the key: to `s₀` under the distribution `p₀` and to `s₁` under `p₁`. If nothing wraps, and part `j` tells `s₀` from `s₁`
with advantage at most `ε j`, then `|s₀ - s₁| ≤ ∑ ε j W j`. -/
def ClaimSlackTest : Prop :=
  ∀ {Ω J : Type} [Fintype Ω] [Fintype J] (p₀ p₁ : Ω → ℝ) (g : J → Ω → ℝ) (q s₀ s₁ : ℝ) (W ε : J → ℝ), IsProb p₀ →
    IsProb p₁ → (∀ ω, 0 < p₀ ω → ∃ k : ℤ, ∑ j, g j ω = s₀ + q * k) → (∀ ω, 0 < p₁ ω → ∃ k : ℤ, ∑ j, g j ω = s₁ + q * k) →
    (∀ j, Width (W j) (g j)) → ∑ j, W j + |s₀ - s₁| < q → (∀ j, Close (ε j) p₀ p₁ (g j)) → |s₀ - s₁| ≤ ∑ j, ε j * W j

/-- **The same in variance.** Let the contributions `g j` add up to the key `s`. If every estimate of the key that is linear
in one contribution leaves a fraction `1 - ε` of its variance, the standard deviations of the contributions add up to at
least `sd(s) / √ε`. -/
def ClaimSlackVar : Prop :=
  ∀ {Ω J : Type} [Fintype Ω] [Fintype J] (w s : Ω → ℝ) (g : J → Ω → ℝ) (ε : ℝ), IsProb w → 0 ≤ ε →
    (∀ ω, s ω = ∑ j, g j ω) → (∀ j (a b : ℝ), (1 - ε) * variance w s ≤ ∑ ω, w ω * (s ω - (a + b * g j ω)) ^ 2) →
    √(variance w s) ≤ √ε * ∑ j, √(variance w (g j))

/-- **Whole pieces.** The key is a sum of pieces, and piece `p` is known whole to `holders p` and to nobody else. Every
`T` parties together hold every piece, and every `f` parties miss one. Then there are at least `C(N, f) / C(T-1, f)`
pieces. At `f = T - 1` that is `C(N, T-1)`, and each party holds at least `C(N-1, T-1)`. -/
def ClaimPieces : Prop :=
  ∀ {ι P : Type} [Fintype ι] [DecidableEq ι] [Fintype P] (holders : P → Finset ι) (T f : ℕ),
    (∀ S : Finset ι, #S = T → ∀ p, (S ∩ holders p).Nonempty) → (∀ J : Finset ι, #J = f → ∃ p, Disjoint J (holders p)) →
    (Fintype.card ι).choose f ≤ Fintype.card P * (T - 1).choose f ∧
    (f = T - 1 → ∀ i, (Fintype.card ι - 1).choose f ≤ #{p | i ∈ holders p})

/-- **One share each.** Read the key `s` and the `N` shares `m i` as centred random variables, that is as vectors whose
squared norm is their variance. Let every set `S` of `T` parties rebuild the key with real or complex weights `lam S`. Then some set
`J` of `T - 1` parties has a linear estimate `e` of the key whose squared error is at most `N / (T (N - T + 1))` times
the variance of what a further party `h` must contribute. Complex weights cover one embedding of a ring
at a time, with a pair `J`, `h` that may depend on it. For weights that act slot by slot, with variances summed over the slots,
the bound is false (`Witness.not_slots`). -/
def ClaimOneShare : Prop :=
  ∀ {𝕜 E ι : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] (T : ℕ)
    (s : E) (m : ι → E) (lam : Finset ι → ι → 𝕜), 1 ≤ T → T ≤ Fintype.card ι →
    (∀ S : Finset ι, #S = T → ∑ i ∈ S, lam S i • m i = s) →
    ∃ (J : Finset ι) (h : ι), #J = T - 1 ∧ h ∉ J ∧ ∃ e ∈ Submodule.span 𝕜 (m '' J),
      T * (Fintype.card ι - T + 1) * ‖s - e‖ ^ 2 ≤ Fintype.card ι * ‖lam (insert h J) h • m h‖ ^ 2

/-- **One share for each party, over a ring that maps onto `𝔽₂`.** Party `i` holds `row i ⬝ᵥ ρ`, where `ρ 0` is the secret. Any `T`
parties rebuild the secret times a slack `σ` with weights in the ring. If the shares of any `T - 1` parties allow both images
of the secret in `𝔽₂`, and `1 < T < N`, then the slack lies in the kernel. So the choice is slack or a leak modulo the
kernel. -/
def ClaimRingOneShare : Prop :=
  ∀ {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (φ : R →+* ZMod 2) (e T : ℕ) (row : ι → Fin (e + 1) → R)
    (σ : R), 1 < T → T < Fintype.card ι →
    (∀ S : Finset ι, #S = T → ∃ lam : ι → R, ∑ i ∈ S, lam i • row i = Pi.single 0 σ) →
    (∀ J : Finset ι, #J = T - 1 → ∃ κ : Fin (e + 1) → R, φ (κ 0) = 1 ∧ ∀ i ∈ J, row i ⬝ᵥ κ = 0) → φ σ = 0

/-- The ring `ℤ[X]/(X^n + 1)` maps onto `𝔽₂` by `X ↦ 1`, and the kernel is the ideal `(2, 1 - X)`. -/
def ClaimRingOntoF2 : Prop :=
  ∀ n : ℕ, ∃ φ : AdjoinRoot ((Polynomial.X : Polynomial ℤ) ^ n + 1) →+* ZMod 2,
    ∀ σ, φ σ = 0 ↔ σ ∈ Ideal.span {2, 1 - AdjoinRoot.root ((Polynomial.X : Polynomial ℤ) ^ n + 1)}

end LowerBounds.Joint
