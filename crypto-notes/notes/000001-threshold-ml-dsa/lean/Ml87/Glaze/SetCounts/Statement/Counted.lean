import Ml87.Glaze.Centred.Statement.List
-- A copy of `Glaze.Counted.Statement.Ledger` and of the record `Class` of `Glaze.Counted.Statement.Rows`, cut to what `Ml87.Glaze.SetCounts` reads.
/-! # Challenges at the roots, and the constants of a key on small groups -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open JointTest Finset

/-- An admissible challenge. At the weight 60 and the bound 5490 this is `Fit`. -/
def Admissible (τ θ : ℕ) (c : Chal) : Prop :=
  ∑ k, c k ^ 2 = τ ∧ 10 ^ 4 * (∑ t, polyMul c (conjugate c) t ^ 2 - τ ^ 2) ≤ θ ^ 2 ∧ ∀ k, |c k| ≤ 1
/-- `|c(ζ)|²` at the root `ζ = e^(i π (2 j + 1)/256)`. -/
def power (c : Chal) (j : Fin 256) : ℝ := ‖∑ k, (c k : ℂ) * Complex.exp (Real.pi * (2 * j.val + 1) / 256 * Complex.I) ^ k.val‖ ^ 2
/-- The class of a key, with the counts (Table 1 of proofs/glaze-counted.md): `T`, `N`, `h`, the variances `α_z` on both parts, `a_d`, `2²⁴ γ_(z,j)` for `j ≥
2`, the form, `n_P`, `A` and `U`. -/
structure Class where (T N h : ℕ) (α α' : List ℚ) (a many : List ℤ) (early : Bool) (pools most bound : ℕ)
namespace Class
variable (κ : Class)
/-- `m`, `D`, the windows `ω_z` of a set of `z` parties, the windows `κ_z` that hold one member, and `z₀`. -/
def m : ℕ := κ.N - κ.T + 1
def D : ℕ := (Icc 1 κ.m).lcm id
def windows (z : ℕ) : ℕ := if z ≤ κ.h then 1 else z / z.gcd κ.h
def fold (z : ℕ) : ℕ := if z ≤ κ.h then 1 else κ.h / z.gcd κ.h
def top : ℕ := κ.α.length
/-- `p(t)`, and the sum of `N_t w_t` over the counts `t` of honest signers. -/
def share (t : ℕ) : ℚ := (∑ d ∈ range κ.top, κ.a.getD d 0 * (κ.m - t).choose d : ℤ) / κ.D
def leak : ℚ := ∑ t ∈ Icc 1 κ.m, (κ.m.choose t * (κ.T - 1).choose (κ.T - t) : ℕ) * ((1 - t * κ.share t) ^ 2 / t)
/-- The weight `γ_(z,j)`, where `W` holds those for `j = 1`. -/
def weight (W : ℕ → ℚ) (z j : ℕ) : ℚ := if j = 1 then W z else if z ≤ min κ.h 3 then κ.many.getD (z + j - 4) 0 / 2 ^ 24 else 0
/-- **Equation (1′).** -/
def Balanced (W : ℕ → ℚ) : Prop := ∀ t ∈ Icc 1 κ.m,
  ∑ z ∈ Icc 1 κ.top, ∑ j ∈ Icc 1 z, (κ.fold z * (t - 1).choose (j - 1) * (κ.m - t).choose (z - j) : ℕ) * κ.weight W z j = κ.share t
/-- The sum over the copies in one rest of `f z γ`, and the variance of a rest over `ρ²`. -/
def overRest (W : ℕ → ℚ) (f : ℕ → ℚ → ℚ) : ℚ := ∑ z ∈ Icc 1 κ.top, ∑ j ∈ Icc 1 z, (κ.fold z * (κ.T - 1).choose (j - 1) * (κ.N - κ.T).choose (z - j) : ℕ) * f z (κ.weight W z j)
def variance (W : ℕ → ℚ) (α : List ℚ) : ℚ := κ.overRest W fun z γ => γ ^ 2 * α.getD (z - 1) 0
/-- The variance of a copy in squared steps of `2⁻⁵`, on a part of width `w`, and the first term of (2′) times `w²`. -/
def steps (α : List ℚ) (w : ℚ) (z : ℕ) : ℕ := ⌈1024 * α.getD (z - 1) 0 * w ^ 2⌉₊
def copies (α : List ℚ) (w : ℚ) : ℚ := ∑ z ∈ Icc 1 κ.top, (κ.m.choose z * κ.windows z : ℕ) * (1024 * w ^ 2) / (steps α w z - 4)
/-- The unit `2²⁴ D κ̄` of the weights, and a weighted sum in this unit at the largest draws, `262 · 2^j` for a variance up to `496 · 4^j`. This largest draw is that of Rime's sampler, taken as given. -/
def whole : ℕ := 2 ^ 24 * κ.D * (Icc 1 κ.top).lcm κ.fold
def largest (W : ℕ → ℚ) (α : List ℚ) (w : ℚ) : ℚ := κ.overRest W fun z γ => |γ| * κ.whole * (262 * 2 ^ Nat.clog 4 ((steps α w z + 495) / 496))
end Class

end Glaze.Game.Joined.Counted
