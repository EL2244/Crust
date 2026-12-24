import Moulin.Statement.Rejection
import Moulin.Statement.Test
/-! # The real test performs Gaussian rejection

This file joins the test as the parties compute it (Moulin.Statement.Test) to the rejection theorem. Ideal here: the
randomness of `E` and the mask `r` are uniform, and the opened `v` is the true sum. False openings are the subject of
the cover. -/
noncomputable section
namespace Moulin.Verdict
open Common Finset Rejection MeasureTheory Classical

/-- Once `c` is public, `6 σ_x² θ` is a linear form in the prepared values `u` and `Γ`. -/
def Linear : Prop := ∀ (ρ : Row) (x s : Pair) (c : Poly),
  (linearForm c (cross ρ x s) (gram ρ s) : ℝ) = 6 * variance * theta (real (shift ρ c s)) x
/-- The opened value shows nothing: `v` is uniform, and the pair `(v, b)` can be drawn `v` first. -/
def Masked : Prop := ∀ (ρ : Row) (y : ℤ),
  (do let u ← unif Coin; let r ← unif Fp; let v := y + u.E + r; pure (v, Accepts ρ v r) : PMF (Fp × Prop)) =
  (do let v ← unif Fp; let u ← unif Coin; pure (v, Accepts ρ v (v - (y + u.E))))
/-- The key test and the filter bound the shift. -/
def Bounds : Prop := ∀ ρ ∈ [Row.small, Row.large], ∀ s, KeyTest s → ∀ c : Challenge,
  dot (real (shift ρ c.1 s)) (real (shift ρ c.1 s)) ≤ ρ.B ^ 2 * variance

instance : Countable Challenge := Subtype.countable
/-- The real test under the key `s`. An action is an opened value `v` with a challenge `c`. The response is formed
modulo `q` from the nonce times `q Λ/P = (1 - 1/P)/(2 g)`, so in the units of `x` it shows the shift `ν/(1 - 1/P)`. -/
def test (ρ : Row) (s : Pair) : Test (Fp × Challenge) 1 where
  ν a := (1 - 1 / (P : ℝ))⁻¹ • real (shift ρ a.2.1 s)
  p₀ a _ := publicChance ρ a.1
  p a _ x := acceptChance ρ a.1 (linearForm a.2.1 (cross ρ x s) (gram ρ s))
/-- The simulated test has no key: it shows the nonce with no shift, with the public probability `p₀(v)`. -/
def simulated (ρ : Row) : Test (Fp × Challenge) 1 := ⟨fun _ => 0, fun a _ => publicChance ρ a.1, fun a _ _ => publicChance ρ a.1⟩
/-- **The verdict theorem.** Under a key that passes the key test, the real test is fair at its row's bound. -/
def Fair : Prop := ∀ ρ ∈ [Row.small, Row.large], ∀ s, KeyTest s → (test ρ s).Fair ρ.B
/-- **The verdict and the unrounded response hide the key.** An environment, which may know `s`, picks `(v, c)` for each
of up to `2^60` attempts, passed or not, on blocks of either row. Each event has probability at most
`1.0021 ε^(511/512) + 2^-139`, where `ε` is its probability in the simulated game. The added term is statistical and does
not shrink with the adversary's work, so no bound that uses this theorem falls below `2^-139` at this count. The view
holds `v`, `b` and `x + ν + ε`. The opened `w` and the rounding of the response belong to the ideal signer's proof. -/
def Hides : Prop := ∀ s, KeyTest s → ∀ (Ω : Type) [MeasurableSpace Ω] (n : ℕ) (row : Fin n → Row),
  (∀ i, row i ∈ [Row.small, Row.large]) → ∀ (Z : Environment Ω (Fp × Challenge) 1 n) (t : ℕ),
  (∀ h, #(used Z.σ t h) ≤ 2 ^ 60) → ∀ S, MeasurableSet S →
    chance (fun i => test (row i) s) Z t S ≤
      10021 / 10000 * chance (fun i => simulated (row i)) Z t S ^ (511 / 512 : ℝ) + 1 / 2 ^ 139

/-! ## Several accepting outcomes -/
/-- Forms of the protocol with fewer rounds cut the admitted cells into `k` groups, and a pass shows which group holds
`r`. The groups may leave admitted cells out, but not all of them. -/
structure Split (ρ : Row) (k : ℕ) where
  opens : Fp → Fin k → ℕ → Prop
  inside : ∀ v d j, j < 120 → opens v d j → Admitted ρ v j
  apart : ∀ v d d' j, opens v d j → opens v d' j → d = d'
  some : ∀ v, ∃ d, ∃ j < 120, opens v d j
/-- The real test with one outcome for each group. -/
def Split.test {ρ : Row} {k : ℕ} (D : Split ρ k) (s : Pair) : Test (Fp × Challenge) k where
  ν := (Verdict.test ρ s).ν
  p₀ a d := density * ∑ y : Fp with D.opens a.1 d ((a.1 - y).val / 2 ^ 37), Real.exp (-(y.val : ℝ) / (6 * variance))
  p a d x := ((unif Coin).toOuterMeasure {u | D.opens a.1 d
    ((a.1 - (linearForm a.2.1 (cross ρ x s) (gram ρ s) + u.E)).val / 2 ^ 37)}).toReal
/-- Every split gives a fair test, so the rejection theorem covers it at the same constants. -/
def FairSplit : Prop := ∀ ρ ∈ [Row.small, Row.large], ∀ s, KeyTest s → ∀ k (D : Split ρ k), (D.test s).Fair ρ.B

def Claim : Prop := Linear ∧ Masked ∧ Bounds ∧ Fair ∧ Hides ∧ FairSplit
end Moulin.Verdict
