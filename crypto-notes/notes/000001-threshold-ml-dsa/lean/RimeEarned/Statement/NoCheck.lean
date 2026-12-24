import RimeEarned.Statement.Any
/-! # Rows with no key check: Lemma 2

The first two claims are the key-check lemmas at n_c = 0 and ϑ = 0, for each κ₀. The last two carry Theorem 1 to such rows, at κ₀ = 130. -/
noncomputable section
namespace RimeEarned
open Classical Finset Function Real Common RimeCapped Row

/-- The rate p_z = min(1, 2^b π̄(ν_z)), for b = κ₀ + ℓ_c. -/
def rate (ρ : Row) (b z : ℕ) : ℝ := min 1 (2 ^ b * meanRate ρ (ρ.level z))
/-- The real vector x, a piece or a rest, has π(ν_z) ≤ p_z for all z ≤ Z. -/
def Mild (ρ : Row) (b : ℕ) (x : Centre) : Prop := ∀ z ≤ ρ.Z, share ρ (fun y => ρ.admits y.1 y.2 ∧ ρ.level z < nu y.1 y.2 x) ≤ rate ρ b z
/-- (E2): each coefficient lies within 20 deviations. -/
def InRange (ρ : Row) (x : Centre) : Prop := (∀ i, |x.1 i| ≤ 20 * ρ.σ1) ∧ ∀ p, |x.2 p| ≤ 20 * ρ.σ2
/-- All that the lemma reads of a row. -/
structure Unchecked (ρ : Row) : Prop where
  none : ρ.nc = 0 ∧ ρ.ϑ1 = 0 ∧ ρ.ϑ2 = 0 ∧ ρ.B = 0
  positive : 0 < ρ.V1 ∧ 0 < ρ.VA ∧ 0 < ρ.VB ∧ 0 < ρ.σ1 ∧ 0 < ρ.σ2 ∧ 0 < ρ.χ
  levels : 0 ≤ ρ.level 0 ∧ ∀ z < ρ.Z, ρ.level z ≤ ρ.level (z + 1)
  admits : ∀ I c, ρ.admits I c → Admissible I c
/-- **Lemma 2 for a piece.** One exact draw is not good with a chance of at most (Z + 1) 2^-κ₀. -/
def PieceLemma : Prop := ∀ (ρ : Row) (κ₀ : ℕ), Unchecked ρ → (ρ.stock → ρ.σ1 ^ 2 = 20 / 3 ∧ ρ.σ2 ^ 2 = 20 / 3) →
  mean ρ.piece (fun x => ind ¬ Mild ρ κ₀ (real x)) ≤ .ofReal ((ρ.Z + 1) / 2 ^ κ₀)

/-- All that the lemma reads of a sharing. The widths of the row are at least those of each rest, and no condition bounds σ_b from below. -/
structure Shared (G : Sharing) (ℓ : ℕ) : Prop where
  sizes : 1 ≤ G.ρ.T ∧ G.ρ.T ≤ G.N ∧ Any.holders G * (G.N - 1).choose (G.ρ.T - 1) ≤ 2 ^ ℓ
  positive : 0 < G.σ1 ∧ 0 < G.σ2 ∧ 0 < G.γ ∧ ∀ k ∈ G.sizes, 0 < G.v k
  widths : ∀ i (S : Any.Signers G), i ∈ S.1 → Any.restVar i S * G.σ1 ^ 2 ≤ G.ρ.σ1 ^ 2 ∧ Any.restVar i S * G.σ2 ^ 2 ≤ G.ρ.σ2 ^ 2
  stock : G.stock → G.σ1 ^ 2 = 20 / 3 ∧ G.σ2 ^ 2 = 20 / 3 ∧ G.γ = 1 ∧ G.sizes = ∅
/-- The form of ε_good: the chance y under exact draws, carried to samplers whose divergence has the logarithm l for each of the n_V pieces and noises. -/
def drawn (G : Sharing) (l y : ℝ) : ℝ := exp ((Fintype.card (Any.PieceSet G) + Fintype.card (Any.Group G)) * l) * y ^ (1 - 1 / 2 ^ 14 : ℝ)
/-- **Lemma 2 for rests.** The chance that some rest of a holder is not good or fails (E2) is ε_good with (Z + 1) 2^-κ₀ + 2^(ℓ_c - 275). -/
def RestLemma : Prop := ∀ (G : Sharing) (κ₀ ℓ : ℕ) (l : ℝ), Unchecked G.ρ → Shared G ℓ → ∀ D : Any.Draws G,
  Close l (sure D.piece) (Any.exactPiece G) → (∀ k ∈ G.sizes, Close l (sure (D.noise k)) (Any.exactNoise G k)) →
  mean D.key (fun k => ind (∃ i ∉ G.C.1, ∃ S : Any.Signers G, i ∈ S.1 ∧ ¬ (Mild G.ρ (κ₀ + ℓ) (k.rest i S) ∧ InRange G.ρ (k.rest i S)))) ≤
    .ofReal (drawn G l ((G.ρ.Z + 1) / 2 ^ κ₀ + 2 ^ ℓ / 2 ^ 275))

/-! ## Theorem 1 for these rows

The premises of the base refuse a level with p_z = 1 and π̄(ν_z) > 2^-130. With no check the levels are values of the proof alone, and no code reads them. So the
game is played at the row without these levels, and the bound is read at the row with all its levels. -/
/-- The row without its first k levels. -/
abbrev above (ρ : Row) (k : ℕ) : Row := { ρ with Z := ρ.Z - k, level := fun z => ρ.level (z + k), count := fun z => ρ.count (z + k) }
/-- The number of levels under the top at which the rate is cut to 1. -/
def cut (ρ : Row) (b : ℕ) : ℕ := #{z ∈ range ρ.Z | 1 < 2 ^ b * meanRate ρ (ρ.level z)}
/-- **Theorem 1 for one signer set with no check.** The row with its top level alone meets the premises of the base. The check may be any test of the piece, and no
claim puts its pass rate near 1. The second line is the ending at continuous errors. -/
def NoCheck : Prop := ∀ ρ κ, Unchecked ρ → Fit (above ρ ρ.Z) κ → (∀ z, κ.p z = rate ρ 130 z) → ∀ pr cp, Earned ρ pr cp →
  ∀ D : Draws (above ρ (cut ρ 130)), D.Near κ → ∀ (U : Type) i w (𝒜 : Attacker D U) q n, Counted D 𝒜 q n →
    let B := front D i (toCounts pr D 𝒜); let Qh := hashes ρ q (pr.cap * n)
    let right (key : ℝ) := onceTerm Qh (pr.cap * n) + guessTerm ρ Qh (pr.cap * n) +
      coreBound κ ρ w Qh key (World.rom.stmsis65 (toTarget D B)) / D.passRate
    chance pr D i cp w 𝒜 ≤ right (keyTerm D w B) ∧ (¬ ρ.stock → chance pr D i cp w 𝒜 ≤ right ((1 + 1 / 2 ^ 14) * continuousTerm D w B))
/-- The sharing without the first k levels of its row. -/
abbrev AnySet.above (G : Sharing) (k : ℕ) : Sharing := { G with ρ := RimeEarned.above G.ρ k }
/-- **Theorem 1 for any signer set with no check.** A test that passes each rest in range runs at Open, as (E2) does. Its term stands beside ε_good, where
proofs/rime-earned.md has it inside the power. The claim only pays for this test: the premise on draws holds the error d₀ at each exponent, where the proof
there, whose Game 4 aborts if a rest fails (E2), needs it on rests in range alone. -/
def AnySet.NoCheck : Prop := ∀ (G : Sharing) κ ℓ, Unchecked G.ρ → Any.Fit (AnySet.above G G.ρ.Z) κ ℓ → (∀ z, κ.p z = rate G.ρ (130 + ℓ) z) →
  (∀ x s, InRange G.ρ x → G.check x s) → ∀ pr cp, Earned G.ρ pr cp →
  ∀ D : Any.Draws (AnySet.above G (cut G.ρ (130 + ℓ))), D.Near κ → ∀ (U : Type) w (𝒜 : AnySet.Attacker D U) q n, AnySet.Counted D 𝒜 q n →
    let B := Any.front D (AnySet.toCounts pr D 𝒜)
    let right (key : ℝ) := drawn G κ.piece (2 ^ ℓ / 2 ^ 275) + Any.bound (G := G) κ ℓ w q (pr.cap * n) key (World.rom.stmsis65 (Any.toTarget D B))
    AnySet.chance pr D true cp w 𝒜 ≤ right (Any.keyTerm D w B) ∧
      (¬ G.stock → AnySet.chance pr D true cp w 𝒜 ≤ right ((1 + 1 / 2 ^ 14) * Any.continuousTerm D w B))
end RimeEarned
