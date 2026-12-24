import HelpedWhiteout.Statement.Rows
import Flurry.Statement.OneSample
/-! # The row on rung 3: MLWE with a rounded secret

A larger budget leaves the key a second width under 2, which holds no stock secret. The bound then rests on `mlweR`, MLWE whose secret is a rounded
continuous Gaussian of the widths that are left, with the fraction shown. This is an assumption of its own for each pair of widths, and no
claim here relates it to ML-DSA-65's MLWE. The game, the simulator and the other reductions are those of `Bound`, and the factor 1.61 goes.

The distinguisher is `Flurry.Machine.lift`, the probability with which a sampler accepts that runs the player once, keeps one real vector and
draws `H` as it is read. It is a formula in exact arithmetic and no program, so the claims have content for classical adversaries only, and
precision and work are not priced. `Flurry.OnGrid` and `Ladder.RoundedSecret` ask for widths of 2 or more, and do not apply. -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Finset ShortLived
variable {G : Setting} {w : ℕ}
namespace Rounded
/-- The premise `Nonces.Keeps`, for any positive widths `a`. -/
def Leaves (ρ : Flurry.Row) (π1 π2 a1 a2 : ℝ) : Prop := (2 < ρ.σ1 ∧ 2 < ρ.σ2) ∧ (0 < a1 ∧ 0 < a2 ∧ 0 < π1 ∧ 0 < π2) ∧
  (4 ≤ π1 ^ 2 - a1 ^ 2 ∧ 4 ≤ π2 ^ 2 - a2 ^ 2) ∧
  ρ.B / (ρ.σ1 ^ 2 - 4) < 1 / a1 ^ 2 - 1 / π1 ^ 2 ∧ ρ.B / (ρ.σ2 ^ 2 - 4) < 1 / a2 ^ 2 - 1 / π2 ^ 2
/-- The lattice terms for `n` calls, given the terms of MLWE and of the ideal game. -/
def nonceTerms (η : ℝ) (n : ℕ) (key last : ℝ) : ℝ :=
  Real.exp (n / 2 ^ 97) * (n * η + Flurry.rounding n * (key + Flurry.rounding n * last))
/-- **The key hides.** The distinguisher is measurable and at most 1, as `mlweR` asks. -/
def Hidden : Prop := ∀ (I : Type) (ρ : Flurry.Row) π1 π2 a1 a2 η, Leaves ρ π1 π2 a1 a2 → Nonces.Even ρ η →
  ∀ (D : Nonces.Player I Prop) (n : ℕ), (∀ A t, Law.Calls Sum.isRight (D A t) n) →
  let F := (Nonces.machine ρ π1 π2 a1 a2).lift (Nonces.deferred ρ D)
  Nonces.chance ρ π1 π2 D ≤ nonceTerms η n (mlweR a1 a2 F) (Nonces.ideal ρ π1 π2 D) ∧
    (∀ A b, Measurable (F A · b)) ∧ ∀ A f b, F A f b ≤ 1
/-- **To MLWE with a rounded secret.** The key's vector is the sample plus an image that the sampler draws around the fraction. -/
def toKey (a1 a2 : ℝ) (B : Sessions.Caller G w) :=
  (Nonces.machine G.row G.π1 G.π2 a1 a2).lift (Nonces.deferred G.row (Sessions.player Sessions.won B))
def lattice (η a1 a2 : ℝ) (n : ℕ) (B : Sessions.Caller G w) : ℝ :=
  nonceTerms η n (mlweR a1 a2 (toKey a1 a2 B)) (World.rom.stmsis65 (Sessions.toSis B))
def Meets (G : Setting) (eS η a1 a2 : ℝ) : Prop := G.Fit eS ∧ Leaves G.row G.π1 G.π2 a1 a2 ∧ Nonces.Even G.row η
/-- **Unforgeability** against a classical adversary with `q` oracle calls, with the small terms of `HelpedWhiteout.Unforgeable`. -/
def Unforgeable : Prop := ∀ (G : Setting) eS η a1 a2, Meets G eS η a1 a2 → ∀ (w q qS : ℕ) (𝒜 : Adversary G w),
  Sends Move.isAsk 𝒜 qS → (∀ i, Law.Calls Move.isAsk (𝒜 i) q) → let n := requests G qS; let Q : ℝ := hashes G q qS w
  odds 𝒜 Wins ≤ twinTerm 𝒜 + ((Q + G.N * qS) / 2 ^ 256 + 4 * Q ^ 2 / 2 ^ 512 + 2 * Q * n / 2 ^ 384) +
    (1 + eS) ^ (n + 1) * (1 / 2 ^ 500 + Q * n / 2 ^ 486 + lattice η a1 a2 n (front 𝒜))

/-! ## The row -/
open Rows
/-- The sum of all pieces has the widths 117,000 and 18,000, and the key has the weights `(1, 5)` and `(1)`, so the widths 65.3 and 12.8. -/
def first (m : ℕ) : List ℕ := weights ((25 * 117000 ^ 2 - 4096 * 49 * 26) / (4096 * m))
def second (m : ℕ) : List ℕ :=
  weights ((12 * (25 * 18000 ^ 2 - 4096 * 49) - 25 * m * 4 ^ (23 - bits m)) / (12 * 4096 * m))
/-- The largest `B` with `B/(σ² - 4) < 1/a² - 1/π²` in both parts, for `a = (8.48, 1.299)` and `π² = (26, 1) · 4096/25`. -/
def budget (m : ℕ) : ℕ := min (((4096 * squares (first m) - 100) * 4089775 - 1) / (25 * 299147264))
  (((4096 * squares (second m) - 100) * 4053814975 - 1) / (25 * 6911594496))
def setting (N T f m most : ℕ) (C : Finset (Fin N)) (pick : Mat → Vec 6 Fq → ZMod 512 × Fin 16) : Setting where
  N := N; T := T; f := f; m := m; p := 2 ^ 20 - 3; P := 640; most := most
  b := bits m; B := budget m; coins := 4096 * (5 * (first m).length + 6 * (second m).length); prime := (by norm_num); C := C
  π1 := Draw.spread [1, 5]; π2 := Draw.spread [1]; σ1 := Draw.spread (first m); σ2 := Draw.spread (second m)
  key := Draw.pair [1, 5] [1]
  draw v := (polys v 0 (first m) 5, polys v (1280 * (first m).length) (second m) 6)
  pick := pick
/-- **The row meets the premises,** with the budgets that the specification prints. -/
def RowFits : Prop :=
  (∀ N T f m most C pick, #C ≤ f → f < T → N ≤ 128 → 2 ≤ m → m ≤ 128 →
    Meets (setting N T f m most C pick) (1 / 2 ^ 77) (1 / 2 ^ 220) 8.48 1.299) ∧
  [3, 5, 13, 19, 25, 50, 100].map budget = [62379012, 37421646, 14387789, 9843718, 7482714, 3740016, 1869227]
/-- **The bound in numbers,** for classical adversaries under static corruption, at the counts of `Rows.Figures` and up to 128 makers, in the runs
that it covers. Beside
MSIS, a win costs MLWE with a rounded secret of widths 8.48 and 1.299 and ML-DSA-65's SelfTargetMSIS at the factor 1.001, and `2^-127`. -/
def Figures : Prop := ∀ N T f m most C pick, #C ≤ f → f < T → N ≤ 128 → 2 ≤ m → m ≤ 128 → let G := setting N T f m most C pick
  ∀ (w q qS : ℕ) (𝒜 : Adversary G w), Sends Move.isAsk 𝒜 qS → (∀ i, Law.Calls Move.isAsk (𝒜 i) q) →
  hashes G q qS w ≤ 2 ^ 128 → requests G qS ≤ 2 ^ 64 → odds 𝒜 Wins ≤ twinTerm 𝒜 +
    1.001 * (mlweR 8.48 1.299 (toKey 8.48 1.299 (front 𝒜)) + World.rom.stmsis65 (Sessions.toSis (front 𝒜))) + 1 / 2 ^ 127
end Rounded
end HelpedWhiteout
