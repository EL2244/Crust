import Ml87.Glaze.Centred.Game.Statement.Series
import Ml87.Glaze.Groups.Statement.Draws
-- A copy of `Ml87.Glaze.Joined.Statement.Fixed` for keys on small groups.
/-! # The joined form with samplers in fixed point

Sections 3 and 5 of specs/glaze-joined.md, with Table 9 of proofs/glaze.md, lemma A4 (b) and section 8 of proofs/glaze-joined.md. `Line.Meets` and `Trier.Meets` are the tables of precisions, `Priced` and
`TestPriced` their prices, and `Line.programs` and `Trier.printed` the printed programs, which meet them. The table allows `n₀` the divergence `2^-81.05`, where
proofs/glaze-groups.md has `2^-81.1`. Words, series, the model and the departures from these files are those of
`Centred/Game/Statement/Fixed` and `Series`. The programs of the test are copied by hand from code/glaze/joined/src/short.rs, since the specification gives their precision alone. Integers have no bound. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped Matrix
variable {Γ : Setting} {ρ : Row} {R : Rotation}

/-! ## The table for an attempt -/
/-- The draws of a signer with these programs. No entry is refused. -/
def signing (P : RowRoutine ρ R) : LineDraws R where
  Fixed := P.Fixed
  Latent := P.Latent
  listed κ := do
    let f := P.fix (← each 257 fun _ => normalWord)
    pure (⟨κ, fun t => round (2 ^ 12 * P.direction f t), 1, ← Common.unif _, ← Common.unif _⟩, f)
  committed A x p w := do
    let g := P.draw p.2 w.1.word (p.1.shell w) (← Common.unif _)
    let y ← programNonce (images A) P.base (P.centre x p.1.κ g) (P.keep x p.1.κ g)
    pure ((round (2 ^ 10 * P.radius g), g), parts y)
  scored _ κ g c := (fun z => round (P.units κ g c z)) <$> normalWord
/-- `M Σ₀ Mᵀ = Σ₀ - (1 + t) X κ⁻² Xᵀ`, and `M` stretches by at most 6.2. -/
def Line.Fills (L : Line) (x : Pair) (κ : Fin 128 → ℤ) (M : Matrix (Fin (15 * 256)) (Fin (15 * 256)) ℝ) : Prop :=
  let K := L.checked x κ; let X := (K.party 0).lift
  M * K.cov₀ * Mᵀ = K.cov₀ - X * Xᵀ ∧ ∀ v : Fin (15 * 256) → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ 6.2 ^ 2 * ∑ i, v i ^ 2
/-- **Table 9 on a line**, with the bound `e` on the centres. Centre and score are those of the widened latent. -/
structure Line.Meets (L : Line) (P : RowRoutine L.toRow R) (e : ℝ) : Prop where
  direction : ∀ z, Game.Long z → ‖P.direction (P.fix z) - directionAt z‖ ≤ 2⁻¹ ^ 75
  radius : ∀ f ω, ∀ s < 63, ∀ u, |P.radius (P.draw f ω s u) - radiusAt s u| ≤ 2⁻¹ ^ 64
  base : renyi 16384 P.base (gaussVec L.devs) ≤ .ofReal (Real.exp (16383 * 2 ^ (-81.05 : ℝ)))
  keyed : ∀ x κ, L.Passes x κ → ∃ M, L.Fills x κ M ∧ ∀ z ω, ∀ s < 63, ∀ u, Game.Long z →
    let g := P.draw (P.fix z) ω s u; let g' := radiusAt s u • R.exact ω (directionAt z)
    (∀ n ∈ P.base.support, L.Regular x n → (∀ i, JointTest.Keeps (P.centre x κ g n i) (P.keep x κ g n i)) ∧
      ∑ i, (P.centre x κ g n i - (((L.checked x κ).party 0).lift *ᵥ (Party.head (√(1 + L.t) • g')).ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ e ^ 2) ∧
    ∀ c, Fit c → |P.score κ g c - L.widened x κ c g'| ≤ 2⁻¹ ^ 65 ∧ ∀ v : Word 192, v.Kept → ∃ z',
      |z' - normalAt v| ≤ 2⁻¹ ^ 78 ∧ |P.units κ g c v - (P.score κ g c + 2⁻¹ ^ 14 * z' - 2⁻¹ ^ 29) / unit| ≤ 2⁻¹ ^ 56
/-- The divergence of order `2¹⁴` for one attempt of one party, where `n₀` costs up to `2^-81.05`. -/
def drawPrice (e : ℝ) : ℝ := 1.004 * 64 * (e + 2 ^ (-47.2 : ℝ)) ^ 2 + 1.05 * 2⁻¹ ^ 81
/-- **Lemma 11 for one attempt on a line**, at this price. -/
def Priced : Prop := ∀ L ∈ lines, ∀ R (P : RowRoutine L.toRow R) e, 0 ≤ e → e ≤ 2⁻¹ ^ 42 → L.Meets P e → (signing P).Near L (2⁻¹ ^ 209) 16384 (drawPrice e)

/-! ## The table for a trial -/
/-- The free parts of the programs of a trial: the centre of an entry of `y` at a word, the chance to keep a value of the table there, and the verdict. -/
structure Trier where (centre : Word 192 → ℝ) (keep : Word 192 → ℤ → ℝ) (verdict : (Fin 70 → ℤ) → (Fin 70 → ℤ) → PMF Bool)
def Trier.tester (T : Trier) : Tester := ⟨each 70 fun _ => do let x ← normalWord; rounded (T.centre x) (T.keep x), T.verdict⟩
/-- **The premises of lemma A4 (b)**, where each verdict has at most `1 + η` times its exact chance. -/
structure Trier.Meets (T : Trier) (η : ℝ) : Prop where
  centre : ∀ x : Word 192, x.Kept → |T.centre x - √(7873920 ^ 2 - 16 ^ 2) * normalAt x| ≤ 2⁻¹ ^ 55 ∧ JointTest.Keeps (T.centre x) (T.keep x)
  verdict : ∀ y z b, T.verdict y z b ≤ .ofReal (1 + η) * keeps y z b
/-- **Lemma A4 (b)**, against exact draws. At `η = 2⁻⁸⁸` the price lies under the `2^-87.3` of proofs/glaze-joined.md. -/
def TestPriced : Prop := (∀ (T : Trier) η, 0 ≤ η → T.Meets η → T.tester.Near 16384 (70.4 * 2⁻¹ ^ 95 + η)) ∧ 70.4 * 2⁻¹ ^ 95 + 2⁻¹ ^ 88 ≤ (2 : ℝ) ^ (-87.3 : ℝ)
/-- The list and its rows, in the form that `Routine` reads. -/
abbrev Dealer.rows (Δ : Dealer ρ) : Game.Dealer ρ := ⟨0, Δ.shape, fun _ => True, Δ.listed, Δ.size⟩
/-- Programs for each row and for the test. -/
def sampling (P : Routine Γ.Δ.rows Γ.R) (T : Trier) : Draws Γ.R :=
  ⟨P.Fixed, P.Latent, fun t => (signing (P.row t)).listed, fun t => (signing (P.row t)).committed, fun t => (signing (P.row t)).scored, T.tester⟩

/-! ## The printed programs -/
namespace Line
variable (L : Line)
open Spec
/-- The score of section G6 on the scale `S`, in nats at 80 bits, with `1/S` at 126 bits. -/
def padded (κ : Fin 128 → ℤ) (g : Fin 257 → ℤ) (c : Chal) : ℤ :=
  let f := L.follow; let inverse : ℤ := ln126 * f.m₀ / (6 * 2 ^ 21); let k := polyMul (selfAdjoint κ) c
  let sum := ∑ t, k t * g t.castSucc + nearest (((f.b ^ 2 - ∑ t, k t ^ 2) * 2 ^ 160).sqrt * g (Fin.last 256)) 80 + nearest (f.b ^ 2 * 2 ^ 32 * inverse) 79
  (-nearest (sum * inverse) 126)
/-- The widened score, for the radius at 64 bits and the latent at 80. -/
def wider (κ : Fin 128 → ℤ) (g : ℤ × (Fin 257 → ℤ)) (c : Chal) : ℤ := L.padded κ g.2 c + L.follow.lift - ms (ms (g.1 * 2 ^ 16) g.1 64) L.follow.halfT 96
/-- The centre. Each coefficient of `κ⁻¹` on the scale `S'` takes the factor root96. -/
def centre (σ : Series) (x : Pair) (κ : Fin 128 → ℤ) (g : Fin 257 → ℤ) : Nonce → Fin (15 * 256) → ℤ :=
  Spec.centre L.toRow x (fun t => ms (σ.inverse x κ t) L.follow.root96 96) (σ.phi x κ) g
/-- The printed programs of a signer. -/
def programs (σ : Series) : RowRoutine L.toRow .spec := { Game.programs L.toRow σ with
  centre x κ g n i := L.centre σ x κ g.2 n i / 2 ^ 64
  keep x κ g n i v := σ.keep (L.centre σ x κ g.2 n i) v / 2 ^ 64
  score κ g c := L.wider κ g c / 2 ^ 80
  units κ g c v := Spec.inUnits (L.wider κ g c) (σ.normal v) / 2 ^ 56 }
/-- The precision of the series, with `κ⁻¹` and `φ` on the scale `S'`. -/
structure Sharp (σ : Series) : Prop where
  normal : ∀ x : Word 192, x.Kept → |σ.normal x / 2 ^ 80 - normalAt x| ≤ 2⁻¹ ^ 78
  radius : ∀ s < 63, ∀ u, |σ.radius s u / 2 ^ 64 - radiusAt s u| ≤ 2⁻¹ ^ 64
  keep : ∀ c : ℤ, JointTest.Keeps (c / 2 ^ 64) fun v => σ.keep c v / 2 ^ 64
  key : ∀ x κ, L.Passes x κ → ∀ j, let K := L.checked x κ; let k := (value K.kappa j).re
    ‖k * value (fun t => L.D * σ.inverse x κ t / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 77 ∧
    ‖(k ^ 2 * (1 + √(1 - K.load j / k ^ 2)) : ℝ) * value (fun t => L.D * σ.phi x κ t / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 65
/-- `κ⁻¹/D` and `φ/D` at 96 bits, as in `Spec.shape` with invS' for `1/S`. -/
def shape (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) (x : Pair) (κ : Fin 128 → ℤ) : (Fin 256 → ℤ) × (Fin 256 → ℤ) :=
  let load := weighed L.toRow x (flat x) (L.D ^ 2)
  let k (t : Fin 256) := nearest (selfAdjoint κ t * 2 ^ 40 * L.follow.inverse) 70
  let inverse := inverted k (reciprocal k); let square := Spec.wide inverse inverse
  let b := less 1 (Spec.wide load square); let s := less 1 (-Spec.wide b (rooted b (root b)))
  let scaled (a : Fin 256 → ℤ) (t : Fin 256) := if L.D = 1 then a t else nearest (a t * (2 ^ 96 / L.D)) 96
  (scaled inverse, scaled (Spec.wide square (inverted s (reciprocal s))))
/-- The series of the reference code. -/
def series (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) : Series :=
  ⟨Spec.normal, Spec.radius, Spec.keep, fun x κ => (L.shape reciprocal root x κ).1, fun x κ => (L.shape reciprocal root x κ).2⟩
end Line
namespace Trier
/-- The exponent `e` at 100 bits, from `‖z‖² - ‖y‖²`, and `2^-f` at 120 bits by 28 terms of a series. -/
def exponent (gap : ℤ) : ℤ := max (ms (gap * 2 ^ 14) 16605880064005514135954460904090 64 + 3423214029581706102431583160434 - 16) 0
def power (f : ℤ) : ℤ := let t := ms (f * 2 ^ 20) 58966440806378323534486035691038621099 126
  (List.range 28).foldl (fun a (i : ℕ) => 2 ^ 120 - ms (ms t a 120) (2 ^ 120 / (28 - i)) 120) (2 ^ 120) + 2 ^ 10
/-- The coin: the lowest `⌊e⌋` of 128 bits are zero, and the top 120 of 128 more lie under the power of the fraction. -/
def coin (e : ℤ) : PMF Bool := do
  let u ← Common.unif (Word 128); let v ← Common.unif (Word 128)
  pure (u.val % 2 ^ min (e / 2 ^ 100).toNat 128 = 0 ∧ (v.val / 2 ^ 8 : ℕ) < power (e % 2 ^ 100))
/-- The printed programs of a trial, on the series for normal values and for the rounding. -/
def printed : Trier :=
  let centre (x : Word 192) : ℤ := ms (((7873920 ^ 2 - 256) * 2 ^ 192 : ℤ).sqrt) (Spec.normal x) 112
  ⟨fun x => centre x / 2 ^ 64, fun x v => Spec.keep (centre x) v / 2 ^ 64, fun y z => (coin (exponent (∑ j, z j ^ 2 - ∑ j, y j ^ 2))).map fun b => b ∧ Within z⟩
end Trier
/-- **The printed programs meet the table**, on all sharp series. -/
def ProgramsMeet : Prop := ∀ L ∈ lines, ∀ σ, L.Sharp σ → L.Meets (L.programs σ) (2 ^ (-44.4 : ℝ))
/-- **The series and the Newton steps of the code are sharp**, from starting values of 21 bits. -/
def SeriesSharp : Prop := ∀ L ∈ lines, ∀ reciprocal root, Starts reciprocal root → L.Sharp (L.series reciprocal root)
/-- **The programs of the test meet their table.** -/
def TestMeets : Prop := Trier.printed.Meets (2⁻¹ ^ 94)
/-- The programs of the code at the line of each number, and for the test. -/
def coded (line : ℕ → Line) (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) : Draws .spec :=
  let P (t : ℕ) := signing ((line t).programs ((line t).series reciprocal root))
  ⟨Fin 257 → ℤ, ℤ × (Fin 257 → ℤ), fun t => (P t).listed, fun t => (P t).committed, fun t => (P t).scored, Trier.printed.tester⟩

end Glaze.Game.Joined
