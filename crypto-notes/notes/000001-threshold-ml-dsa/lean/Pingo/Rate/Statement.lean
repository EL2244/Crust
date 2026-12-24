import Pingo.Statement.ContentsWritten
import Pingo.Statement.Programs

/-! # Pingo: how often a dealt key passes the key check

The figures on forgery carry a factor `R` on the advantages, the inverse of the chance that one deal passes the key check in all
active sets. Here the dealer derives `κ` by the program Shape, and `R` is bounded by a number on each row on a ramp (`RampRate`) and on
the row of stock pieces (`StockRate`). The other claims put this number into the figures, with no premise on the rate. With it the
loss is at most 0.766 bit on a ramp and 1.021 bit for stock pieces, and 0.1 bit more at the wider caps (`InBits`). `Statement/Programs`
does the same for signers who draw by the integer programs.

**Model.** The dealers of `Statement/Ramp` and `Statement/Stock`, with exact draws. The rule is lines 1 to 3 of Shape as the proof prints
them, on the integers `D x` for a rest `x`. A part passes if it meets the check in real arithmetic, which is the test of line 4
(`Squares.Shaped`).

**Limits.** The key check of the specification also refuses coefficients above 128 and 32, which `RangedRate` adds. Its test on the size
of `κ` refuses no part that passes (`Squares.Room`). Its sampler and the draws that fail are left out. The specification and
the code have keys on a ramp only, so the row of stock pieces is neither specified nor built. The two rows on coverings keep a free `R`,
and the keys on small families have no claim. `Ramp.program` is the same rule with rounding down, and it agrees on rests.

**Comparison.** In `proofs/pingo.md` the letter `R` counts the key generations among which an adversary can choose, and it multiplies the whole
bound but for the terms that are paid once. No claim bounds this count. The factor here prices only the new deals of an honest dealer. On a ramp `proofs/pingo-check-factor.md` proves a
chance of failure of at most 0.11% to 0.67%, and the bounds here are 3.8% to 11.6%. Of stock keys `proofs/pingo-keys.md` saw 995 of 1,000
pass, and the bound on failure here is 26%. The gap to the measured rates comes from Chernoff's method, from the worst rounding of `κ` and from pricing
uniform coefficients as normal ones. In the claims below `κ` names the arithmetic of the engine and `N` the counts. -/
noncomputable section
namespace Pingo.Rate
open Finset Real
open Common Common.Threshold Coin JointTest Looped Contents

/-- The rule on a ramp, where rests lie on the grid of step `1/(2¹⁰ L)`. -/
def rampRule (ρ : Row) : Shape := shapeRule ρ (1024 * Ramp.scale ρ)
/-- Bounds on `R` in units of `10⁻³`, by `N` and `T'`. -/
def factors : List ((ℕ × ℕ) × ℕ) := [((5, 3), 1058), ((7, 3), 1049), ((7, 5), 1086), ((9, 3), 1039), ((10, 4), 1131), ((10, 7), 1070),
  ((13, 7), 1049), ((13, 9), 1072), ((19, 13), 1066), ((25, 17), 1067)]
/-- The bound for a row on a ramp. Its value on other rows is not read. -/
def factor (ρ : Row) : ℝ := ((factors.lookup (ρ.N, ρ.active)).getD 0 : ℕ) / 1000
/-- The dealer of stock pieces on the complements of all sets of `f` parties. -/
def stockPieces (ρ : Row) : Pieces ρ.N := allSets ρ.N ρ.f (shapeRule ρ ((Icc 1 ρ.active).lcm id : ℕ))

/-- **A deal on a ramp passes with a chance of at least `1/R`**, for a listed `R` of at most 1.131. -/
def RampRate : Prop := ∀ ρ ∈ rows, ρ.key = .ramp →
  1 ≤ (((rampOf ρ).deal ρ (rampRule ρ)).toOuterMeasure {d | AllPass ρ d}).toReal * factor ρ ∧ factor ρ ≤ 1.131
/-- The specification's test of range on a rest. -/
def Ranged (x : Part) : Prop := ∀ p k, |x.rest p k| ≤ if p.val < 5 then 128 else 32
/-- Each part of each active set passes the key check and this test. -/
def AllRanged (ρ : Row) {X : Type} (d : (X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair) : Prop :=
  ∀ A : Finset (Fin ρ.N), #A = ρ.active → ∀ i ∈ A, (d.1.2 i A).Passes ρ ∧ Ranged (d.1.2 i A)
/-- **The same numbers hold with this test.** -/
def RangedRate : Prop := ∀ ρ ∈ rows, ρ.key = .ramp →
  1 ≤ (((rampOf ρ).deal ρ (rampRule ρ)).toOuterMeasure {d | AllRanged ρ d}).toReal * factor ρ
/-- **A deal of stock pieces on the row 5 of 5 passes with a chance of at least `1/1.35`.** -/
def StockRate : Prop := ∀ ρ ∈ rows, ρ.key = .stock → 1 ≤ ((stockPieces ρ).deal.toOuterMeasure {d | AllPass ρ d}).toReal * 1.35

/-- **The figures in bits**, once `R` is counted. -/
def InBits : Prop := ∀ (N : Budget) (ρ : Row) (R x y : ℝ), N.Figures ρ R x y → ∀ b ∈ [((1.131 : ℝ), (0.766 : ℝ)), (1.35, 1.021)], R ≤ b.1 →
  (N.Capped (ρ.T - ρ.f) (min ρ.active (ρ.T - ρ.f)) → x ≤ 2 ^ (-91.6 : ℝ) + 2 ^ b.2 * max y (1 / 2 ^ 192)) ∧
  (N.Capped ρ.T ρ.active → x ≤ 2 ^ (-90.8 : ℝ) + 2 ^ (b.2 + 0.1) * max y (1 / 2 ^ 192))

/-- **`Contents.RampLooped` with a number for `R`**, against MLWE with a rounded secret. -/
def RampRated : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := rampRule ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ (factor ρ) (wholeForgery Γ κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 200) *
    (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) + World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
/-- **`Contents.ContinuousLooped` with this number**, against MLWE with continuous errors. -/
def ContinuousRated : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N))
  (a : ℝ × ℝ) (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := rampRule ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → 0 < a.1 → a.1 ≤ 7.2 → 0 < a.2 → a.2 ≤ 1.475 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ (factor ρ) (wholeForgery Γ κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 14) *
    (mlweC a (normalForm (K.rounded U a (accepting B))) + World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))

/-- **`Contents.StockLoopedSized` with the number 1.35**, against the two problems of ML-DSA-65. No corrupt party holds the piece `x`. -/
def StockRated : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C : Finset (Fin ρ.N)) (x : Sets ρ.N ρ.f)
  (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := stockPieces ρ
  Ample ρ k n → ρ.key = .stock → C ⊆ x.1 →
  let Γ := design ρ h Scores.printed Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forgerLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ 1.35 (wholeForgery Γ κ C A - 1 / 2 ^ 122) (World.rom.mlwe65 (planting K C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo.Rate
