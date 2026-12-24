import Pingo.Rate.Statement.Programs
import Pingo.Refused.Statement

/-! # Pingo: the joined bound for any number of hash calls

The figures of `Statement/Sized` hold up to `2¹²⁸` calls of oracles, while the level of ML-DSA-65 is read near `2¹⁸⁶` calls. Here the count `q` is free, and
the terms that read it stand in the bound, at `Q = q + 2¹⁰⁷`. The caps on the other moves are those of `Budget.Capped`. The claims join the
integer programs, the engine, forgery counted at complete contents and the tilted draw as a loop. `Ranged` and `Stock` add the numbers for the rate and the win
that no command to move the key can void (`Refused/Statement`). At the caps that count all signers as honest, a forger wins with chance at most
`2⁻¹²³ + Q/2²⁵⁰ + 6 Q²/2⁵¹² + 2^{-90.756} + 2^{0.732} R (max(y, 2⁻¹⁹²) + Q²/2⁵¹³)`. The models and the other limits of `Programs/Statement` and
`Rate/Statement` apply. The step to the published form of SelfTargetMSIS is not in the bound. Its term is about `q²/2³⁸⁴`, which is `2⁻¹²` at `2¹⁸⁶` calls and gives nothing from `2¹⁹²` on. -/
noncomputable section
namespace Pingo
open Finset Real
open Common Common.Threshold Coin JointTest Looped

/-- The counts of the moves that call no oracle. -/
def Budget.quiet (N : Budget) : Budget := { N with q := 0 }
/-- The figures for the chance `x` and the advantages `y`, with the terms in the number of calls written out. -/
def Budget.AnyCalls (N : Budget) (ρ : Row) (R x y : ℝ) : Prop := let Q : ℝ := N.q + 2 ^ 107
  N.quiet.Figures ρ R ((x - (1 / 2 ^ 123 + Q / 2 ^ 250 + 6 * Q ^ 2 / 2 ^ 512)) / 2 ^ (0.044 : ℝ)) (max y (1 / 2 ^ 192) + Q ^ 2 / 2 ^ 513)

namespace Calls
open Rate Refused
/-- **`Programs.Whole` for any number of calls.** -/
def Whole : Prop := ∀ (Γ : Family) (D : ℤ) vec (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget)
  (k n : ℕ), Γ.Programmed D vec C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) → κ.Fit →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Covers A → Ample Γ.row k n →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (fixedLooped C h some (relay C A) N.relayed (2 ^ 18) k n) ≤ y →
  N.AnyCalls Γ.row R (Contents.wholeForgery Γ κ C A) y
/-- **On the ten rows on a ramp, with the specification's test of range**, against MLWE with continuous errors and SelfTargetMSIS. -/
def Ranged : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) (some : 0 < ρ.active)
  (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := rampRule ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f →
  let Γ := coded ρ h (1024 * Ramp.scale ρ) Pair ((given (K.deal ρ shape) (AllRanged ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (relay C ((whole κ).swap.run A)) N.relayed (2 ^ 18) k n
  N.AnyCalls ρ (factor ρ) (strictWhole κ C A) ((1 + 2⁻¹ ^ 14) *
    (Ramp.advantage U Ramp.premise (accepting B) + World.rom.stmsis65 (solving (K.blind U) B)))
/-- **On the row of stock pieces**, against the two problems of ML-DSA-65. No corrupt party holds the piece `x`. -/
def Stock : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C : Finset (Fin ρ.N)) (x : Sets ρ.N ρ.f)
  (some : 0 < ρ.active) (N : Budget) (k n : ℕ), let K := stockPieces ρ
  Ample ρ k n → ρ.key = .stock → C ⊆ x.1 →
  let Γ := coded ρ h ((Icc 1 ρ.active).lcm id : ℕ) Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (ownParts Γ C ()) some (relay C ((whole κ).swap.run A)) N.relayed (2 ^ 18) k n
  N.AnyCalls ρ 1.35 (strictWhole κ C A)
    (World.rom.mlwe65 (planting K C x (accepting B)) + World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
/-- **In bits.** For `R` at most 1.131, as on a ramp, and up to `2²⁰⁰` calls, the chance is at most `2^{-90.7} + q/2²⁴⁹ + 2^{0.91} max(y, 2⁻¹⁹²)`. -/
def InBits : Prop := ∀ (N : Budget) (ρ : Row) (R x y : ℝ), N.AnyCalls ρ R x y → R ≤ 1.131 → N.q ≤ 2 ^ 200 → N.quiet.Capped ρ.T ρ.active →
  x ≤ 2 ^ (-90.7 : ℝ) + N.q / 2 ^ 249 + 2 ^ (0.91 : ℝ) * max y (1 / 2 ^ 192)
end Calls
end Pingo
