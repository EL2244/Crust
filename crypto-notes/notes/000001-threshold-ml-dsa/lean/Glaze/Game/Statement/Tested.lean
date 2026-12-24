import Glaze.Game.Statement.Untested

/-! # Glaze over the ideal check: the same network against all rules

The network and the least squares of `Statement/Untested` now meet `scheme` itself. With true scores (`ask`) this is the twin of the control on the window,
and with a false score (`lie`) the twin of the control on proofs. The honest member answers only where the true sum lies in the window, or within the slack of its start. The estimate then
falls on a vector that the other pieces and all estimates fix, which the proof of `ToKeyOnly` hands to the forger, and it misses `s₁`. At `T < N` the network did
not hold all estimates, so it learns this vector under all rules. `ReuseRefused` and `ReuseMissed` are the twin of the control on single use.
These claims rest on no lattice problem, and they speak of this one network.
`LandsOnHanded` and `KeyMissed` read the share of admissible challenges through `steers`. By `SteersOften` they hold from `2⁵⁸` pools on, where `KeyShown`
holds too, and `LiarLands` and `LiarMisses` hold from `2⁶³` pools on, which `Playable` reaches. At the measured share of 0.196 the counts are `2⁵²` and `2⁵⁷`. 
Controls and twins meet from `2⁵⁸` pools for the truthful network and from `2⁶³` for the lying one. At fewer pools only the bound on forgery speaks. -/
noncomputable section
namespace Glaze.Game.Untested
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (P : Probe Γ)

/-- All rules. -/
abbrev strict : Duties := ⟨True, True, True⟩
/-- The key less the rest of the honest member, on the first part. -/
def Probe.handed (d : Deal Γ.ρ) : Common.Vec 5 ℝ := (real d.secret - realRest Γ d P.S P.i).1
/-- **With all estimates fixed, the piece that the corrupt parties lack does not enter this vector.** -/
def ReadsNoPiece : Prop := ∀ (Γ : Setting) Qa Qs (P : Probe Γ) d (U : PieceSet Γ.ρ) v, Γ.ρ ∈ rows → P.Fits Qa Qs → U.1 = P.C →
  P.handed ⟨update d.piece U v, d.estimate⟩ = P.handed d
/-- **The rest is not small.** A coefficient of its first part passes one, so its first part is not zero. -/
def RestPasses : Prop := ∀ (Γ : Setting) Qa Qs (P : Probe Γ) r, Γ.ρ ∈ rows → P.Fits Qa Qs → Γ.Δ.Sound r →
  ((given (deal Γ.ρ) Γ.Δ.pass).toOuterMeasure {d | ∀ k, |(realRest Γ d P.S P.i).1 k| ≤ 1}).toReal ≤ r / 2 ^ 1000
/-- The value lies within one of that vector at each place. -/
def Probe.Idle (g : Config (strict.scheme Γ)) (s : Common.Vec 5 ℤ) : Prop :=
  ∃ d : Deal Γ.ρ, (∀ l, (g.state l).2.2.key = d.heldBy l) ∧ ∀ k, |s k - P.handed d k| ≤ 1
/-- A claim for each network within the caps, rotation near Haar and sound dealer. -/
def EachStrict (claim : ∀ (Γ : Setting) (_ : Model (strict.scheme Γ)) (_ : Probe Γ) (_ : ℝ), Prop) : Prop :=
  ∀ Γ Qa Qs (P : Probe Γ) r, Γ.ρ ∈ rows → P.Fits Qa Qs → Γ.R.NearHaar → Γ.Δ.Sound r → Qs ≤ 2 ^ 64 → claim Γ (strict.model Γ Qa Qs) P r
/-- **Varied answers give the handed vector**, on random oracles and on each table. -/
def VariedIdle : Prop := EachStrict fun _ M P r => AllTables fun E =>
  M.adv E P.C (fun l g => pure (Varied l ∧ ¬ P.Idle g (leastSquares l))) (P.network strict (P.ask strict)) ≤ 2⁻¹ ^ 60 + r / 2 ^ 700
/-- **The estimate falls on the handed vector.** -/
def LandsOnHanded : Prop := EachStrict fun Γ M P r => 2 ^ 51 ≤ P.ids.length * steers →
  1 - 2⁻¹ ^ 59 - r / 2 ^ 700 ≤ M.adv (world Γ).env P.C (fun l g => pure (P.Idle g (leastSquares l))) (P.network strict (P.ask strict))
/-- **The network of `KeyShown` misses the key.** -/
def KeyMissed : Prop := EachStrict fun Γ M P r => 2 ^ 51 ≤ P.ids.length * steers →
  M.adv (world Γ).env P.C (M.recovered fun g _ => FirstPart strict g)
    (fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network strict (P.ask strict) x) ≤ 2⁻¹ ^ 59 + r / 2 ^ 699
/-- **A used block is not bound again.** The network of `ReuseShows` gets no difference of two answers, for each number of pools and each `δ`. -/
def ReuseRefused : Prop := EachStrict fun _ M P _ => ∀ δ, AllTables fun E =>
  M.adv E P.C (fun l _ => pure (l ≠ [])) (P.network strict (P.askTwice strict · · · · δ)) = 0
/-- **So it misses the key.** -/
def ReuseMissed : Prop := EachStrict fun _ M P r => ∀ δ, AllTables fun E => M.adv E P.C (M.recovered fun g _ => FirstPart strict g)
  (fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network strict (P.askTwice strict · · · · δ) x) ≤ r / 2 ^ 1000

/-! ## False scores -/
/-- **`lie` is the network of the control on proofs.** -/
def SameLiar : Prop := ∀ (κ : Duties) Γ (P : Probe Γ), ¬ κ.proofs → P.lie κ = P.ask κ
/-- **The check of proofs stops nearly all false scores.** The proof of `j` holds only if the true sum lies within the slack of the start of the window.
Without the check a pool answers as often as steering finds a challenge (`Probes`, `Answers`). -/
def LiarRare : Prop := EachStrict fun Γ M P r => AllTables fun E => M.adv E P.C (fun l _ => pure (l ≠ [])) (P.network strict (P.lie strict)) ≤
  P.ids.length * (0.0073 * Real.exp (-(Γ.ρ.level / 100))) + 2⁻¹ ^ 219 + r / 2 ^ 700
/-- **The answers that remain give the handed vector**, if they are varied, and from many pools. -/
def LiarIdle : Prop := EachStrict fun _ M P r => AllTables fun E =>
  M.adv E P.C (fun l g => pure (Varied l ∧ ¬ P.Idle g (leastSquares l))) (P.network strict (P.lie strict)) ≤ 2⁻¹ ^ 60 + r / 2 ^ 700
def LiarLands : Prop := EachStrict fun Γ M P r => 2 ^ 56 ≤ P.ids.length * steers →
  1 - 2⁻¹ ^ 59 - r / 2 ^ 700 ≤ M.adv (world Γ).env P.C (fun l g => pure (P.Idle g (leastSquares l))) (P.network strict (P.lie strict))
/-- **The lying network misses the key.** -/
def LiarMisses : Prop := EachStrict fun Γ M P r => 2 ^ 56 ≤ P.ids.length * steers →
  M.adv (world Γ).env P.C (M.recovered fun g _ => FirstPart strict g)
    (fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network strict (P.lie strict) x) ≤ 2⁻¹ ^ 59 + r / 2 ^ 699

end Glaze.Game.Untested
