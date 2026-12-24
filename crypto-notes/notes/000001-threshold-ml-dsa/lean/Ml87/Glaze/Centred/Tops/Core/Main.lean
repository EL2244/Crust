import Ml87.Glaze.Centred.Game.Main
import Ml87.Glaze.Centred.JointTest.Share.Main
import Ml87.Glaze.Centred.JointTest.Witness.Toy
import Ml87.Glaze.Centred.JointTest.Witness.Controls
import Ml87.Glaze.Centred.JointTest.Witness.Wins
import Ml87.Glaze.Centred.Game.Witness.Fits
import Ml87.Glaze.Centred.JointTest.Proof.Published
import Ml87.Glaze.JointTest.Witness.Uneven
-- A copy of `Glaze.Centred.Tops.Core.Main` at the constants of ML-DSA-87.
/-! # Glaze at ML-DSA-87 with the centred row: the game over an ideal check of scores, and the game on attempts

Names under `_root_.Glaze.Game` and `_root_.JointTest` are those of the copies in `Ml87/Glaze/Centred`, not of their sources. -/
namespace Ml87.Glaze.Centred
open _root_.Glaze

theorem toKeyOnly : _root_.Glaze.Game.ToKeyOnly := _root_.Glaze.Game.toKeyOnly
theorem forgerCounts : _root_.Glaze.Game.ForgerCounts := _root_.Glaze.Game.forgerCounts
theorem exactCovers : _root_.Glaze.Game.ExactCovers := _root_.Glaze.Game.exactCovers
theorem JointTest.forges : _root_.JointTest.Forges := _root_.JointTest.forges
theorem JointTest.forgerCalls : _root_.JointTest.ForgerCalls := _root_.JointTest.forgerCalls
theorem JointTest.ends : _root_.JointTest.Ends := _root_.JointTest.ends
theorem JointTest.endsPublished : _root_.JointTest.EndsPublished := _root_.JointTest.Proof.endsPublished
theorem JointTest.failsAtPick : _root_.JointTest.FailsAtPick := _root_.JointTest.failsAtPick
theorem JointTest.forgesNear : _root_.JointTest.ForgesNear := _root_.JointTest.forgesNear
theorem JointTest.fitAdmissible {c : _root_.JointTest.Chal} (h : _root_.JointTest.Fit c) : Admissible 60 54.9 fun i => (c i : ℝ) :=
  _root_.JointTest.Proof.fit_admissible' h
section Steering
open Common Common.KeyOnly _root_.JointTest _root_.JointTest.Proof
variable (R : _root_.JointTest.Rules) (k : Public) (x shift : Pad 11) (c : Fin 64 → Chal)
/-- Lemma N2 (b) to (d) of proofs/glaze-centred.md, for all rules and both widths of cells. The 64 inputs differ. -/
theorem JointTest.distinctInputs : Function.Injective (R.high k x) := high_injective R k x
/-- For a uniform image, a given string is rarely an input. -/
theorem JointTest.freshInputs (s : High) : mean inside (fun w => ind (∃ j, R.high k (cellsAt R.ten w + shift) j = s)) ≤ 1 / 2 ^ 7000 :=
  (inside_cells R.ten shift fun x y e => by rw [high_congr _ _ e]).trans_le (high_rare R k s)
/-- The pick is void exactly if no challenge is admissible. -/
theorem JointTest.voidPick : R.pick k x c = none ↔ ∀ j, ¬ Fit (c j) := pick_none R k
/-- An admissible first challenge is picked for at least one image in sixteen. -/
theorem JointTest.firstPick (h : Fit (c 0)) : 1 / 16 ≤ mean inside fun w => ind (R.pick k (cellsAt R.ten w + shift) c = some 0) :=
  (inside_low R.ten shift).ge.trans (mean_ind_mono _ fun _ _ e => pick_first R k e h)
end Steering
open Common Game _root_.JointTest in
/-- Lemma N4 of proofs/glaze-centred.md, in part: at each row a factor of `𝒬` is a pair with independent Gaussian coefficients of three widths, given its image. -/
theorem cosetThree {ρ : Row} (h : ρ ∈ rows) (A : Mat) (x : Pair) (κ c t y) :
    given (around ρ.dev ρ.devZero (-shifted c ((ρ.D : ℝ)⁻¹ • real x))) (image A · = t) (parts y) =
      onCoset (images A) ((ρ.checked x κ).party fun k => c k) t y := Prem.coset_apply h t y
theorem JointTest.share : _root_.JointTest.Share := _root_.JointTest.share
theorem JointTest.Witness.honest_met : _root_.JointTest.Witness.HonestMet := _root_.JointTest.Witness.honest_met
theorem JointTest.Witness.smooth_needed : _root_.JointTest.Witness.SmoothNeeded := _root_.JointTest.Witness.smooth_needed
theorem JointTest.Witness.toyMeets : _root_.JointTest.Witness.ToyMeets := _root_.JointTest.Witness.toyMeets
theorem JointTest.Witness.controlFails : _root_.JointTest.Witness.ControlFails := _root_.JointTest.Witness.controlFails
theorem JointTest.Witness.wins : _root_.JointTest.Witness.Wins := _root_.JointTest.Witness.wins
theorem JointTest.Witness.rounds : _root_.JointTest.Witness.Rounds := _root_.JointTest.Witness.rounds
theorem JointTest.Witness.slowSimulator : _root_.JointTest.Witness.SlowSimulator := _root_.JointTest.Witness.slowSimulator
open Game Finset in
theorem Witness.fits_met : ∀ ρ ∈ rows, ∀ L size R rules, (Game.Witness.dealer ρ L size).OnRows → ∃ n : Numbers, n.spill = 0 ∧
    Setting.Fits ⟨ρ, R, _root_.Glaze.Game.Witness.dealer ρ L size, rules, fun t => exactly (ρ.sized (size t)) R⟩ n :=
  _root_.Glaze.Game.Witness.fits_met
open Game Finset in
theorem Witness.job_met {Γ : Setting} (hs : Γ.Δ.OnRows) : (∀ t, ∃ S : Finset (_root_.Glaze.Game.Party Γ.ρ), #S = (Γ.row t).T') ∧
    ∀ S r, #S = (Γ.row r).T' → Γ.Δ.listed S r → ∃ J : Job Γ, J.S = S ∧ J.B.row = r ∧ J.Fits J.B.K 1 ∧ 0 < J.B.blocks :=
  _root_.Glaze.Game.Witness.job_met hs

end Ml87.Glaze.Centred
