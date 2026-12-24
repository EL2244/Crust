import Glaze.Finer.Game.Main
import Glaze.Finer.JointTest.Nonce.Main
import Glaze.Finer.JointTest.Held.Main
import Glaze.Finer.JointTest.Share.Main
import Glaze.Finer.JointTest.Witness.Toy
import Glaze.Finer.JointTest.Witness.Controls
import Glaze.Finer.JointTest.Witness.Wins
import Glaze.Finer.JointTest.Witness.Smoothing
import Glaze.Finer.Game.Witness.Fits
import Glaze.Finer.JointTest.Witness.Uneven
/-! # Glaze at ML-DSA-65 with cells of 11 bits: the game over an ideal check of scores, and the game on attempts

Names under `Glaze.Game` and `JointTest` are those of the copies in `Glaze/Finer`, not of their sources. -/
namespace Glaze.Finer
open _root_.Glaze

theorem toKeyOnly : _root_.Glaze.Game.ToKeyOnly := _root_.Glaze.Game.toKeyOnly
theorem forgerCounts : _root_.Glaze.Game.ForgerCounts := _root_.Glaze.Game.forgerCounts
theorem exactCovers : _root_.Glaze.Game.ExactCovers := _root_.Glaze.Game.exactCovers
theorem JointTest.forges : _root_.JointTest.Forges := _root_.JointTest.forges
theorem JointTest.forgerCalls : _root_.JointTest.ForgerCalls := _root_.JointTest.forgerCalls
theorem JointTest.ends : _root_.JointTest.Ends := _root_.JointTest.ends
theorem JointTest.failsAtPick : _root_.JointTest.FailsAtPick := _root_.JointTest.failsAtPick
theorem JointTest.forgesNear : _root_.JointTest.ForgesNear := _root_.JointTest.forgesNear
theorem JointTest.mixes : _root_.JointTest.Mixes := _root_.JointTest.mixes
theorem JointTest.paddedNonce : _root_.JointTest.PaddedNonce := _root_.JointTest.paddedNonce
theorem JointTest.imageFlat : _root_.JointTest.ImageFlat := _root_.JointTest.imageFlat
theorem JointTest.cosetMass : _root_.JointTest.CosetMass := _root_.JointTest.cosetMass
theorem JointTest.smoothing : _root_.JointTest.Smoothing := _root_.JointTest.smoothing
theorem JointTest.goodMatrices : _root_.JointTest.GoodMatrices := _root_.JointTest.goodMatrices
theorem JointTest.cellsUniform : _root_.JointTest.CellsUniform := _root_.JointTest.cellsUniform
theorem JointTest.cosetPairs : _root_.JointTest.CosetPairs := _root_.JointTest.cosetPairs
theorem JointTest.checks : _root_.JointTest.Checks := _root_.JointTest.checks
theorem JointTest.looks : _root_.JointTest.Looks := _root_.JointTest.looks
theorem JointTest.fitAdmissible {c : _root_.JointTest.Chal} (h : _root_.JointTest.Fit c) : Admissible 49 44.76 fun i => (c i : ℝ) :=
  _root_.JointTest.Proof.fit_admissible' h
theorem JointTest.share : _root_.JointTest.Share := _root_.JointTest.share
theorem JointTest.Witness.honest_met : _root_.JointTest.Witness.HonestMet := _root_.JointTest.Witness.honest_met
theorem JointTest.Witness.smooth_needed : _root_.JointTest.Witness.SmoothNeeded := _root_.JointTest.Witness.smooth_needed
theorem JointTest.Witness.narrow : _root_.JointTest.Witness.Narrow := _root_.JointTest.Witness.narrow
theorem JointTest.Witness.zeroFails : _root_.JointTest.Witness.ZeroFails := _root_.JointTest.Witness.zeroFails
theorem JointTest.Witness.toyMeets : _root_.JointTest.Witness.ToyMeets := _root_.JointTest.Witness.toyMeets
theorem JointTest.Witness.controlFails : _root_.JointTest.Witness.ControlFails := _root_.JointTest.Witness.controlFails
theorem JointTest.Witness.wins : _root_.JointTest.Witness.Wins := _root_.JointTest.Witness.wins
theorem JointTest.Witness.rounds : _root_.JointTest.Witness.Rounds := _root_.JointTest.Witness.rounds
theorem JointTest.Witness.slowSimulator : _root_.JointTest.Witness.SlowSimulator := _root_.JointTest.Witness.slowSimulator
open Game Finset in
theorem Witness.fits_met : ∀ ρ ∈ rows, ∀ L R rules, ∃ n : Numbers, n.spill = 0 ∧ Setting.Fits ⟨ρ, R, _root_.Glaze.Game.Witness.dealer ρ L, rules, exactly ρ R⟩ n :=
  _root_.Glaze.Game.Witness.fits_met
open Game Finset in
theorem Witness.job_met {Γ : Setting} (h : Γ.ρ ∈ rows) : (∃ S : Finset (_root_.Glaze.Game.Party Γ.ρ), #S = Γ.ρ.T') ∧
    ∀ S, #S = Γ.ρ.T' → Γ.Δ.listed S → ∃ J : Job Γ, J.S = S ∧ J.Fits Γ.ρ.K 1 ∧ 0 < J.B := _root_.Glaze.Game.Witness.job_met h

end Glaze.Finer
