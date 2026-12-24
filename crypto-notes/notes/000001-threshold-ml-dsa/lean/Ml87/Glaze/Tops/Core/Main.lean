import Ml87.Glaze.Game.Main
import Ml87.Glaze.JointTest.Nonce.Main
import Ml87.Glaze.JointTest.Held.Main
import Ml87.Glaze.JointTest.Share.Main
import Ml87.Glaze.JointTest.Witness.Toy
import Ml87.Glaze.JointTest.Witness.Controls
import Ml87.Glaze.JointTest.Witness.Wins
import Ml87.Glaze.JointTest.Witness.Smoothing
import Ml87.Glaze.Game.Witness.Fits
import Ml87.Glaze.JointTest.Proof.Published
import Ml87.Glaze.Common.Ladder.Witness.OneOracle
import Ml87.Glaze.JointTest.Witness.Uneven
/-! # Glaze at ML-DSA-87: the game over an ideal check of scores, the game on attempts, and the published form of SelfTargetMSIS

Names under `_root_.Glaze`, `_root_.JointTest` and `Common` are those of the copies in `Ml87/Glaze`, not of their sources. -/
namespace Ml87.Glaze
open _root_.Glaze

theorem toKeyOnly : Game.ToKeyOnly := Game.toKeyOnly
theorem toLattices : Game.ToLattices := Game.toLattices
theorem forgerCounts : Game.ForgerCounts := Game.forgerCounts
theorem exactCovers : Game.ExactCovers := Game.exactCovers
theorem JointTest.forges : _root_.JointTest.Forges := _root_.JointTest.forges
theorem JointTest.forgerCalls : _root_.JointTest.ForgerCalls := _root_.JointTest.forgerCalls
theorem JointTest.ends : _root_.JointTest.Ends := _root_.JointTest.ends
theorem oneOracle : Common.Ladder.OneOracle := Common.Ladder.oneOracle
theorem uniformBall : Common.Ladder.UniformBall := Common.Ladder.uniform_ball
theorem published : Common.Ladder.Published := Common.Ladder.published
theorem JointTest.endsPublished : _root_.JointTest.EndsPublished := _root_.JointTest.Proof.endsPublished
theorem OneOracle.wins : Common.Ladder.Wins := Common.Ladder.wins
theorem OneOracle.guessing : Common.Ladder.Guessing := Common.Ladder.guessing
theorem OneOracle.unequal : Common.Ladder.Unequal := Common.Ladder.unequal
theorem JointTest.failsAtPick : _root_.JointTest.FailsAtPick := _root_.JointTest.failsAtPick
theorem JointTest.forgesNear : _root_.JointTest.ForgesNear := _root_.JointTest.forgesNear
theorem JointTest.mixes : _root_.JointTest.Mixes := _root_.JointTest.mixes
theorem JointTest.paddedNonce : _root_.JointTest.PaddedNonce := _root_.JointTest.paddedNonce
theorem JointTest.imageFlat : _root_.JointTest.ImageFlat := _root_.JointTest.imageFlat
theorem JointTest.cosetMass : _root_.JointTest.CosetMass := _root_.JointTest.cosetMass
theorem JointTest.smoothing : _root_.JointTest.Smoothing := _root_.JointTest.smoothing
theorem Smoothing.implies : Common.Smoothing.Implies := Common.Smoothing.even_smooths
theorem JointTest.goodMatrices : _root_.JointTest.GoodMatrices := _root_.JointTest.goodMatrices
theorem JointTest.cellsUniform : _root_.JointTest.CellsUniform := _root_.JointTest.cellsUniform
theorem JointTest.cosetPairs : _root_.JointTest.CosetPairs := _root_.JointTest.cosetPairs
theorem JointTest.checks : _root_.JointTest.Checks := _root_.JointTest.checks
theorem JointTest.looks : _root_.JointTest.Looks := _root_.JointTest.looks
theorem JointTest.fitAdmissible {c : _root_.JointTest.Chal} (h : _root_.JointTest.Fit c) : Admissible 60 54.9 fun i => (c i : ℝ) :=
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
theorem Witness.fits_met : ∀ ρ ∈ rows, ∀ L size R rules, (Game.Witness.dealer ρ L size).OnRows → ∃ n : Numbers, n.spill = 0 ∧
    Setting.Fits ⟨ρ, R, Game.Witness.dealer ρ L size, rules, fun t => exactly (ρ.sized (size t)) R⟩ n :=
  Game.Witness.fits_met
open Game Finset in
theorem Witness.job_met {Γ : Setting} (h : Γ.ρ ∈ rows) (hs : Γ.Δ.OnRows) : (∀ t, ∃ S : Finset (Party Γ.ρ), #S = (Γ.row t).T') ∧
    ∀ S, #S = (Γ.row #S).T' → Γ.Δ.listed S → ∃ J : Job Γ, J.S = S ∧ J.Fits Γ.ρ.K 1 ∧ 0 < J.B := Game.Witness.job_met h hs

end Ml87.Glaze
