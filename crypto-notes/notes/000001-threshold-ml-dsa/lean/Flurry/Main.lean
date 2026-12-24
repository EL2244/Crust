import Flurry.Statement
import Flurry.Proof.All
import Flurry.Proof.SetupEuf
import Flurry.Proof.SetupStrict
import Flurry.Proof.SetupKem
import Flurry.Proof.SetupHash
import Flurry.Proof.SetupCount
import Flurry.Proof.SetupCalls
import Flurry.Proof.QuantumTop
import Flurry.Proof.SampledCalls
import Flurry.Proof.GridStays
import Flurry.Proof.SampledGame
import Flurry.Proof.OneTarget.All
/-! # The top theorems on Flurry -/
namespace Flurry.Main
/-- Flurry is unforgeable in the full game, from the identity signature, the KEM and ML-DSA-65's own lattice problems. -/
theorem unforgeable : Setup.Unforgeable :=
  Setup.unforgeable_of Setup.forges Setup.stricts Setup.hybrids Setup.ideals Setup.counts Strong.idealBound
/-- The bound for classical and for quantum adversaries. -/
theorem adversaries : Setup.Adversaries := Setup.adversaries_of unforgeable
/-- Each reduction of the bound is a quantum program around a quantum adversary, with at most two entries in each table for a move. -/
theorem solvers : Setup.Solvers := Setup.solvers
/-- The bound in numbers on the rows of the specification. -/
theorem figures : Setup.Figures := Setup.figures_of adversaries
/-- The same for quantum adversaries. -/
theorem quantumFigures : Setup.QuantumFigures := Setup.quantumFigures_of adversaries
/-- The rows meet the premises, and their budgets are near the largest that keep these widths. -/
theorem rows : Rows.RowsFit ∧ Rows.RowsTight := ⟨Rows.rowsFit, Rows.rowsTight⟩
/-- With ideal pair keys and vouches, a forgery costs ML-DSA-65's own MLWE and SelfTargetMSIS for each opened offer, and small terms. -/
theorem ideal : IdealBound := idealBound
/-- The same for several signatures, counted against complete requests, with MSIS added. -/
theorem strong : Strong.IdealBound := Strong.idealBound
/-- In a machine with ideal tags and agreement, no key passes its budget at any root, under every schedule, and a key signs only once all honest makers opened. -/
theorem budget : Budget.Holds := Budget.holds
/-- The same in the game, up to collisions, repeated draws and forged tags. -/
theorem sure : Sure := Flurry.sure.1
/-- Two honest keys with one key id have the same makers, up to the same terms. -/
theorem oneRow : OneRow := Flurry.sure.2
/-- What corrupt parties see of a dealt piece does not depend on it, and true shares rebuild it. -/
theorem sharing : Deals ∧ Sums ∧ Rebuilds := ⟨deals, sums, rebuilds⟩
/-- Nonces of early signers may be put off, at one term of ML-DSA-65's MLWE each. -/
theorem deferral : Pool.Deferral := Pool.deferral
/-- They may also be put off at a statistical distance each. -/
theorem smoothed : Pool.Smoothed := Pool.smoothed
/-- That distance is at most `2^-220` for nonces of widths from 9,695 and 1,045.2 on. -/
theorem wide : Pool.Wide := Pool.wide
/-- Adaptive hints within a budget of precision leave the key hidden under ML-DSA-65's MLWE. -/
theorem bridge : Bridge := Flurry.bridge
/-- That reduction accepts as often as a sampler that keeps one real vector. -/
theorem oneSample : OneSample := Bridged.oneSample
/-- A program that draws integers and keeps one vector has nearly the same advantage. -/
theorem onGrid : OnGrid := Bridged.onGrid
/-- So the solver for a key may run on the grid, and the rows meet the bound on widths. -/
theorem keyOnGrid : KeyOnGrid := Flurry.keyOnGrid
/-- Calls within a budget leave a margin of precision, which bounds the places that the stored vector needs. -/
theorem margin : Margin ∧ RowsMargin := ⟨Bridged.margin, rowsMargin⟩
/-- The solver's run keeps that margin, and no call for a hint is refused. -/
theorem stays : Stays := Flurry.stays
/-- That solver is a quantum program around a quantum adversary. -/
theorem gridSolver : Setup.GridSolver := Setup.gridSolver
/-- The bounds in numbers with that solver, for classical and for quantum adversaries. -/
theorem gridFigures : Setup.GridFigures ∧ Setup.GridQuantumFigures :=
  ⟨Setup.gridFigures_of figures, Setup.gridQuantumFigures_of adversaries⟩
/-- The simulator's own draws may come from samplers of finite precision. -/
theorem samplersServe : SamplersServe := Sampled.samplersServe
/-- The solvers with such samplers are quantum programs around a quantum adversary. -/
theorem samplerSolvers : Setup.SamplerSolvers := Sampled.samplerSolvers
/-- Both bounds in numbers with the grid and the samplers. -/
theorem samplerFigures : Setup.SamplerFigures := Sampled.samplerFigures_of figures adversaries
/-- These solvers call the hash within the counts of the exact ones. -/
theorem samplerCalls : SamplerCalls := Sampled.samplerCalls
/-- The reductions' calls of the hash are counted. -/
theorem hosts : Hosts := Count.hosts
/-- The calls of the reductions to SelfTargetMSIS and MSIS in the one-more form, to the identity keys and to the KEM are counted. -/
theorem calls : Setup.Calls := Setup.calls
/-- The calls of the signing and decapsulation oracles are counted from the moves alone. -/
theorem ownCalls : Setup.OwnCalls := Setup.ownCalls
/-- The game forwards hash calls with no draw and no change of state. -/
theorem forwards : Setup.Forwards := Setup.forwards
/-- The full game again, with SelfTargetMSIS once for all keys and MLWE with a Gaussian secret for each opened offer. -/
theorem oneTarget : OneTarget.Unforgeable :=
  OneTarget.unforgeable_of Setup.forges Setup.stricts Setup.hybrids Setup.ideals Setup.counts OneTarget.idealBound
/-- That bound for classical and for quantum adversaries. -/
theorem oneTargetAdversaries : OneTarget.Adversaries := OneTarget.adversaries_of oneTarget
/-- The same with ideal pair keys and vouches. -/
theorem oneTargetIdeal : OneTarget.IdealBound := OneTarget.idealBound
/-- Adaptive hints leave the key hidden under MLWE with a Gaussian secret, at factors that read the budget alone. -/
theorem oneTargetBridge : OneTarget.Bridge := OneTarget.bridge
/-- The rows meet the premises, and the bound in numbers for classical and for quantum adversaries. -/
theorem oneTargetFigures : OneTarget.RowsFit ∧ OneTarget.Figures ∧ OneTarget.QuantumFigures :=
  ⟨OneTarget.rowsFit, OneTarget.figures_of oneTargetAdversaries, OneTarget.quantumFigures_of oneTargetAdversaries⟩
/-- The two new reductions are quantum programs, and so is the form on the grid. -/
theorem oneTargetSolvers : OneTarget.Solvers ∧ OneTarget.GridSolver := ⟨OneTarget.solvers, OneTarget.gridSolver⟩
/-- The reduction to MLWE with a Gaussian secret may keep one vector, and may draw integers alone. -/
theorem oneTargetGrid : OneTarget.OneSample ∧ OneTarget.OnGrid := ⟨OneTarget.oneSample, OneTarget.onGrid_holds⟩
/-- The bounds in numbers with the solver on the grid. -/
theorem oneTargetGridFigures : OneTarget.GridFigures ∧ OneTarget.GridQuantumFigures := OneTarget.gridFigures_of oneTargetAdversaries
/-- The run of that solver keeps a margin of precision, so a fixed number of stored places is enough. -/
theorem oneTargetStays : OneTarget.Stays := OneTarget.stays
/-- The simulator's draws, the shifts and the planted keys may come from samplers of finite precision. -/
theorem oneTargetSamplers : OneTarget.SamplersServe ∧ OneTarget.SamplerSolvers := ⟨OneTarget.samplersServe, OneTarget.samplerSolvers⟩
/-- Both bounds in numbers with the grid and the samplers. -/
theorem oneTargetSamplerFigures : OneTarget.SamplerFigures := OneTarget.samplerFigures_of oneTargetAdversaries
/-- The calls of the hash by each form of the two solvers are counted. -/
theorem oneTargetCalls : OneTarget.Calls ∧ OneTarget.FullCalls := ⟨OneTarget.calls, OneTarget.fullCalls⟩
end Flurry.Main
