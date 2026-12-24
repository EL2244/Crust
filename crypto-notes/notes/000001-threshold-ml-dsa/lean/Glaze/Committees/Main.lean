import Glaze.Committees.Statement
import Glaze.Committees.Proof.Rows.Figures
import Glaze.Committees.Proof.Circuit.Views
import Glaze.Committees.Proof.Sessions
/-! # The top theorems on Glaze on committees -/
namespace Glaze.Committees.Main
/-- Lemma 1: the dither. -/
theorem dither : Dither := dithers
/-- The masses of the ideal number. -/
theorem masses : Masses := Committees.masses
/-- The window and the range. -/
theorem window : Window := Committees.window
/-- The excess of the circuit's number. -/
theorem excess : Excess := Committees.excess
/-- The shares sum to the key. -/
theorem shares : Shares := Committees.shares
/-- Coded halves and the common mask. -/
theorem halves : Halves := Committees.halves
/-- Masked counts show the opened value alone. -/
theorem masks : Masks := Committees.masks
/-- The masses of the ideal attempt fit. -/
theorem massesFit : MassesFit := Committees.massesFit
/-- Lemma 5. -/
theorem oneAttempt : OneAttempt := Committees.oneAttempt
/-- Game 8. -/
theorem freshInputs : FreshInputs := Committees.freshInputs
/-- The core. -/
theorem coreStep : CoreStep := Committees.coreStep
/-- The calls of the reductions. -/
theorem hosts : Hosts := Committees.hosts
/-- Stock pieces. -/
theorem stock : Stock := Committees.stock
/-- The rows. -/
theorem rowsFit : RowsFit := Committees.rowsFit
/-- Lemma 4 on the samplers. -/
theorem sampled : Sampled := sampledNear
/-- The figures under Theorem 1. -/
theorem figures : Figures := figured
/-- The core in numbers. -/
theorem inNumbers : InNumbers := Committees.inNumbers
/-- Gates and layers of the pool. -/
theorem counts : Pool.Counts := Pool.counts
/-- The circuit on plain bits. -/
theorem computes : Pool.Computes := Pool.computes
/-- The pool beside a cheater. -/
theorem beside : Pool.Beside := Pool.besides
/-- The pool with no cheater in the set. -/
theorem outside : Pool.Outside := Pool.outside
/-- On the premises of both. -/
theorem solved : Pool.Solved := Pool.solved
/-- Control: the values η. -/
theorem needs : Pool.Needs := Pool.needs
/-- Control: the check. -/
theorem moves : Pool.Moves := Pool.moves
/-- Single use, on a machine of states. -/
theorem singleUse : Sessions.SingleUse := Sessions.singleUse
/-- A run of the machine, and controls. -/
theorem runs : Sessions.Runs := Sessions.runs
end Glaze.Committees.Main
