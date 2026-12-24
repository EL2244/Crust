import Graupel.Turns.Whole.Main
import Graupel.Turns.Whole.Proof.Corollaries
/-! # Graupel with tokens and by turns: the top theorems with other problems put in -/
open Common.Hop Graupel.Proof Graupel.Reductions
namespace Graupel.Turns.Whole
open Common Common.Threshold Graupel.Proof.Two Graupel.Turns.Whole.Solver
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Solver (shaped_profile Counted)
attribute [local irreducible] Law.Calls in
theorem ready : Ready := ⟨solvers_named, solvers_named_at_opening,
  fun _ F Z C A => by rw [run_generator F Z C A]; exact asks_blocks F Z C A,
  fun _ F Z C A => by rw [Opening.Solver.run_generator F Z C A]; exact Opening.asks_blocks F Z C A⟩
theorem from_standard : FromStandard := fromStandard_of ready unforgeable members_alone unforgeable_at_opening
attribute [local irreducible] Law.Calls in
theorem standard_solvers : StandardSolvers := fun E F Z C M => by
  have fit := fit_watching (F := F) (Z := Z) (C := C)
  have fit' := Opening.Solver.fit_toWide (F := F) (Z := Z) (C := C)
  have pF := LastMessage.forger_shaped caps engine
  have pG := (Sign.Tokens.blocks_shaped caps engine).1
  have pG' := (Sign.Tokens.Listed.blocks_shaped caps engine).1
  have p : (forger F Z C).Profile Move.isOracle (fun _ => true) (max · 2) :=
    profile_mono (Pass.profile_comp (profile_fresh none fit) (shaped_profile pF)) fun k => by omega
  have p' : (Opening.Solver.forger F Z C).Profile Move.isOracle (fun _ => true) (max · 2) :=
    profile_mono (Pass.profile_comp (profile_fresh none fit') (shaped_profile forger_shaped)) fun k => by omega
  have f {A} (s : Sends Move.isOracle A M) : ∃ n, n + 8 ≤ 2 ^ 24 * (M + 2) ∧ Counted (forger F Z C) Move.isOracle (fun _ => true) A 2 n :=
    ⟨_, by omega, (counted_fresh none fit s).1.comp (counted_fresh none fit s).2 (shaped_profile pF) rfl pF.2⟩
  have f' {A} (s : Sends Move.isOracle A M) : ∃ n, n + 8 ≤ 2 ^ 24 * (M + 2) ∧
      Counted (Opening.Solver.forger F Z C) Move.isOracle (fun _ => true) A 2 n :=
    ⟨_, by omega, (counted_fresh none fit' s).1.comp (counted_fresh none fit' s).2 (shaped_profile forger_shaped) rfl forger_shaped.2⟩
  refine ⟨fun A qH b => ⟨Standard.few (f fun x => (b x).2) p (fun x => (b x).1) (ready.blocks ..),
    Standard.few (f' fun x => (b x).2) p' (fun x => (b x).1) (ready.blocks' ..)⟩, fun B q d h caps' s => ⟨Standard.solved caps' (f s) p
      ⟨_, by omega, (counted_tableless flag fit s).1.comp (counted_tableless flag fit s).2 (shaped_profile pG) rfl pG.2⟩ (ready.blocks ..),
    Standard.solved caps' (f' s) p' ⟨_, by omega, (counted_tableless flag fit' s).1.comp (counted_tableless flag fit' s).2
      (shaped_profile pG') rfl pG'.2⟩ (ready.blocks' ..)⟩⟩
end Graupel.Turns.Whole
