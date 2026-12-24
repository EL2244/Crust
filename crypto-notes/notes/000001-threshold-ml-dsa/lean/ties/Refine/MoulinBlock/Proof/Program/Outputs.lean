import Refine.MoulinUnaided.Proof.Program.Outputs
import Refine.MoulinBlock.Statement.Runs
/-! # The outputs of the program in the relations of the later steps -/
noncomputable section
namespace Refine.MoulinBlock.Runs
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire Refine.MoulinUnaided.Runs
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_mpc moulin_block Finset
open _root_.Block.Joined.Layout (Kind Lab takenBy spotAt)
open _root_.MoulinBlock.Engine (Results)

variable {h : Holder} {o : Results}
theorem kept_is {y} (a : LoadedAs h o y) : KeptIs y h.least (masksOf h o) (keyRows h o) :=
  ⟨by rw [masksOf, auth_values]; exact a.2, _, a.1, fun _ => rfl⟩
theorem rows_are {k : Kind} (bare : ∀ x : Lab, x.round k = 0 → told o x = 0) [Grade] {z a} (b : AttemptAs h o z a) (party pk) :
    RowsAre (settingOf (blockOf h o).1 party h.least pk 0 0 a) ((blockOf h o).1.pub a) z.2 := by
  obtain ⟨-, d, t, c, v⟩ := b
  have zero : (rowsOf h o 3 (.digit a)).tie = 0 := funext₂ fun g i => bare _ rfl
  refine ⟨⟨_, d, fun g => ⟨rfl, fun i => ?_⟩, zero⟩, ⟨_, t, ?_⟩, ?_, ⟨_, c, rfl⟩, _, v, fun _ => rfl, fun l => ?_⟩
  · simp only [RowsOf.held, zero, Pi.zero_apply, ite_self, add_zero]
    refine congrArg el (congrArg₂ _ (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
  · refine Prod.ext rfl (Prod.ext ?_ (inSlots_out _).symm)
    exact ((congrArg inSlots (el_out _)).trans (inSlots_out _)).symm
  · have w := t.ties.upto
    refine Upto.below ⟨by rw [List.length_take, w.1]; rfl, fun i hi => ?_⟩
    have e : (z.2.test.ties.val.take 2816)[i.val]! = z.2.test.ties.val[i.val]! := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i.val < 2816 from hi)]
    rw [e]
    refine (w.2 ⟨i, by omega⟩ (by dsimp only; omega)).congr ?_
    refine Eq.trans ?_ (both_slots (fun n => (rowsOf h o 3201 fun _ : Fin 1 => .gate a).tie 0 (.ofNat _ n)) i).symm
    exact congrArg₂ _ (Subsingleton.elim _ _) (Fin.ext ((Fin.coe_modNat _).trans (Fin.val_ofNat 3201 i).symm))
  · exact congrFun (coords.apply_symm_apply _) l
theorem live_rise : (live o).IsChain (· < ·) := ((List.pairwise_lt_finRange 238).sublist List.filter_sublist).isChain
end Refine.MoulinBlock.Runs
