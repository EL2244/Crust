import Aggregate.Flat.Proof.BoolParts
import Aggregate.Flat.Proof.LiveData
import Aggregate.Flat.Proof.Slot

/-! # The slot meets the circuit -/

namespace Aggregate.Flat.Live
open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Decode Aggregate.Iop.Decode.Spare

theorem slot_ok : circuit.check slot := by
  obtain ⟨U, e⟩ := each_shape
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have one : ∀ k (hk : k < circuit.units.length), ((circuit.units.drop k).take 1).all (unitB · slot) = true →
        circuit.units[k].Ok tl slot := fun k hk h => unitB_ok _ _ (List.all_eq_true.1 h _ (by
      rw [List.drop_eq_getElem_cons hk]; exact List.mem_cons_self))
    have h10 : i < 10 := hi.trans_eq Boolean.form_circuit.2.1
    rw [show circuit.tl = tl from Boolean.form_circuit.1]
    interval_cases i
    exacts [one _ _ unit0, one _ _ unit1, one _ _ unit2, one _ _ unit3, one _ _ unit4, one _ _ unit5, one _ _ unit6,
      one _ _ unit7, one _ _ unit8, one _ _ unit9]
  · rw [show circuit.genRows = (slotCirc []).genRows by rw [circuit, e], slotCirc_rows]
    refine (pairUp_ok slot (ands [])).2 fun x hx => ?_
    have r2 := rows2
    simp only [Bool.and_eq_true] at r2
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨m1, e1⟩ := linear_spec _ (pre_masked []) (linCol sL.proj) 49 (by norm_num)
      obtain ⟨m2, e2⟩ := linear_spec _ m1 (linSp sL.proj) 49 (by norm_num)
      obtain ⟨-, e3⟩ := linear_spec _ m2 (linSign sL.proj) 49 (by norm_num)
      refine (e3 slot).2 ⟨(e2 slot).2 ⟨(e1 slot).2 ⟨fun x hx => ?_, ?_⟩, ?_⟩, ?_⟩ x hx
      · rw [sL_eq] at hx
        exact (List.mem_append.1 hx).elim (andB_ok rows0 x) (andB_ok rows1 x)
      · rw [sL_eq]; exact eqW_eq r2.1.1
      · rw [sL_eq]; exact eqW_eq r2.1.2
      · rw [sL_eq]; exact eqW_eq r2.2
    · rw [show b3Ands = decodeAnds ++ countAnds from rfl, decodeAnds_eq, countAnds_eq] at hx
      exact andB_ok rows3 x hx

end Aggregate.Flat.Live
