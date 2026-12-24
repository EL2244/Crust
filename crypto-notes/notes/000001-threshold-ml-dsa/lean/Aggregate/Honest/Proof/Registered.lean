import Aggregate.Honest.Proof.Pairs
import Aggregate.Honest.Statement.Registered
import Aggregate.Honest.Witness

/-! # What the registration of the samples serves -/

namespace Aggregate.Honest.Registered
open Aggregate.Honest.Sample

theorem serves : Serves := by
  refine ⟨fun h file P sol F₀ b hs hk he ha => ?_, fun h F₀ file P sol he ha => ?_, fun h key file P => ?_⟩
  · refine (joined.1 file P sol hs).2 (fun i => stream "aggregate/matrix" 9656 (Fips204.real.h (![key0, key1, key2] i) 8)) F₀ b ?_ hk he ha
    simpa only [Module, streams, List.map_cons, List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h
  · obtain ⟨⟨T, hT⟩, a⟩ := Reg.Pair.ring F₀ file P sol _ _ _ he (by rw [ha]; exact h)
    exact ⟨T, by simpa only [streams, List.map_cons, List.map_nil, RingForm.Sample.claim] using a T hT⟩
  · have l : slots.length = 48 := by simp [slots]
    have := Reg.Pair.any tableSalt key file P slots (fun i => slots.getD i.val 0) l h.1 fun i hi => by
      show slots.getD (i % 1008) 0 = _
      rw [Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ hi]
    rw [show tableSalt.map (·.toNat) = [7048132957655204542, 17474300588860352656, 13633248509176334265, 14498002123531039607,
      12002783651135655682, 14763913741280315808, 18269248724196326650] by decide +kernel] at this
    exact ⟨_, List.ofFn_injective (this.trans (by rw [h.2]; decide +kernel))⟩

end Aggregate.Honest.Registered
