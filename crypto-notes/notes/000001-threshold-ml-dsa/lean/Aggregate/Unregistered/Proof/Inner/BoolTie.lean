import Aggregate.Inner.Proof.BoolHalf.CircWit
import Aggregate.Unregistered.Statement.Inner.Bool

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc)
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap)

namespace Aggregate.Iop.Inner.Any.BoolK

theorem Tie.remap_same (c : CCirc) : remap c (fun _ k => k) (fun r => r) = c := by
  obtain ⟨tl, us, gs⟩ := c
  simp only [remap, List.map_id', CCirc.mk.injEq, true_and]
  exact ⟨List.ext_getElem (by simp) fun i _ _ => by simp, List.ext_getElem (by simp) fun i _ _ => by simp⟩

theorem inSlot_full {s j : ℕ} (h : j < s) : inSlot s j = fullCirc := by
  simp only [inSlot, if_pos h]
  exact Tie.remap_same _

theorem circuit_full {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (n lr0 s : ℕ) (a : Tab K) (h : Circuit β n lr0 s a) :
    ∀ j < s, j < 2 ^ n → fullCirc.check (words β n lr0 a j) := fun j hj hn => inSlot_full hj ▸ h j hn

theorem idle_slot {s j : ℕ} (h : s ≤ j) : (inSlot s j).check fun _ => 0 := by
  simp only [inSlot, if_neg (not_lt.2 h)]
  exact BoolProof.zero_slot _

end Aggregate.Iop.Inner.Any.BoolK
