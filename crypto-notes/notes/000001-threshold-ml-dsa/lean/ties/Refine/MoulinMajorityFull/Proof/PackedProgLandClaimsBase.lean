import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority

theorem board_node {m : Prog} (hf : ∀ c ∈ m.claims, (∀ p ∈ c.pairs, p.1 < m.wires ∧ p.2 < m.wires) ∧ ∀ w ∈ c.add, w < m.wires)
    (k : ℕ) (f : (ℕ → Fp) → ℕ → Fp) (w : Bool) (ys : ℕ → Fp) : (m.node k f w).2.board ys = m.board ys := by
  unfold Prog.board
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨h1, h2⟩ := hf c hc
  have hv : ∀ x < m.wires, (m.node k f w).2.val ys x = m.val ys x := fun x hx => by
    simp only [Prog.node]; rw [if_neg (by omega)]
  congr 1
  · refine List.map_congr_left fun p hp => ?_
    rw [hv _ (h1 p hp).1, hv _ (h1 p hp).2]
  · unfold Prog.added
    cases ha : c.add with
    | none => rfl
    | some x => simp only []; rw [hv x (h2 x (by rw [ha]; rfl))]
theorem path_land (m : Prog) (s : List Fp) (ys : ℕ → Fp) :
    (m.land s).path ys = m.path fun i => if i < s.length then s.getD i 0 else ys (i - s.length) := by
  funext i
  simp only [Prog.path, Prog.land, List.length_append]
  by_cases h1 : i < m.values.length
  · rw [if_pos (by omega), if_pos h1, List.getD_append _ _ _ _ h1]
  · rw [if_neg h1]
    by_cases h2 : i < m.values.length + s.length
    · rw [if_pos h2, if_pos (by omega), List.getD_append_right _ _ _ _ (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
      congr 1; omega
end Refine.MoulinMajorityFull.Packed
