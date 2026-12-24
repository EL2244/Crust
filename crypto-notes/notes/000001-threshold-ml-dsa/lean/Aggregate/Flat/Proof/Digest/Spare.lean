import Aggregate.Flat.Proof.Digest.SpareData
import Aggregate.Flat.Witness.DigestRing
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Zerocheck

/-! # A slot that holds digits alone meets the circuit with zero constants -/

namespace Aggregate.Flat.Live
open Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Iop.Inner.BoolProof
open Aggregate.Circuit.Compact (W)

theorem far_zero {z : ℕ → W} (hz : Spare z) : ∀ {l : List Term}, far ⟨l, 0⟩ = true → evalTerms z l = 0
  | [], _ => rfl
  | t :: l, h => by
    rw [far, List.all_cons, Bool.and_eq_true] at h
    rw [evalTerms, far_zero hz h.2]
    rcases t with ⟨j, _, _⟩ | ⟨j, _, _⟩ <;> simp only [Bool.or_eq_true, decide_eq_true_eq] at h <;>
      simp [Term.eval, hz j (by omega), rotl_zero_bv]
theorem spare_far {c : CCirc} (h8 : c.tl = 8) (hu : (c.units.all fun u => u.t0 + u.rc.length ≤ 256 &&
    (List.finRange 25).all fun l => far (u.input l)) = true) (hg : c.genRows.all farRow = true) {z : ℕ → W} (hz : Spare z) :
    (Each.remap c (fun _ _ => 0) fun _ => 0).check z := by
  refine ⟨fun u hu' r hr => ?_, fun g hg' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hu'
    have := List.all_eq_true.1 hu _ (List.getElem_mem hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_true_left] at this
    rw [List.length_map] at hr
    have s0 : ∀ t < 256, state c.tl z t = fun _ _ _ => false := fun t ht => by
      funext x y s
      have := x.2; have := y.2
      simp [state, h8, hz ((x + 5 * y) * 256 + t) (by omega)]
    have p0 : Call.prev ⟨c.units[i].t0, c.units[i].rc.map fun _ => 0,
        fun l => ⟨(c.units[i].input l).terms, 0⟩⟩ c.tl z r = fun _ _ _ => false := by
      unfold Call.prev
      split_ifs
      · funext x y s; simp [Call.inp, WordExpr.eval, far_zero hz (this.2 _)]
      · exact s0 _ (by dsimp only; omega)
    show state c.tl _ _ = rnd (Call.prev _ c.tl _ r) _
    rw [p0, s0 _ (by dsimp only; omega), List.getElem_map]
    funext x y s
    simp [rnd, iota, chiStep, lin, piStep, rho, theta, colPar, rcBit]
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hg'
    have := List.all_eq_true.1 hg _ (List.getElem_mem hi)
    simp only [farRow, Bool.and_eq_true] at this
    simp [GenRow.Ok, WordExpr.eval, far_zero hz this.1.1.1.1.1, far_zero hz this.1.1.1.2, far_zero hz this.1.1.2,
      far_zero hz this.2]
theorem spare_ok {z : ℕ → W} (hz : Spare z) : (Each.remap circuit (fun _ _ => 0) fun _ => 0).check z :=
  spare_far Boolean.form_circuit.1 far_units far_rows hz

end Aggregate.Flat.Live
