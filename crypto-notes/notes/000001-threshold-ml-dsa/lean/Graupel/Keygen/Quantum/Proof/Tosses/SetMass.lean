import Graupel.Keygen.Quantum.Proof.Tosses.Plan
/-! # A uniform pad gives each point a small mass -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Classical Function Finset
open scoped ENNReal
variable {P : Plan}

theorem total_of_spot {s : P.S} {m : P.M} {x : Spot P} (h : x ∈ spots s m) : x.elim (·.2) id = m := by
  unfold spots at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl <;> rfl
  · subst h; rfl
theorem spots_mass (s : P.S) (m : P.M) (c : P.W) (x : Spot P) :
    (((unif P.W).map fun y => (spots s (m + P.enc.symm (c - y)), y)).map fun z => x ∈ z.1) True ≤
      .ofReal (1 / Fintype.card P.M) := by
  have card : (Fintype.card P.W : ℝ≥0∞)⁻¹ = .ofReal (1 / Fintype.card P.M) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast, Fintype.card_congr P.enc]
  rw [PMF.map_comp, PMF.map_apply, ← card]
  refine (tsum_eq_single (c - P.enc (x.elim (·.2) id - m)) fun y ne => if_neg fun e => ne ?_).trans_le ?_
  · have : x ∈ spots s (m + P.enc.symm (c - y)) := of_eq_true e.symm
    rw [total_of_spot this, add_sub_cancel_left, Equiv.apply_symm_apply, sub_sub_cancel]
  · split_ifs
    exacts [(PMF.uniformOfFintype_apply _).le, zero_le]
end MoulinUnaided.EngineWire.Tosses.Lifted
