import Quantum.Proof.HidePlan
import Quantum.Proof.BaseForm
import Common.Prog
/-! # One-way to hiding at a classical host: the squared norms

A tree's chance at a host is at most the squared norm of its vector, and two layers that differ only on hit slots move a
vector by at most twice the norm of its part on those slots. -/
noncomputable section
namespace Quantum.Hiding
open Classical Common Matrix
open scoped ENNReal

variable {Q α σ : Type} {R : Q → Type} {S : Regs}

theorem pmf_zero_of_not_mem {β : Type} {p : PMF β} {b : β} (hb : b ∉ p.support) : p b = 0 := by
  simpa [PMF.mem_support_iff] using hb

/-- A tree with its counts has a chance of at most the squared norm. -/
theorem form_le_mass (h : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) (φ : α × σ → ℝ≥0∞)
    (hφ : ∀ y, φ y ≤ 1) {o : Q → Bool} {ok : Prog Q R S.V → Prop} (t : Tree S Q R α) :
    ∀ {q d n : ℕ} (ψ : S.Basis → ℂ) (s : σ), t.Caps o ok q d n → t.form h val φ ψ s ≤ .ofReal (mass ψ) := by
  induction t with
  | ret a =>
    intro q d n ψ s _
    simp only [Tree.form]
    exact (mul_le_mul_of_nonneg_right (hφ _) zero_le).trans (one_mul _).le
  | draw p k ih =>
    intro q d n ψ s hc
    simp only [Tree.Caps] at hc
    simp only [Tree.form]
    calc ∑' b, p b * (k b).form h val φ ψ s ≤ ∑' b, p b * .ofReal (mass ψ) := by
          refine ENNReal.tsum_le_tsum fun b => ?_
          by_cases hb : b ∈ p.support
          · exact mul_le_mul_of_nonneg_left (ih b ψ s (hc b hb)) zero_le
          · simp [pmf_zero_of_not_mem hb]
      _ = .ofReal (mass ψ) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    intro q d n ψ s hc
    simp only [Tree.Caps] at hc
    simp only [Tree.form]
    calc ∑' r, h x s r * (k r.1).form h val φ ψ r.2 ≤ ∑' r, h x s r * .ofReal (mass ψ) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (ih r.1 ψ r.2 (hc.2 r.1)) zero_le
      _ = .ofReal (mass ψ) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | act m op k ih =>
    intro q d n ψ s hc
    simp only [Tree.Caps] at hc
    simp only [Tree.form]
    calc ∑ o, (k o).form h val φ (op o *ᵥ ψ) s ≤ ∑ o, ENNReal.ofReal (mass (op o *ᵥ ψ)) :=
          Finset.sum_le_sum fun o _ => ih o _ s (hc.2 o)
      _ = .ofReal (mass ψ) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => mass_nonneg _, sum_mass_op hc.1]
  | layer l f k ih =>
    intro q d n ψ s hc
    simp only [Tree.Caps] at hc
    simp only [Tree.form]
    exact (ih _ s hc.2.2.2).trans (by rw [mass_shift])

/-- Two layers that agree off the basis states whose inputs meet P move a vector apart by at most 4 times its part there. -/
theorem mass_shift_diff (l : Finset (Fin S.K)) (v v' : S.X → S.V) (ψ : S.Basis → ℂ) (P : (Fin S.K → S.X) → Prop)
    (hP : ∀ z : S.Basis, ¬ P z.1 → ∀ i ∈ l, v (z.1 i) = v' (z.1 i)) :
    mass (shift l v ψ - shift l v' ψ) ≤ 4 * ∑ z, if P z.1 then ‖ψ z‖ ^ 2 else 0 := by
  have e1 : ∑ z, (if P z.1 then ‖ψ (shiftPerm l v z)‖ ^ 2 else 0) = ∑ z, if P z.1 then ‖ψ z‖ ^ 2 else 0 :=
    Equiv.sum_comp (shiftPerm l v) fun z => if P z.1 then ‖ψ z‖ ^ 2 else 0
  have e2 : ∑ z, (if P z.1 then ‖ψ (shiftPerm l v' z)‖ ^ 2 else 0) = ∑ z, if P z.1 then ‖ψ z‖ ^ 2 else 0 :=
    Equiv.sum_comp (shiftPerm l v') fun z => if P z.1 then ‖ψ z‖ ^ 2 else 0
  unfold mass
  calc ∑ z, ‖(shift l v ψ - shift l v' ψ) z‖ ^ 2
      ≤ ∑ z, ((if P z.1 then ‖ψ (shiftPerm l v z)‖ ^ 2 else 0) * 2 + (if P z.1 then ‖ψ (shiftPerm l v' z)‖ ^ 2 else 0) * 2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : P z.1
        · simp only [hz, if_true, Pi.sub_apply]
          rw [shift_eq, shift_eq]
          have := norm_sub_le (ψ (shiftPerm l v z)) (ψ (shiftPerm l v' z))
          have a0 := norm_nonneg (ψ (shiftPerm l v z)); have b0 := norm_nonneg (ψ (shiftPerm l v' z))
          have c0 := norm_nonneg (ψ (shiftPerm l v z) - ψ (shiftPerm l v' z))
          have h2 := pow_le_pow_left₀ c0 this 2
          simp only [Function.comp]
          nlinarith [sq_nonneg (‖ψ (shiftPerm l v z)‖ - ‖ψ (shiftPerm l v' z)‖)]
        · simp only [hz, if_false, Pi.sub_apply, zero_mul, add_zero]
          rw [shift_apply_congr l v ψ (hP z hz), sub_self, norm_zero]; norm_num
    _ = 4 * ∑ z, if P z.1 then ‖ψ z‖ ^ 2 else 0 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        rw [e1, e2]; ring

/-- The part on basis states where some listed slot is hit is at most the sum of the parts, slot by slot. -/
theorem part_exists_le (l : Finset (Fin S.K)) (hitAt : S.X → Prop) (ψ : S.Basis → ℂ) :
    (∑ z : S.Basis, if (∃ i ∈ l, hitAt (z.1 i)) then ‖ψ z‖ ^ 2 else 0) ≤
      ∑ i ∈ l, ∑ z : S.Basis, if hitAt (z.1 i) then ‖ψ z‖ ^ 2 else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : ∃ i ∈ l, hitAt (z.1 i)
  · obtain ⟨i, hi, hh⟩ := hz
    rw [if_pos ⟨i, hi, hh⟩]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => if hitAt (z.1 j) then ‖ψ z‖ ^ 2 else 0)
      (fun j _ => by split_ifs <;> positivity) hi)
    simp [hh]
  · rw [if_neg hz]; exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
end Quantum.Hiding
