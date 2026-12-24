import Quantum.Proof.Compressed.LiftFlow
import Quantum.Proof.Compressed.LiftSchur

/-! # A first classical call

The called cell jumps from the angle pi/2 to 0, and its value is measured. -/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

omit [Fintype C] [Fintype V] in
theorem angle_put (Rc : DB C V) (j : C) (v : V) :
    angle (Rc.put j v) = Function.update (angle Rc) j 0 := by
  funext c
  by_cases h : c = j
  · simp [h, angle, DB.put]
  · simp [h, angle, DB.put]

/-- A first call keeps the norm, lowers `occ` by at least the part that reads j, and keeps `Thin` and `Agrees`. -/
theorem call_sums [Nonempty V] (Rc : DB C V) (j : C) (hj : Rc j = none) (U : ℕ)
    (Ψ : B → (C → V) → ℂ) (hA : Agrees Rc Ψ) (hT : Thin Rc U Ψ) :
    ∑ v, nrm (cut j v Ψ) = nrm Ψ ∧
      ∑ v, occ (Rc.put j v) (cut j v Ψ) + ∑ b, rough j (Ψ b) ≤ occ Rc Ψ ∧
      ∀ v, Thin (Rc.put j v) U (cut j v Ψ) ∧ Agrees (Rc.put j v) (cut j v Ψ) := by
  refine ⟨?_, ?_, fun v => ⟨fun D hD => ?_, fun b h hb c u hc => ?_⟩⟩
  · simp only [nrm]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_eq_single (h j) (fun v _ hv => by simp [cut, Ne.symm hv]) (by simp)]
    simp [cut]
  · simp only [occ]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun b _ => le_of_eq ?_
    rw [sum_comm, ← sum_erase_add _ _ (mem_univ j), ← sum_erase_add (s := univ) _ (mem_univ j)]
    simp only [DB.put, Function.update_self, reduceCtorEq, if_false, sum_const_zero, add_zero, hj,
      if_true]
    congr 1
    refine sum_congr rfl fun c hc => ?_
    have hcj := ne_of_mem_erase hc
    simp only [Function.update_of_ne hcj]
    split_ifs
    · exact rough_cut (Ψ b) j c hcj
    · simp
  · obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hD
    have h1 : comp (Function.update (angle Rc) j 0) (Ψ b) D ≠ 0 := by
      intro e
      apply hb
      rw [angle_put, show cut j v Ψ b = fun h => if h j = v then Ψ b h else 0 from rfl,
        comp_cut _ _ j v (by simp), e]
      simp
    obtain ⟨D0, d1, d2⟩ := comp_support (angle Rc) _ {j}
      (fun c hc => by rw [Function.update_of_ne (by simpa using hc)]) _ _ h1
    refine le_trans (Set.encard_le_encard fun c hc => ?_) (hT.at b D0 d1)
    have hcj : c ≠ j := by rintro rfl; simpa [DB.put] using hc.2
    exact ⟨by rw [d2 c (by simpa using hcj)]; exact hc.1,
      by simpa [DB.put, Function.update_of_ne hcj] using hc.2⟩
  · have h1 : h j = v := by by_contra e; exact hb (by simp [cut, e])
    by_cases hcj : c = j
    · subst hcj
      simpa [DB.put, h1] using hc
    · exact hA b h (by simpa [cut, h1] using hb) c u
        (by simpa [DB.put, Function.update_of_ne hcj] using hc)

end Compressed
