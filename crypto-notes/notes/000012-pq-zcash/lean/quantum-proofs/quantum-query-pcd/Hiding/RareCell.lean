import Hiding.Hybrids
/-! A round cell is hard to guess, given the challenges. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M M' : Type} [Fintype M] [Fintype M']
lemma rho_update {v : Fin m → Y} {j y} (h : S.L.kap y = S.L.kap (v j)) : S.L.rho (Function.update v j y) = S.L.rho v := funext fun k => by
  unfold Lay.rho; split_ifs
  · by_cases e : k = j
    · subst e; simp [h]
    · rw [Function.update_of_ne e]
  · rfl
theorem rare_cell {k} (hk : S.L.cell k) (w : (Fin m → Co) → Fin m → D) (φ : Non → (Fin m → Y) → ℝ) (φ0 : ∀ n v, 0 ≤ φ n v)
    (i1 : ∀ n n' v, φ n v = φ n' v)
    (i2 : ∀ n v j y, S.L.cell j → S.L.ch k j → S.L.kap y = S.L.kap (v j) → φ n (Function.update v j y) = φ n v) (p : Cu) :
    ∑ n, ∑ v, (if S.pt (w (S.L.rho v)) v n k = p then φ n v else 0) ≤ η * ∑ n, ∑ v, φ n v := by
  by_cases ex : ∃ x, S.bits x = p
  swap
  · have η0 : 0 ≤ η := (P_nonneg _).trans (S.nonce (S.L.τ 0))
    rw [sum_eq_zero fun n _ => sum_eq_zero fun v _ => if_neg fun e : S.pt (w (S.L.rho v)) v n k = p => ex ⟨_, e⟩]
    exact mul_nonneg η0 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => φ0 _ _)
  obtain ⟨x, rfl⟩ := ex
  rcases S.chain k hk with h | ⟨sel, h⟩
  · rw [sum_comm, sum_comm (f := φ), mul_sum]
    refine sum_le_sum fun v _ => ?_
    have := S.nonce (S.L.nv x)
    have pos : (0:ℝ) < Fintype.card Non := by exact_mod_cast Fintype.card_pos
    rw [P_eq_sum, div_le_iff₀ pos] at this
    calc _ ≤ ∑ n, (if S.L.nn n = S.L.nv x then 1 else 0) * φ S.L.n0 v := sum_le_sum fun n _ => by
          split_ifs with a b b
          · rw [one_mul, i1 n]
          · exact absurd (by rw [← S.bits.injective a, h]) b
          · simpa using φ0 _ _
          · simp
      _ ≤ _ := by
          rw [← sum_mul, sum_congr rfl fun n _ => i1 n S.L.n0 v, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by convert this) (φ0 _ _)
  · rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    have pos : (0:ℝ) < Fintype.card (Fin m → Y) := by exact_mod_cast Fintype.card_pos
    let ψ : Fin m → (Fin m → Y) → ℝ := fun j v => if sel (w (S.L.rho v) k) = j then φ n v else 0
    have key : ∀ j, (mean fun v => if S.L.τ (v j) = S.L.nv x then ψ j v else 0) ≤ η * mean (ψ j) := fun j => by
      rw [mean_update j, mean_update j (ψ j), ← mean_cmul]
      refine mean_le fun v => ?_
      simp only [Function.update_self]
      refine cond_le S.L.kap (fun y => ψ j (Function.update v j y)) (fun y => by simp only [ψ]; split_ifs <;> simp [φ0]) (fun y y' e => ?_) _ η
        fun r => S.digest _ r
      have e' : S.L.kap y = S.L.kap (Function.update v j y' j) := by simpa using e
      have a := S.rho_update e'
      rw [Function.update_idem] at a
      simp only [ψ, a]
      split_ifs with c
      · have := i2 n (Function.update v j y') j y (c ▸ (h _).1) (c ▸ (h _).2.1) e'
        rwa [Function.update_idem] at this
      · rfl
    have := sum_le_sum fun j (_ : j ∈ univ) => key j
    rw [← mul_sum, ← mean_sum, ← mean_sum] at this
    simp only [mean, ← mul_div_assoc, div_le_div_iff_of_pos_right pos] at this
    refine le_trans (sum_le_sum fun v _ => ?_) (this.trans (le_of_eq (by simp [ψ])))
    rw [sum_eq_single (sel (w (S.L.rho v) k)) (fun j _ ne => by simp [ψ, ne.symm]) (by simp)]
    split_ifs with a b b
    · simp [ψ]
    · exact absurd (by rw [← S.bits.injective a, (h _).2.2]; rfl) b
    · simpa [ψ] using φ0 _ _
    · rfl
end Zk
end QueryPcd
