import Graupel.Adaptive.Statement
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Common
variable {N : ℕ}

theorem falls_suffix (s : Finset (Fin N) → ℤ → Fin N → PMF ℤ) (nx : Shown N → Option (Fin N)) (w : Shown N) :
    ∀ (k : ℕ) (H : Finset (Fin N)) (R : ℤ) (v : Shown N), ¬ v <:+ w → falls s nx k H R v w = 0
  | 0, _, _, v, h => PMF.pure_apply_of_ne _ _ fun e => h (e ▸ List.suffix_rfl)
  | k + 1, H, R, v, h => by
    have z : PMF.pure v w = 0 := PMF.pure_apply_of_ne _ _ fun e => h (e ▸ List.suffix_rfl)
    simp only [falls]
    cases nx v with
    | none => exact z
    | some i =>
      by_cases g : i ∈ H ∧ 2 ≤ #H
      · simp only [if_pos g, PMF.bind_apply]
        exact ENNReal.tsum_eq_zero.2 fun x => by
          rw [falls_suffix s nx w k _ _ _ fun t => h ((List.suffix_cons _ _).trans t), mul_zero]
      · simp only [if_neg g]; exact z

theorem falls_blind {σ υ e e' : ℝ} {c c' : Fin N → ℝ} (nx : Shown N → Option (Fin N)) (w : Shown N)
    (hw : ∀ x ∈ w, c x.1 = c' x.1) : ∀ (k : ℕ) (H : Finset (Fin N)) (R : ℤ) (v : Shown N),
    ∑ j ∈ H, c j + e = ∑ j ∈ H, c' j + e' → falls (link σ υ c e) nx k H R v w = falls (link σ υ c' e') nx k H R v w
  | 0, _, _, _, _ => rfl
  | k + 1, H, R, v, h => by
    simp only [falls]
    cases nx v with
    | none => rfl
    | some i =>
      by_cases g : i ∈ H ∧ 2 ≤ #H
      swap
      · simp only [if_neg g]
      simp only [if_pos g, PMF.bind_apply]
      refine tsum_congr fun x => ?_
      by_cases t : ((i, x) :: v) <:+ w
      · have ci : c i = c' i := hw (i, x) (t.subset List.mem_cons_self)
        have a := add_sum_erase H c g.1
        have b := add_sum_erase H c' g.1
        rw [falls_blind (e' := e') nx w hw k _ _ _ (by linarith)]
        simp only [link, h, ci]
      · rw [falls_suffix _ nx w k _ _ _ t, falls_suffix _ nx w k _ _ _ t, mul_zero, mul_zero]

theorem blind_holds : Blind := by
  intro N σ υ e e' c c' H next k R v h hv
  simp only [chain, h, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun R' => congrArg _ (tsum_congr fun w => ?_)
  split_ifs with q
  · obtain ⟨-, rfl⟩ := Prod.mk.inj q
    exact falls_blind _ _ hv k H R' [] h
  · rfl

end Graupel.Adaptive
