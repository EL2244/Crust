import Freshet.Proof.Late.Plan
/-! # The budget is paid once

The challenges are read from `H` at the start, when its table is empty. The `cap` inputs are the first 48 bytes of uniform
values, so two of them are equal with chance at most `cap² / 2^384`. At distinct inputs the answers are independent and
uniform, and then the challenges exceed the budget with chance `overBudget`. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived ShortLived.Steps Classical Finset Function
open scoped ENNReal

/-- At distinct points that the table lacks, the answers of `H` are independent and uniform. -/
theorem reads_fresh : ∀ (n : ℕ) (z : Fin n → Bytes) (T : Tab fun _ : Bytes => Out), Injective z → (∀ k, T (z k) = none) →
    ∀ φ : (Fin n → Out) → ℝ≥0∞,
      mean (lawWith (ro fun _ => unif Out) (each n fun k => (call (z k) : Prg Out)) T) (fun r => φ r.1) =
        mean (each n fun _ => unif Out) φ
  | 0, _, _, _, _, φ => by rw [each_zero, each_zero, mean_lawWith_pure, mean_pure']
  | n + 1, z, T, inj, free, φ => by
    rw [each_succ, each_succ, mean_lawWith_call_seq, ro_none _ (free 0), mean_map, mean_bind']
    refine congrArg _ (funext fun o => ?_)
    simp only [mean_lawWith_seq, mean_lawWith_pure, mean_bind', mean_pure']
    refine reads_fresh n (fun i => z i.succ) _ (inj.comp (Fin.succ_injective n)) (fun k => ?_) fun v => φ (Fin.cons o v)
    exact (@update_of_ne _ _ (_) _ _ (inj.ne (Fin.succ_ne_zero k)) _ _).trans (free _)

/-- The first 48 bytes of `n` uniform values are distinct but for `n² / 2^384`. -/
theorem seeds_collide (n : ℕ) :
    mean (each n fun _ => unif Out) (fun v => ind (¬ Injective fun k => take 48 (v k))) ≤ n ^ 2 / 2 ^ 384 := by
  have one : ∀ i j : Fin n, mean (each n fun _ => unif Out) (fun v => ind (i ≠ j ∧ take 48 (v i) = take 48 (v j))) ≤
      1 / 2 ^ 384 := fun i j => by
    by_cases c : i = j
    · simp [c]
    rw [mean_each_update _ i, mean_comm]
    refine mean_le _ fun v _ => ?_
    have := mean_take_set 48 (by norm_num) {take 48 (v j)} 1 (by simp)
    rw [Nat.cast_one] at this
    refine le_trans (mean_ind_mono _ fun a _ h => ?_) this
    rw [update_self, update_of_ne (Ne.symm c)] at h
    exact h.2
  calc _ ≤ mean (each n fun _ => unif Out) (fun v => ind (∃ p ∈ (univ : Finset (Fin n × Fin n)),
        p.1 ≠ p.2 ∧ take 48 (v p.1) = take 48 (v p.2))) := mean_ind_mono _ fun v _ h => by
          obtain ⟨i, j, e, ne⟩ := not_injective_iff.1 h
          exact ⟨(i, j), mem_univ _, ne, e⟩
    _ ≤ ∑ _p : Fin n × Fin n, (1 / 2 ^ 384 : ℝ≥0∞) := (mean_ind_exists_le ..).trans (sum_le_sum fun p _ => one p.1 p.2)
    _ = n ^ 2 / 2 ^ 384 := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one_div, Nat.cast_mul, sq]

variable (S : Signer)
theorem ofReal_overBudget : ENNReal.ofReal (overBudget S) =
    mean (each S.cap fun _ => unif Out) fun o => ind (¬ Fits S.B (List.ofFn fun i => sampleInBall (o i))) := by
  rw [overBudget, pr_eq, ENNReal.ofReal_toReal (oddsAt_ne_top _ _), oddsAt_sample, unif_pi]
  exact congrArg _ (funext fun o => mean_lawWith_pure ..)

/-- The challenges drawn at the start exceed the budget with chance at most `overBudget + cap² / 2^384`. -/
theorem ahead_over : mean (lawWith (ro fun _ => unif Out) (ahead S) fun _ => none)
    (fun r => ind (¬ Fits S.B (List.ofFn fun k : Fin S.cap => r.1.2 k))) ≤
      ENNReal.ofReal (overBudget S) + S.cap ^ 2 / 2 ^ 384 := by
  unfold ahead
  rw [mean_lawWith_sample_seq, unif_pi]
  refine le_trans (mean_le_add_bad _ (g' := fun _ => ENNReal.ofReal (overBudget S))
    (B := fun v : Fin S.cap → Out => ¬ Injective fun k => take 48 (v k)) (fun _ => mean_ind_le_one _ _) fun v _ inj => ?_)
    (add_le_add (mean_const _ _).le (seeds_collide S.cap))
  have fresh := reads_fresh S.cap (fun k => take 48 (v k)) (fun _ => none) (not_not.1 inj) (fun _ => rfl)
    fun o => ind (¬ Fits S.B (List.ofFn fun i => sampleInBall (o i)))
  rw [ofReal_overBudget, ← fresh, mean_lawWith_seq,
    each_map (fun k => (call (take 48 (v k)) : Prg Out)) fun _ => sampleInBall, mean_lawWith_map]
  refine mean_mono _ fun r _ => le_of_eq ?_
  rw [mean_lawWith_pure]
  simp only [Fin.is_lt, dif_pos, Fin.eta]

theorem budget : Budget := fun S 𝒜 => by
  have pos : 0 ≤ overBudget S := ENNReal.toReal_nonneg
  rw [pr_eq (aheadGame S False 𝒜), pr_eq (aheadGame S True 𝒜)]
  refine toReal_le_add_ofReal (oddsAt_ne_top _ _) (by positivity) ?_
  have e : ENNReal.ofReal (overBudget S + S.cap ^ 2 / 2 ^ 384) = ENNReal.ofReal (overBudget S) + S.cap ^ 2 / 2 ^ 384 := by
    rw [ENNReal.ofReal_add pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [e]
  unfold aheadGame
  rw [oddsAt_sample, oddsAt_sample, ← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [oddsAt_sample, oddsAt_sample, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  rw [oddsAt_seq, oddsAt_seq]
  refine (mean_le_add_bad _ (B := fun r => ¬ Fits S.B (List.ofFn fun k : Fin S.cap => r.1.2 k))
    (fun _ => mean_ind_le_one _ _) fun r _ fit => le_of_eq ?_).trans (add_le_add le_rfl (ahead_over S))
  have same : (False → Fits S.B (List.ofFn fun k : Fin S.cap => r.1.2 k)) =
      (True → Fits S.B (List.ofFn fun k : Fin S.cap => r.1.2 k)) := propext ⟨fun _ _ => not_not.1 fit, fun _ => False.elim⟩
  exact congrArg (fun P => oddsAt (_ >>= fun r' : _ × Setting S => testR (look r'.2.table) a P r'.1 r'.2.st) r.2) same
end Freshet.Core.Late
