import Pingo.Folding.Proof.Algebra
import Common.Tools.Law
import Common.Tools.StatDistBind

/-! # The values of an honest folding are uniform -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal
variable {F : Type} [Field F]

/-- The weight of place `i` in the last value: a product of one factor `s` or `1 - s` for each level. -/
def factor : (n : ℕ) → (Fin n → F) → ℕ → F
  | 0, _, _ => 1
  | n + 1, s, i => if i < 2 ^ n then (1 - s 0) * factor n (Fin.tail s) i else s 0 * factor n (Fin.tail s) (i - 2 ^ n)

/-- The last value of a folding. -/
def folded (n : ℕ) (s : Fin n → F) (X : ℕ → F) : F := ∑ i ∈ range (2 ^ n), factor n s i * X i

theorem folded_zero (s : Fin 0 → F) (X : ℕ → F) : folded 0 s X = X 0 := by simp [folded, factor]
theorem folded_succ (n : ℕ) (s : Fin (n + 1) → F) (X : ℕ → F) :
    folded (n + 1) s X = folded n (Fin.tail s) (halve (2 ^ n) (s 0) X) := by
  simp only [folded, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [factor, mem_range.1 hi, if_true, add_lt_iff_neg_left, not_lt_zero', if_false, add_tsub_cancel_left, halve]
  ring
theorem factor_ne : ∀ (n : ℕ) (s : Fin n → F), (∀ l, s l ≠ 0 ∧ s l ≠ 1) → ∀ i, factor n s i ≠ 0
  | 0, _, _, _ => one_ne_zero
  | n + 1, s, h, i => by
    have ih := factor_ne n (Fin.tail s) fun l => h l.succ
    rw [factor]
    split_ifs
    · exact mul_ne_zero (sub_ne_zero.2 (h 0).2.symm) (ih _)
    · exact mul_ne_zero (h 0).1 (ih _)
theorem folded_update {n p : ℕ} (hp : p < 2 ^ n) (s : Fin n → F) (X : ℕ → F) (z : F) :
    folded n s (update X p z) = ∑ i ∈ (range (2 ^ n)).erase p, factor n s i * X i + factor n s p * z := by
  rw [folded, ← sum_erase_add _ _ (mem_range.2 hp), update_self]
  congr 1
  exact sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]

variable [Fintype F] {σ : Type} (h : F × F → σ → PMF (F × σ))

theorem mean_unif_cons {β : Type} [Fintype β] [Nonempty β] (n : ℕ) (g : (Fin (n + 1) → β) → ℝ≥0∞) :
    mean (unif (Fin (n + 1) → β)) g = mean (unif β) fun b => mean (unif (Fin n → β)) fun r => g (Fin.cons b r) := by
  rw [← mean_unif_congr (Fin.consEquiv fun _ => β), mean_unif_prod]; rfl

theorem mean_ideal_succ (n : ℕ) (a : σ) (φ : Shown F (n + 1) × σ → ℝ≥0∞) :
    mean (lawWith h (ideal (n + 1)) a) φ = mean (unif (F × F)) fun v => mean (h v a) fun r =>
      mean (lawWith h (ideal n) r.2) fun t => φ (t.1.cons v r.1, t.2) := by
  simp only [ideal, mean_lawWith_seq, mean_lawWith_sample, lawWith_call, mean_lawWith_pure]

/-- Under uniform masks the pairs are uniform, and the last value is the folded vector. -/
theorem mean_fold : ∀ (n : ℕ) (X Y : ℕ → F) (a : σ) (φ : Shown F n × σ → ℝ≥0∞),
    mean (unif (Fin n → F × F)) (fun μ => mean (lawWith h (fold n X Y μ) a) φ) =
      mean (lawWith h (ideal n) a) fun r => φ (⟨r.1.v, r.1.s, folded n r.1.s X⟩, r.2)
  | 0, X, Y, a, φ => by
    simp only [fold, ideal, mean_lawWith_sample_seq, mean_lawWith_pure, folded_zero, mean_const]
  | n + 1, X, Y, a, φ => by
    rw [mean_unif_cons, mean_ideal_succ]
    let c := sent (2 ^ n) X Y 0
    rw [← mean_unif_equiv (Equiv.subLeft c)]
    refine congrArg _ (funext fun v => ?_)
    have e : sent (2 ^ n) X Y (Equiv.subLeft c v) = v := by ext <;> simp [c, sent]
    simp only [fold, Fin.cons_zero, Fin.tail_cons, e, mean_lawWith_seq, lawWith_call, mean_lawWith_pure]
    rw [mean_comm]
    refine congrArg _ (funext fun r => ?_)
    rw [mean_fold n]
    simp only [Shown.cons, folded_succ, Fin.cons_zero, Fin.tail_cons]

/-- The last value of `ideal` may be drawn anew. -/
theorem mean_ideal : ∀ (n : ℕ) (a : σ) (φ : Shown F n × σ → ℝ≥0∞),
    mean (lawWith h (ideal n) a) φ =
      mean (lawWith h (ideal n) a) fun r => mean (unif F) fun x => φ (⟨r.1.v, r.1.s, x⟩, r.2)
  | 0, a, φ => by simp only [ideal, mean_lawWith_sample_seq, mean_lawWith_pure, mean_const]
  | n + 1, a, φ => by
    rw [mean_ideal_succ, mean_ideal_succ]
    refine congrArg _ (funext fun v => congrArg _ (funext fun r => ?_))
    rw [mean_ideal n]; rfl

theorem real_bind (n : ℕ) (X Y : ℕ → F) (p : ℕ) (M : PMF ((Fin n → F × F) × F)) (a : σ) :
    lawWith h (real n X Y p M) a = M.bind fun b => lawWith h (fold n (update X p b.2) Y b.1) a := rfl

theorem real_unif (n : ℕ) (X Y : ℕ → F) (p : ℕ) (a : σ) :
    lawWith h (real n X Y p (unif _)) a = (lawWith h (ideal n) a).bind fun r =>
      (unif F).map fun z => (⟨r.1.v, r.1.s, folded n r.1.s (update X p z)⟩, r.2) := by
  refine ext_mean fun φ => ?_
  rw [real_bind, mean_bind, mean_unif_prod, mean_comm]
  simp only [mean_fold, mean_bind, mean_map]
  exact mean_comm ..

theorem ideal_again (n : ℕ) (a : σ) :
    lawWith h (ideal n) a = (lawWith h (ideal n) a).bind fun r => (unif F).map fun x => (⟨r.1.v, r.1.s, x⟩, r.2) :=
  ext_mean fun φ => by rw [mean_ideal]; simp only [mean_bind, mean_map]

theorem last_uniform {n p : ℕ} (hp : p < 2 ^ n) (X : ℕ → F) (r : Shown F n × σ) (hr : ∀ l, r.1.s l ≠ 0 ∧ r.1.s l ≠ 1) :
    ((unif F).map fun z => ((⟨r.1.v, r.1.s, folded n r.1.s (update X p z)⟩ : Shown F n), r.2)) =
      (unif F).map fun x => (⟨r.1.v, r.1.s, x⟩, r.2) := by
  refine ext_mean fun φ => ?_
  simp only [mean_map, folded_update hp]
  exact mean_unif_equiv ((Equiv.mulLeft₀ _ (factor_ne n _ hr p)).trans (Equiv.addLeft _))
    fun x => φ (⟨r.1.v, r.1.s, x⟩, r.2)

theorem excess_real {n p : ℕ} (hp : p < 2 ^ n) (X Y : ℕ → F) (M : PMF ((Fin n → F × F) × F)) (a : σ) :
    excess (lawWith h (real n X Y p M) a) (lawWith h (ideal n) a) ≤
      excess M (unif _) + mean (lawWith h (ideal n) a) fun r => ind (∃ l, r.1.s l = 0 ∨ r.1.s l = 1) := by
  refine (excess_triangle _ (lawWith h (real n X Y p (unif _)) a) _).trans (add_le_add (excess_bind_left ..) ?_)
  rw [real_unif, mean_ind]
  conv_lhs => arg 2; rw [ideal_again]
  refine excess_bind_of_bad _ _ fun r _ hr => last_uniform hp X r fun l => ?_
  simpa [not_or] using not_exists.1 hr l

theorem hidesNear : HidesNear := by
  intro F _ _ n X Y p hp M σ h a
  simpa only [ofReal_statDist] using excess_real h hp X Y M a

theorem ideal_coins {P : F → Prop} (hh : ∀ v a, ∀ r ∈ (h v a).support, P r.1) : ∀ (n : ℕ) (a : σ),
    mean (lawWith h (ideal n) a) (fun r => ind (∃ l, ¬ P (r.1.s l))) = 0
  | 0, a => by simp [ind_neg]
  | n + 1, a => by
    rw [mean_ideal_succ]
    refine le_antisymm (mean_le _ fun v _ => mean_le _ fun r hr => le_trans (mean_ind_mono _ fun t _ ⟨l, hl⟩ => ?_)
      (ideal_coins hh n r.2).le) zero_le
    refine Fin.cases (fun e => absurd (hh v a r hr) e) (fun l e => ⟨l, e⟩) l hl

theorem hides : Hides := by
  intro F _ _ n X Y p hp σ h hh a
  rw [real_unif]
  conv_rhs => rw [ideal_again]
  refine bind_congr_support _ fun r hr => last_uniform hp X r fun l => ?_
  have := (mean_ind_eq_zero _ _).1 (ideal_coins h (P := fun s => s ≠ 0 ∧ s ≠ 1) hh n a) r hr
  exact not_not.1 (not_exists.1 this l)

/-- If each level gives a coin in `B` with chance at most `δ` on a uniform pair, then `n` levels do so with chance at most
`n δ`. The states meet an invariant with a budget of levels. -/
theorem ideal_bad {B : F → Prop} {Inv : ℕ → σ → Prop} {δ : ℝ≥0∞}
    (hi : ∀ m a v, Inv (m + 1) a → ∀ r ∈ (h v a).support, Inv m r.2)
    (hb : ∀ m a, Inv (m + 1) a → mean (unif (F × F)) (fun v => mean (h v a) fun r => ind (B r.1)) ≤ δ) :
    ∀ (n : ℕ) (a : σ), Inv n a → mean (lawWith h (ideal n) a) (fun r => ind (∃ l, B (r.1.s l))) ≤ n * δ
  | 0, a, _ => by simp [ind_neg]
  | n + 1, a, ha => by
    rw [mean_ideal_succ]
    calc _ ≤ mean (unif (F × F)) fun v => mean (h v a) fun r => ind (B r.1) + n * δ := by
          refine mean_mono _ fun v _ => mean_mono _ fun r hr => ?_
          refine le_trans (mean_mono _ fun t _ => (ind_mono ?_).trans (ind_or_le (B r.1) (∃ l, B (t.1.s l)))) ?_
          · rintro ⟨l, hl⟩
            exact Fin.cases (fun e => .inl e) (fun l e => .inr ⟨l, e⟩) l hl
          · rw [mean_add, mean_const]; gcongr; exact ideal_bad hi hb n r.2 (hi n a v ha r hr)
      _ ≤ δ + n * δ := by simp only [mean_add_const]; gcongr; exact hb n a ha
      _ = (n + 1 : ℕ) * δ := by push_cast; ring

end Pingo.Folding
