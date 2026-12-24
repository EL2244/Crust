import LowerBounds.Reductions.Statement.GuessMany
import LowerBounds.Reductions.Proof.GuessToken
/-! # Requests in turn, and repeated branches -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset Function
open scoped ENNReal
variable {m n P : ℕ} {X α β : Type} {Y : X → Type}

theorem retry_none (p : PMF (Option β)) (N : ℕ) :
    mean (retry p N) (fun o => ind (o = none)) = mean p (fun o => ind (o = none)) ^ N := by
  induction N with
  | zero => simp [retry, ind]
  | succ N ih =>
    rw [retry, mean_bind', pow_succ', ← ih, ← mean_mul_const]
    exact mean_congr _ fun o _ => by cases o <;> simp [ind]

theorem retry_some (p : PMF (Option β)) (E : β → Prop) (N : ℕ) :
    mean (retry p N) (fun o => ind (∃ b, o = some b ∧ E b)) ≤ N * mean p fun o => ind (∃ b, o = some b ∧ E b) := by
  induction N with
  | zero => simp [retry, ind]
  | succ N ih =>
    rw [retry, mean_bind', Nat.cast_succ, add_mul, one_mul, add_comm, ← mean_add_const]
    refine mean_mono _ fun o _ => ?_
    cases o with
    | none => exact ih.trans le_add_self
    | some b => simp

theorem unif_mem_le [NeZero P] (J : Finset (Fin P)) {k : ℕ} (h : #J ≤ k) :
    mean (unif (Fin P)) (fun j => ind (j ∈ J)) ≤ k / P := by
  simpa using mean_unif_set (J : Set (Fin P)) k (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h)

namespace Host
variable [NeZero P] (B : Host m Y) (bx : ℕ) (g : Batch m n) (o : Fin n → Fin P → Offer m)

/-- The mean of `F` at the last state, over the runs in which all listed requests get valid answers. -/
def pass (l : List (Fin n)) (s : B.σ) (F : B.σ → ℝ≥0∞) : ℝ≥0∞ := mean (B.run (sweep bx g o l) s) fun r => ind r.1 * F r.2
/-- The mean of `G` at the request on `a`, over the runs that get there. -/
def reach (a : Fin n) (l : List (Fin n)) (s : B.σ) (G : B.σ → ℝ≥0∞) : ℝ≥0∞ :=
  ind (a ∈ l) * B.pass bx g o (l.takeWhile (· ≠ a)) s G

theorem run_pure (a : α) (s : B.σ) : B.run (pure a) s = .pure (a, s) := rfl

theorem mean_sweep_cons (a : Fin n) (l : List (Fin n)) (s : B.σ) (φ : Prop × B.σ → ℝ≥0∞) :
    mean (B.run (sweep bx g o (a :: l)) s) φ = mean (unif (Fin P)) fun i => if i ∈ B.answered bx (g.view a (o a)) s then
      mean (B.run (sweep bx g o l) (B.step (.request a i) s).2) φ else φ (False, (B.step (.request a i) s).2) := by
  rw [sweep, run_sample, mean_bind]
  refine mean_congr _ fun i _ => ?_
  rw [run_request]
  by_cases h : (g.view a (o a)).Valid bx i (B.step (.request a i) s).1
  · rw [if_pos h, if_pos (B.mem_answered.2 h)]
  · rw [if_neg h, if_neg fun h' => h (B.mem_answered.1 h'), run_pure, mean_pure]

theorem pass_nil (s : B.σ) (F : B.σ → ℝ≥0∞) : B.pass bx g o [] s F = F s := by simp [pass, sweep, run_pure, ind]

theorem pass_cons (a : Fin n) (l : List (Fin n)) (s : B.σ) (F : B.σ → ℝ≥0∞) : B.pass bx g o (a :: l) s F =
    mean (unif (Fin P)) fun i => ind (i ∈ B.answered bx (g.view a (o a)) s) * B.pass bx g o l (B.step (.request a i) s).2 F := by
  rw [pass, mean_sweep_cons]
  exact mean_congr _ fun i _ => by split_ifs with h <;> simp [pass, ind, h]

theorem pass_le_one (l : List (Fin n)) (s : B.σ) : B.pass bx g o l s (fun _ => 1) ≤ 1 :=
  mean_le_one _ fun r => by simpa using ind_le_one _

theorem reach_self (a : Fin n) (l : List (Fin n)) (s : B.σ) (G : B.σ → ℝ≥0∞) : B.reach bx g o a (a :: l) s G = G s := by
  simp [reach, ind, pass_nil]

/-- One step towards the request on `b`. -/
theorem reach_step {a : Fin n} {l : List (Fin n)} (ha : a ∉ l) (b : Fin n) (s : B.σ) (G : B.σ → ℝ≥0∞) :
    (mean (unif (Fin P)) fun i => ind (i ∈ B.answered bx (g.view a (o a)) s) *
      B.reach bx g o b l (B.step (.request a i) s).2 G) ≤ B.reach bx g o b (a :: l) s G := by
  by_cases h : a = b
  · subst h; simp [reach, ind_neg ha]
  · simp only [reach]
    rw [List.takeWhile_cons_of_pos (by simpa using h), pass_cons, ← mean_mul,
      ind_congr (show b ∈ a :: l ↔ b ∈ l by simp [Ne.symm h])]
    exact mean_mono _ fun i _ => (mul_left_comm _ _ _).le

/-- All requests pass with chance at most `1/2` for each token of `T`, apart from runs that reach a token of `T` with more
than `ν` valid answers. -/
theorem pass_le {ν : ℕ} (hP : P = 2 * ν) (T : Finset (Fin n)) (l : List (Fin n)) (hl : l.Nodup) (s : B.σ) :
    B.pass bx g o l s (fun _ => 1) ≤ (1 / 2) ^ (l.filter (· ∈ T)).length +
      ∑ a ∈ T, B.reach bx g o a l s fun s => ind (ν < #(B.answered bx (g.view a (o a)) s)) := by
  induction l generalizing s with
  | nil => simp [pass_nil]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have step : B.pass bx g o (a :: l) s (fun _ => 1) ≤
        mean (unif (Fin P)) (fun i => ind (i ∈ B.answered bx (g.view a (o a)) s)) * (1 / 2) ^ (l.filter (· ∈ T)).length +
        ∑ b ∈ T, B.reach bx g o b (a :: l) s fun s => ind (ν < #(B.answered bx (g.view b (o b)) s)) := by
      rw [pass_cons]
      refine (mean_mono _ fun i _ => mul_le_mul_right (ih hl _) _).trans ?_
      simp only [mul_add, mean_add, mean_mul_const, mul_sum, mean_sum]
      exact add_le_add le_rfl (sum_le_sum fun b _ => B.reach_step bx g o ha b s _)
    by_cases hT : a ∈ T
    · by_cases hb : ν < #(B.answered bx (g.view a (o a)) s)
      · refine (B.pass_le_one bx g o _ s).trans (le_add_left (le_trans ?_ (single_le_sum (fun _ _ => zero_le) hT)))
        rw [reach_self, ind_pos hb]
      · rw [List.filter_cons_of_pos (by simpa using hT), List.length_cons, pow_succ']
        refine step.trans (add_le_add (mul_le_mul_left ((unif_mem_le _ (not_lt.1 hb)).trans ?_) _) le_rfl)
        have : (ν : ℝ≥0∞) ≠ 0 := by have := NeZero.ne P; exact_mod_cast (by omega : ν ≠ 0)
        rw [hP, Nat.cast_mul, Nat.cast_ofNat, ← ENNReal.mul_div_mul_right 1 2 this (by simp), one_mul]
    · rw [List.filter_cons_of_neg (by simpa using hT)]
      exact step.trans (add_le_add (mul_le_of_le_one_left' (mean_ind_le_one _ _)) le_rfl)

/-- A run stops only at a token that it reaches and that gets no valid answer. -/
theorem stop_le (l : List (Fin n)) (hl : l.Nodup) (s : B.σ) :
    mean (B.run (sweep bx g o l) s) (fun r => ind (¬ r.1)) ≤ ∑ a, B.reach bx g o a l s fun s =>
      mean (unif (Fin P)) fun i => ind (i ∉ B.answered bx (g.view a (o a)) s) := by
  induction l generalizing s with
  | nil => simp [sweep, run_pure, ind]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [mean_sweep_cons, ← add_sum_erase _ _ (mem_univ a), reach_self]
    calc _ ≤ mean (unif (Fin P)) fun i => ind (i ∉ B.answered bx (g.view a (o a)) s) + ∑ b ∈ univ.erase a,
          ind (i ∈ B.answered bx (g.view a (o a)) s) * B.reach bx g o b l (B.step (.request a i) s).2 fun s =>
            mean (unif (Fin P)) fun i => ind (i ∉ B.answered bx (g.view b (o b)) s) := mean_mono _ fun i _ => by
          split_ifs with h
          · refine (ih hl _).trans (le_add_left (le_of_eq ?_))
            rw [← add_sum_erase _ _ (mem_univ a), reach, ind_neg ha]
            simp [ind_pos h]
          · exact (ind_le_one _).trans (ind_pos h ▸ le_self_add)
      _ ≤ _ := by
          rw [mean_add, mean_sum]
          exact add_le_add le_rfl (sum_le_sum fun b _ => B.reach_step bx g o ha b s _)
end Host

theorem others_nodup (t : Fin n) : (others t).Nodup := (List.nodup_finRange n).filter _
theorem mem_others {t a : Fin n} : a ∈ others t ↔ t ≠ a := by simp [others, @eq_comm _ a t]
theorem others_count {t : Fin n} {T : Finset (Fin n)} (ht : t ∈ T) : ((others t).filter (· ∈ T)).length = #T - 1 := by
  rw [← List.toFinset_card_of_nodup ((others_nodup t).filter _), ← card_erase_of_mem ht]
  congr 1; ext a; simp [others, and_comm]

theorem count_halves (b : ℕ) : (b : ℝ≥0∞) * (1 / 2) ^ (b - 1) ≤ 1 := by
  rcases b with _ | b
  · simp
  · rw [Nat.add_sub_cancel, one_div, ← ENNReal.inv_pow, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast Nat.lt_two_pow_self)
end LowerBounds.Reductions.Guess
