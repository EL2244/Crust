import Common.Tools.Mean
import Common.Tools.Prog
noncomputable section
namespace Rime.Sess
open Classical Function Common
open scoped ENNReal
variable {β γ : Type} [Zero γ] (q : PMF β) (n : β → Option γ)
def cond : PMF γ := (given q fun b => (n b).isSome).map fun b => (n b).getD 0
def again : PMF (Option γ) := q.bind fun b => (n b).elim (q.map n) fun x => PMF.pure (some x)
def hit : ℝ≥0∞ := mean q fun b => (n b).elim 0 fun _ => 1
omit [Zero γ] in
theorem mean_elim (c : ℝ≥0∞) (φ : γ → ℝ≥0∞) :
    mean q (fun b => (n b).elim c φ) = q.map n none * c + mean q fun b => (n b).elim 0 φ := by
  have : q.map n none = mean q fun b => (n b).elim 1 fun _ => 0 := by
    rw [PMF.map_apply]; exact tsum_congr fun b => by cases h : n b <;> simp [h]
  rw [this, mul_comm, ← mean_mul, ← mean_add]
  exact congrArg _ (funext fun b => by cases n b <;> simp)
omit [Zero γ] in
theorem miss_add_hit : q.map n none + hit q n = 1 := by
  have := mean_elim q n 1 fun _ => 1
  rw [mul_one, show (fun b => (n b).elim (1 : ℝ≥0∞) fun _ => 1) = fun _ => 1 from funext fun b => by cases n b <;> rfl,
    mean_const] at this
  exact this.symm
theorem mean_hit (φ : γ → ℝ≥0∞) : mean q (fun b => (n b).elim 0 φ) = hit q n * mean (cond q n) φ := by
  unfold cond given
  split_ifs with h
  · have e : ∑' b, Set.indicator {x | (n x).isSome} q b = hit q n := tsum_congr fun b => by cases h : n b <;> simp [h]
    have z : hit q n ≠ 0 := by
      obtain ⟨b, hb, hq⟩ := h
      rw [← e]; refine fun z => hq ?_
      simpa [Set.indicator_of_mem hb] using ENNReal.tsum_eq_zero.1 z b
    have t : hit q n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans (miss_add_hit q n).le)
    rw [mean_map, ← mean_mul]
    refine tsum_congr fun b => ?_
    rw [PMF.filter_apply, e]
    cases h : n b with
    | none => simp [h]
    | some x =>
      simp only [h, Option.elim, Option.getD, Set.indicator, Set.mem_ofPred_eq, Option.isSome_some, if_true]
      rw [mul_assoc, ← mul_assoc _ (hit q n), ENNReal.inv_mul_cancel z t, one_mul]
  · have z (ψ : γ → ℝ≥0∞) : mean q (fun b => (n b).elim 0 ψ) = 0 := le_antisymm (mean_le q fun b hb => by
      cases e : n b with
      | none => exact le_rfl
      | some x => exact (h ⟨b, by simp [e], hb⟩).elim) zero_le
    rw [z, hit, z, zero_mul]
theorem mean_again (φ : γ → ℝ≥0∞) : mean (again q n) (fun o => o.elim 1 φ) =
    q.map n none ^ 2 + (q.map n none * hit q n + hit q n) * mean (cond q n) φ := by
  have : mean (again q n) (fun o => o.elim 1 φ) = mean q fun b => (n b).elim (mean q fun b => (n b).elim 1 φ) φ := by
    rw [again, mean_bind]; exact congrArg _ (funext fun b => by cases n b <;> simp)
  rw [this, mean_elim, mean_elim, mean_hit]; ring
omit [Zero γ] in
theorem shares : q.map n none ^ 2 + (q.map n none * hit q n + hit q n) = 1 := by
  rw [← add_assoc, sq, ← mul_add, miss_add_hit, mul_one, miss_add_hit]
theorem cond_le {φ : γ → ℝ≥0∞} (h : ∀ x, φ x ≤ 1) : mean (cond q n) φ ≤ mean (again q n) fun o => o.elim 1 φ := by
  rw [mean_again]
  calc _ = (q.map n none ^ 2 + (q.map n none * hit q n + hit q n)) * mean (cond q n) φ := by rw [shares, one_mul]
    _ ≤ _ := by rw [add_mul]; exact add_le_add_left (mul_le_of_le_one_right' (mean_le _ fun x _ => h x)) _
theorem again_le (φ : γ → ℝ≥0∞) : mean (again q n) (fun o => o.elim 1 φ) ≤ mean (cond q n) φ + q.map n none ^ 2 := by
  rw [mean_again, add_comm]
  exact add_le_add_left (mul_le_of_le_one_left' (le_add_self.trans (shares q n).le)) _
def gather {k : ℕ} (x : Fin k → Option γ) : Option (Fin k → γ) := if ∀ j, (x j).isSome then some fun j => (x j).getD 0 else none
theorem gather_cons {k : ℕ} (a : Option γ) (v : Fin k → Option γ) (c : ℝ≥0∞) (F : (Fin (k + 1) → γ) → ℝ≥0∞) :
    (gather (Fin.cons a v)).elim c F = a.elim c fun a => (gather v).elim c fun v => F (Fin.cons a v) := by
  unfold gather
  cases a with
  | none => rw [if_neg fun h => by simpa using h 0]; rfl
  | some a =>
    by_cases h : ∀ j, (v j).isSome
    · rw [if_pos h, if_pos (Fin.cases rfl h)]
      exact congrArg F (funext (Fin.cases rfl fun _ => rfl))
    · rw [if_neg h, if_neg fun e => h fun j => e j.succ]; rfl
theorem mean_each_succ {α : Type} {k : ℕ} (p : PMF α) (F : (Fin (k + 1) → α) → ℝ≥0∞) :
    mean (each (k + 1) fun _ => p) F = mean p fun a => mean (each k fun _ => p) fun v => F (Fin.cons a v) := by
  simp only [each, mean_bind', mean_pure']
theorem mean_gather_succ {k : ℕ} (F : (Fin (k + 1) → γ) → ℝ≥0∞) :
    mean (each (k + 1) fun _ => again q n) (fun x => (gather x).elim 1 F) = mean (again q n) fun a => a.elim 1 fun a =>
      mean (each k fun _ => again q n) fun v => (gather v).elim 1 fun v => F (Fin.cons a v) := by
  rw [mean_each_succ]
  exact congrArg _ (funext fun a => by simp only [gather_cons]; cases a <;> simp)
theorem each_cond_le : ∀ (k : ℕ) {F : (Fin k → γ) → ℝ≥0∞}, (∀ x, F x ≤ 1) →
    mean (each k fun _ => cond q n) F ≤ mean (each k fun _ => again q n) fun x => (gather x).elim 1 F
  | 0, F, _ => by simp only [each, mean_pure', gather, IsEmpty.forall_iff, if_true, Option.elim]; exact (congrArg F (Subsingleton.elim ..)).le
  | k + 1, F, h => by
    rw [mean_gather_succ, mean_each_succ]
    refine (mean_mono _ fun a _ => each_cond_le k fun x => h _).trans (cond_le q n fun a => mean_le _ fun v _ => ?_)
    cases gather v <;> simp [h]
theorem each_again_le : ∀ (k : ℕ) (F : (Fin k → γ) → ℝ≥0∞),
    mean (each k fun _ => again q n) (fun x => (gather x).elim 1 F) ≤ mean (each k fun _ => cond q n) F + k * q.map n none ^ 2
  | 0, F => by
    simp only [each, mean_pure', gather, IsEmpty.forall_iff, if_true, Option.elim]
    exact (congrArg F (Subsingleton.elim ..)).le.trans le_self_add
  | k + 1, F => by
    rw [mean_gather_succ, mean_each_succ]
    refine (again_le q n _).trans ?_
    refine (add_le_add_left (mean_mono _ fun a _ => each_again_le k _) _).trans (le_of_eq ?_)
    rw [mean_add, mean_const]; push_cast; ring
end Rime.Sess
