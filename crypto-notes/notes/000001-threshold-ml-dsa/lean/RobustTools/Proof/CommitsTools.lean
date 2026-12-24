import RobustTools.Statement.Commits
import Common.Tools.Given
import Common.Tools.OracleTable
/-! General steps for commit and reveal: the chance of a first wrong answer, guesses under a symmetry, and the two short claims. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common
open scoped ENNReal

namespace Commit
section Lose
variable {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (Wrong : (x : Q) → σ → R x → Prop)
/-- The chance that some answer of the host is wrong. -/
def lose : Prog Q R α → σ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, s => mean p fun b => lose (k b) s
  | .ask x k, s => mean (h x s) fun r => if Wrong x s r.1 then 1 else lose (k r.1) r.2

theorem lose_le_one (p : Prog Q R α) (s : σ) : lose h Wrong p s ≤ 1 := by
  induction p generalizing s with
  | ret a => exact zero_le
  | draw p k ih => exact mean_le_one _ fun b => ih b s
  | ask x k ih => exact mean_le_one _ fun r => by split_ifs; exacts [le_rfl, ih _ _]

variable {h Wrong}
/-- Two hosts that differ at wrong answers only. -/
theorem le_lose {h' : (x : Q) → σ → PMF (R x × σ)}
    (step : ∀ x s, ∃ (β : Type) (p : PMF β) (a a' : β → R x × σ), h x s = p.map a ∧ h' x s = p.map a' ∧ ∀ b, ¬ Wrong x s (a b).1 → a b = a' b)
    {F : α → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (p : Prog Q R α) (s : σ) :
    mean (lawWith h p s) (fun r => F r.1) ≤ mean (lawWith h' p s) (fun r => F r.1) + lose h Wrong p s := by
  induction p generalizing s with
  | ret a => exact le_self_add
  | draw p k ih =>
    simp only [lawWith, mean_bind, lose, ← mean_add]
    exact mean_mono _ fun b _ => ih b s
  | ask x k ih =>
    obtain ⟨β, q, a, a', e, e', same⟩ := step x s
    simp only [lawWith, mean_bind, lose, e, e', mean_map, ← mean_add]
    refine mean_mono _ fun b _ => ?_
    by_cases w : Wrong x s (a b).1
    · rw [if_pos w]; exact (mean_le_one _ fun r => hF _).trans le_add_self
    · rw [if_neg w, ← same b w]; exact ih _ _
end Lose

/-- A coordinate of a uniform table may be drawn again. -/
theorem mean_redraw {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] (i : ι) (g : (ι → X) → ℝ≥0∞) :
    mean (unif (ι → X)) g = mean (unif X) fun a => mean (unif (ι → X)) fun w => g (update w i a) := by
  let e : X × (ι → X) ≃ X × (ι → X) :=
    ⟨fun y => (y.2 i, update y.2 i y.1), fun y => (y.2 i, update y.2 i y.1), fun y => by simp, fun y => by simp⟩
  rw [← mean_unif_prod fun y : X × (ι → X) => g (update y.2 i y.1)]
  have := mean_unif_equiv e fun y => g y.2
  rw [mean_unif_prod fun y : X × (ι → X) => g y.2] at this
  exact (this.trans (mean_const _ (mean (unif (ι → X)) g))).symm

/-- Let symmetries of the table keep the test `K`, and let at most one of them lead a table into the event `E`. -/
theorem guess {W D : Type} [Fintype W] [Nonempty W] [Fintype D] [Nonempty D] {K E : W → Prop} (τ : D → W ≃ W)
    (keeps : ∀ d w, K (τ d w) ↔ K w) (once : ∀ w d d', K w → E (τ d w) → E (τ d' w) → d = d') :
    mean (unif W) (fun w => ind (K w ∧ E w)) ≤ 1 / Fintype.card D * mean (unif W) fun w => ind (K w) := by
  rw [← mean_const (unif D) (mean (unif W) fun w => ind (K w ∧ E w)),
    mean_congr (unif D) fun d _ => (mean_unif_equiv (τ d) fun w => ind (K w ∧ E w)).symm, mean_comm, ← mean_mul]
  refine mean_mono _ fun w _ => ?_
  by_cases k : K w
  · rw [ind_pos k, mul_one]
    refine le_trans (mean_ind_mono _ (E' := fun d => d ∈ {d | E (τ d w)}) fun d _ e => e.2) ((mean_unif_set _ 1 ?_).trans (by simp))
    exact Set.encard_le_one_iff.2 fun d d' a b => once w d d' k a b
  · simp [keeps, k]

section Pick
variable {V : Type} [AddCommGroup V] (I : AddSubgroup V)
theorem pick_mem (u : V) : pick I u ∈ I := by
  have := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk u : V ⧸ I))
  rwa [neg_add_eq_sub] at this
theorem pick_add (u : V) {d : V} (hd : d ∈ I) : pick I (u + d) = pick I u + d := by
  rw [pick, pick, QuotientAddGroup.mk_add_of_mem u hd]; abel
theorem pick_bot (u : V) : pick ⊥ u = 0 := AddSubgroup.mem_bot.1 (pick_mem ⊥ u)
end Pick

theorem fixed_seq {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (k a)).symm
  | draw p f ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x f ih => exact ih _

theorem fixed_leaves {H : Type} {S : Committing H} (h : S.Hash → S.Dg) (κ : S.Key) (E : H → S.Entry × S.Salt) (ls : List H) :
    fixed h (Committing.leaves κ E ls) = .pure fun l => if l ∈ ls then some (h (.commit κ l (E l).1 (E l).2)) else none := by
  induction ls with
  | nil => simp [Committing.leaves, Prog.pure_eq, fixed]
  | cons l ls ih =>
    show fixed h (Committing.leaves κ E ls >>= _) = _
    rw [fixed_seq, ih, PMF.pure_bind]
    refine congrArg PMF.pure (funext fun l' => ?_)
    by_cases e : l' = l <;> simp [e]
end Commit

theorem picks : Picks := fun V _ _ I => by
  refine ⟨PMF.ext fun y => ?_, Commit.pick_bot⟩
  have ne : (unif V).toOuterMeasure {x | x ∈ I} ≠ 0 := event_ne_zero_iff.2 ⟨0, I.zero_mem, by simp⟩
  have same (a b : I) : (unif V).map (pick I) a = (unif V).map (pick I) b := by
    rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight (a - b : V))]
    refine mean_congr _ fun u _ => ind_congr ?_
    rw [Equiv.coe_addRight, Commit.pick_add I u (I.sub_mem a.2 b.2)]
    constructor <;> intro e
    · exact add_right_cancel (b := (a - b : V)) (e.trans (by abel))
    · rw [e]; abel
  have out (a : V) (ha : a ∉ I) : (unif V).map (pick I) a = 0 := by
    rw [← mean_ind_eq, mean_map, mean_ind_eq_zero]
    exact fun u _ e => ha (e ▸ Commit.pick_mem I u)
  rw [given_apply ne]
  split_ifs with hy
  · have flat (p : PMF V) (c : ℝ≥0∞) (h1 : ∀ a ∈ I, p a = c) (h0 : ∀ a ∉ I, p a = 0) : (#{a | a ∈ I} : ℕ) * c = 1 := by
      rw [← p.tsum_coe, tsum_fintype, ← sum_filter_add_sum_filter_not univ (· ∈ I), sum_eq_zero fun a ha => h0 a (mem_filter.1 ha).2,
        add_zero, sum_congr rfl fun a ha => h1 a (mem_filter.1 ha).2, sum_const, nsmul_eq_mul]
    have a := flat _ _ (fun a ha => same ⟨a, ha⟩ ⟨y, hy⟩) out
    have b := flat (given (unif V) (· ∈ I)) (unif V y * ((unif V).toOuterMeasure {x | x ∈ I})⁻¹)
      (fun a ha => by rw [given_apply ne, if_pos ha, unif_apply, unif_apply]) fun a ha => by rw [given_apply ne, if_neg ha, zero_mul]
    exact (ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at a)).trans
      (ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at b)).symm
  · rw [zero_mul]; exact out y hy

theorem trueLists : TrueLists := fun H _ S h κ a E zero => by
  show fixed h (Committing.leaves κ E _ >>= _) = _
  rw [Commit.fixed_seq, Commit.fixed_leaves, PMF.pure_bind]
  simp only [Finset.mem_toList]
  exact congrArg PMF.pure (eq_true ⟨rfl, zero⟩)

end RobustTools.Proof
