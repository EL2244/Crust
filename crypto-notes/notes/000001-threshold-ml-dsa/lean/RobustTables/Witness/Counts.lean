import RobustTables.Proof.CountsMisses
import Common.Tools.Law

/-! # Controls for the audited set and for the count of attempts

An audit helps only if it is not empty and is drawn after the false attempts are fixed. The process of the count can spoil releases. -/
noncomputable section
namespace RobustTables.Witness
open Common Finset Function Classical
open scoped ENNReal

/-- An empty audit misses every set of attempts. -/
theorem empty_audit (A U : Finset ℕ) : (subsets A 0).toOuterMeasure {K | Disjoint K U} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro K hK
  rw [card_eq_zero.1 (Luck.mem_subsets (Nat.zero_le _) hK).2]
  exact disjoint_empty_left U
/-- So the second bound of `Misses` fails without the premise `1 ≤ a`, for each factor in place of `(b - a)/a`. -/
theorem empty_audit_fails (ρ : ℝ) {A U : Finset ℕ} (hU : U.Nonempty) :
    let miss := ((subsets A 0).toOuterMeasure {K | Disjoint K U}).toReal
    ¬ #U * miss ≤ ρ * (1 - miss) := by
  have : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  simp only [empty_audit, ENNReal.toReal_one, mul_one, sub_self, mul_zero, not_le, this]
/-- If the audited set is known first, all attempts outside it may be false, and all of them are missed. -/
theorem known_audit {A K : Finset ℕ} {a : ℕ} (h : a ≤ #A) (hK : K ∈ (subsets A a).support) :
    A \ K ⊆ A ∧ #(A \ K) = #A - a ∧ Disjoint K (A \ K) := by
  obtain ⟨s, c⟩ := Luck.mem_subsets h hK
  exact ⟨sdiff_subset, by rw [card_sdiff_of_subset s, c], disjoint_sdiff⟩
/-- In the mean, all `b - a` attempts outside a known audited set are false and pass, and no audit meets a false attempt. -/
theorem known_audit_mean {A : Finset ℕ} {a : ℕ} (h : a ≤ #A) :
    mean (subsets A a) (fun K => #(A \ K) * ind (Disjoint K (A \ K))) = (#A - a : ℕ) ∧
      mean (subsets A a) (fun K => ind (¬ Disjoint K (A \ K))) = 0 :=
  ⟨(mean_congr _ fun K hK => by rw [(known_audit h hK).2.1, ind_pos (known_audit h hK).2.2, mul_one]).trans (mean_const _ _),
    (mean_ind_eq_zero _ _).2 fun K hK => not_not.2 (known_audit h hK).2.2⟩

/-- One message, one event, and an audit of one attempt in two. -/
def small : Rates := ⟨1, 1, 1, 1, 1, 1⟩
/-- One of two attempts is false. If the audit misses it, its position passes and Verify refuses. -/
def spoiler : Prog Stroke Stroke.Reply Unit := do
  let _ ← call (R := Stroke.Reply) (.batch {0, 1} {0} 1)
  let _ ← call (R := Stroke.Reply) (.test false (pure (true, false)))
theorem small_rates : 0 ≤ small.ρ ∧ 0 < small.pass ∧ 0 < small.accept ∧ small.accept ≤ 1 := by simp [small]
theorem test_mass : ((pure (true, false) : PMF (Bool × Bool)).toOuterMeasure {y | y.1}).toReal ≤ 1 := by
  rw [← mean_ind, mean_pure']; simp
/-- The process spoils a release with chance one half, where the bound of `Spends` is one. -/
theorem spoils : mean (lawWith small.stroke spoiler {}) (·.2.spoiled) = 1 / 2 ∧ small.f * small.pass * small.ρ = 1 := by
  refine ⟨?_, by simp [small]⟩
  have m : mean (subsets {0, 1} 1) (fun K => ind (Disjoint K {0})) = 1 / 2 := by
    rw [mean_ind, Luck.miss_eq (by simp) (by simp)]; simp
  rw [← m, spoiler, mean_lawWith_call_seq, Rates.stroke, if_pos (by simp [small]; norm_num), mean_map']
  refine mean_congr _ fun K _ => ?_
  rw [mean_lawWith_call_seq, Rates.stroke]
  by_cases d : Disjoint K {0}
  · rw [if_pos d, if_pos ⟨by simp [small], test_mass, by simp⟩, ind_pos d]; simp [lawWith, pure]
  · rw [if_neg d, if_neg (by simp), ind_neg d]; simp [lawWith, pure]
theorem spoils_pos : 0 < mean (lawWith small.stroke spoiler {}) (·.2.spoiled) := by rw [spoils.1]; simp

end RobustTables.Witness
