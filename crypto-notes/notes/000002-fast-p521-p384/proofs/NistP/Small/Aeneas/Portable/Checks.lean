import NistP.Small.Aeneas.Portable.Cpu
import NistP.Small.Aeneas.Portable.Checks.Runs384A
import NistP.Small.Aeneas.Portable.Checks.Runs384B
import NistP.Small.Aeneas.Portable.Checks.Runs384C
import NistP.Small.Aeneas.Portable.Checks.Runs384D
import NistP.Small.Aeneas.Portable.Checks.Writer384_0
import NistP.Small.Aeneas.Portable.Checks.Writer384_1
import NistP.Small.Aeneas.Portable.Checks.Writer384_3
import NistP.Small.Aeneas.Portable.Checks.Runs521A
import NistP.Small.Aeneas.Portable.Checks.Runs521B
import NistP.Small.Aeneas.Portable.Checks.Runs521C
import NistP.Small.Aeneas.Portable.Checks.Runs521D
import NistP.Small.Aeneas.Portable.Checks.Writer521_0
import NistP.Small.Aeneas.Portable.Checks.Writer521_1
import NistP.Small.Aeneas.Portable.Checks.Writer521_3
/-! # The runs and the writers of the portable dumps pass -/
namespace NistP.Small.Aeneas.Port

theorem runs384 (cpu) : ∀ i < 15, ∃ A, runOk (forCpu Lit.portable384 cpu) i A := by
  rw [runOk_cpu]; intro i h
  interval_cases i
  exacts [⟨_, run384_0⟩, ⟨_, run384_1⟩, ⟨_, run384_2⟩, ⟨_, run384_3⟩, ⟨_, run384_4⟩, ⟨_, run384_5⟩, ⟨_, run384_6⟩, ⟨_, run384_7⟩, ⟨_, run384_8⟩, ⟨_, run384_9⟩, ⟨_, run384_10⟩, ⟨_, run384_11⟩, ⟨_, run384_12⟩, ⟨_, run384_13⟩, ⟨_, run384_14⟩]
theorem writers384 (cpu) : ∀ i ∈ [0, 1, 3], ∃ A, writerOk (forCpu Lit.portable384 cpu) i A := by
  rw [writerOk_cpu]; simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, writer384_0⟩, ⟨_, writer384_1⟩, ⟨_, writer384_3⟩⟩

theorem runs521 (cpu) : ∀ i < 15, ∃ A, runOk (forCpu Lit.portable521 cpu) i A := by
  rw [runOk_cpu]; intro i h
  interval_cases i
  exacts [⟨_, run521_0⟩, ⟨_, run521_1⟩, ⟨_, run521_2⟩, ⟨_, run521_3⟩, ⟨_, run521_4⟩, ⟨_, run521_5⟩, ⟨_, run521_6⟩, ⟨_, run521_7⟩, ⟨_, run521_8⟩, ⟨_, run521_9⟩, ⟨_, run521_10⟩, ⟨_, run521_11⟩, ⟨_, run521_12⟩, ⟨_, run521_13⟩, ⟨_, run521_14⟩]
theorem writers521 (cpu) : ∀ i ∈ [0, 1, 3], ∃ A, writerOk (forCpu Lit.portable521 cpu) i A := by
  rw [writerOk_cpu]; simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, writer521_0⟩, ⟨_, writer521_1⟩, ⟨_, writer521_3⟩⟩

end NistP.Small.Aeneas.Port
