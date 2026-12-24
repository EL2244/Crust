import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Fields
/-! # The checks do not see the words CPU and PACE -/
namespace NistP.Small.Aeneas.Port
variable (D : Dump) (cpu : ℕ)

theorem constant_cpu : (forCpu D cpu).constant = D.constant := by
  funext i
  simp only [Dump.constant, forCpu]
  congr 1
  refine List.ext_getElem? fun j => ?_
  simp only [slot, List.getElem?_take, List.getElem?_drop, List.getElem?_set]
  split_ifs <;> first | rfl | omega

theorem consts_cpu : (forCpu D cpu).consts = D.consts := by simp only [Dump.consts, constant_cpu]; rfl
theorem runOk_cpu : runOk (forCpu D cpu) = runOk D := by
  funext i A
  simp only [runOk, tree, treeFor, env, start, watched, consts_cpu, constant_cpu]; rfl
theorem writerOk_cpu : writerOk (forCpu D cpu) = writerOk D := by
  funext i A
  simp only [writerOk, writerTree, env, start, consts_cpu, constant_cpu]; rfl

end NistP.Small.Aeneas.Port
