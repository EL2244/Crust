import Refine.NunatakCores.Witness.Party
import Refine.NunatakCores.Statement.Runs
/-! # A run with a step -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)

/-- **A run reaches Start:** a pass on values of zeros, then an entry that sends the top. -/
theorem run_starts (P : Party) (A : Approval) (hp : P.share.group.profile = oneBlock) :
    ∃ m log key x, Run oneBlock m log ∧ .sent key 0 (bytes A.message.val) x ∈ log := by
  obtain ⟨ho, hm, -⟩ := made_fits
  obtain ⟨names, e⟩ := made_passes Flying
  have r := Run.new.pass (p := oneBlock) oneOrder zeroMade ho hm.apart.1 (by simp)
  generalize (⟨[], []⟩ : Memory Flying).pass oneOrder zeroMade = m at e r
  have found : m.attempt (List.replicate 8 0) 0 = some 0 := by
    simp only [Memory.attempt, e, List.findIdx?_cons]
    rw [if_pos (by decide +kernel)]
  have cut : ((List.replicate 10 (0 : Fin 256)).drop 1).take 8 = List.replicate 8 0 := rfl
  have k : ((List.replicate 10 (0 : Fin 256)).getD 9 0).val = 0 := rfl
  obtain ⟨x, m', ent⟩ : ∃ x m', Signer.entry P A m (List.replicate 10 0) = some (.ok (0, x), m') := by
    simp only [Signer.entry, cut]
    rw [if_neg (by simp), k, found]
    simp [e, Signer.start]
  refine ⟨_, _, (List.replicate 64 0, 0), x, r.entry P A _ 0 x m' hp ent, List.mem_append_left _ ?_⟩
  rw [events, Signer.target, cut, k, found]
  simp [e]

end Refine.NunatakCores.Witness
