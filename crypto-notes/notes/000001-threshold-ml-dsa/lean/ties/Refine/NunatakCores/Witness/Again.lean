import Refine.NunatakCores.Again
import Refine.NunatakCores.Witness.Keys
/-! # A string that a stored share holds -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Refine.NunatakCores.Proof Classical
open nunatak_cores.profile (Profile)

/-- **Under each row each holder has a share and keys on which one string passes.** Control: another string does not pass (in the proof, the empty one). -/
theorem holds_met (W : Words64) (p : Profile) (h : Row p) (j : Usize) (hj : j.val < p.n.val) :
    ∃ sh k b b', FitShare sh ∧ Either k ∧ sh.group.profile = p ∧ sh.me = j ∧
      nunatak_cores.import.holds.holds sh k b = .ok true ∧ nunatak_cores.import.holds.holds sh k b' = .ok false := by
  obtain ⟨sh, k, f, hk, a, ep, ej, -⟩ := share p h j hj
  have := Keys.vectorBytes_le f.group.row
  have := Keys.umax W
  have l : (sentString sh (List.replicate 64 0)).length = 4709 + vectorBytes sh.group.profile := by
    simp [sentString, dealtString, ended_length, groupBytes_length f.group, Keys.vectors_length f]; omega
  let b : Slice U8 := .from (unbytes (sentString sh (List.replicate 64 0))) (by rw [unbytes_length, l]; omega)
  let b' : Slice U8 := .from [] (by simp)
  obtain ⟨r, er, hr⟩ := spec_imp_exists (((Again.tests W).1 sh f k b).1 hk)
  obtain ⟨r', er', hr'⟩ := spec_imp_exists (((Again.tests W).1 sh f k b').1 hk)
  refine ⟨sh, k, b, b', f, hk, ep, ej, ?_, ?_⟩
  · rw [er, hr.2 ⟨a, List.replicate 64 0, by simp, by simp [b]⟩]
  · rw [er']
    refine congrArg _ (Bool.eq_false_iff.2 fun c => ?_)
    obtain ⟨-, id, -, e⟩ := hr'.1 c
    have := congrArg List.length e
    rw [sentString, ended_length] at this
    simp [b'] at this

end Refine.NunatakCores.Witness
