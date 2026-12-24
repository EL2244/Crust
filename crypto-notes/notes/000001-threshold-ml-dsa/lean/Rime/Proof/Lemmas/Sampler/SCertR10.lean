import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full10_0 : full [8, 7, 8, 9, 12] [(128700, 154800)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full10_1 : full [8, 7, 8, 9, 11] [(154800, 225000)] = true := by decide +kernel

def grp10 : List (List ℕ × List (ℕ × ℕ)) := [
  ([8, 7, 8, 9, 12], [(128700, 154800)]),
  ([8, 7, 8, 9, 11], [(154800, 225000)])]

theorem grp10_ok : ∀ g ∈ grp10, full g.1 g.2 = true := by
  intro g hg
  simp only [grp10, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full10_0
  · exact full10_1

end Rime.Lemmas.Sampler.S.Cert
