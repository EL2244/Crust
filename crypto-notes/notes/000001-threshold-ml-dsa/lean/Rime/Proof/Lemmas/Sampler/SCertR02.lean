import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full02_0 : full [10, 12] [(2760, 3600)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full02_1 : full [10, 11] [(3600, 5520)] = true := by decide +kernel

def grp02 : List (List ℕ × List (ℕ × ℕ)) := [
  ([10, 12], [(2760, 3600)]),
  ([10, 11], [(3600, 5520)])]

theorem grp02_ok : ∀ g ∈ grp02, full g.1 g.2 = true := by
  intro g hg
  simp only [grp02, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full02_0
  · exact full02_1

end Rime.Lemmas.Sampler.S.Cert
