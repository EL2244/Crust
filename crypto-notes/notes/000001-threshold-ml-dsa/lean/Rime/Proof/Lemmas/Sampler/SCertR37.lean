import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full37_0 : full [4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10] [(1015839000, 1228950000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full37_1 : full [4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10] [(1228950000, 1363159200)] = true := by decide +kernel

def grp37 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10], [(1015839000, 1228950000)]),
  ([4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10], [(1228950000, 1363159200)])]

theorem grp37_ok : ∀ g ∈ grp37, full g.1 g.2 = true := by
  intro g hg
  simp only [grp37, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full37_0
  · exact full37_1

end Rime.Lemmas.Sampler.S.Cert
