import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full38_0 : full [4, 4, 4, 5, 5, 5, 6, 6, 7, 8, 10] [(1363159200, 1716000000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full38_1 : full [4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 10] [(1716000000, 1891631104), (1891631104, 2044727100)] = true := by decide +kernel

def grp38 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 5, 5, 5, 6, 6, 7, 8, 10], [(1363159200, 1716000000)]),
  ([4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 10], [(1716000000, 1891631104), (1891631104, 2044727100)])]

theorem grp38_ok : ∀ g ∈ grp38, full g.1 g.2 = true := by
  intro g hg
  simp only [grp38, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full38_0
  · exact full38_1

end Rime.Lemmas.Sampler.S.Cert
