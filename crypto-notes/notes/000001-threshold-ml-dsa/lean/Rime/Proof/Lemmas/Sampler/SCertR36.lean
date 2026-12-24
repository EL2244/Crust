import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full36_0 : full [4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 11] [(769500000, 964691760)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full36_1 : full [4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 10] [(964691760, 1015839000)] = true := by decide +kernel

def grp36 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 11], [(769500000, 964691760)]),
  ([4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 10], [(964691760, 1015839000)])]

theorem grp36_ok : ∀ g ∈ grp36, full g.1 g.2 = true := by
  intro g hg
  simp only [grp36, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full36_0
  · exact full36_1

end Rime.Lemmas.Sampler.S.Cert
