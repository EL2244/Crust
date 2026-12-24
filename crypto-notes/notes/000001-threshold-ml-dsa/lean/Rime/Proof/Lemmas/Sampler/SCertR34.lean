import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full34_0 : full [4, 4, 4, 5, 5, 6, 6, 7, 8, 10] [(468000000, 472907776), (472907776, 511184700)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full34_1 : full [4, 4, 4, 5, 5, 6, 6, 7, 8, 9] [(511184700, 520093696)] = true := by decide +kernel

def grp34 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 5, 5, 6, 6, 7, 8, 10], [(468000000, 472907776), (472907776, 511184700)]),
  ([4, 4, 4, 5, 5, 6, 6, 7, 8, 9], [(511184700, 520093696)])]

theorem grp34_ok : ∀ g ∈ grp34, full g.1 g.2 = true := by
  intro g hg
  simp only [grp34, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full34_0
  · exact full34_1

end Rime.Lemmas.Sampler.S.Cert
