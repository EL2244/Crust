import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full39_0 : full [4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9] [(2044727100, 2080374784)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full39_1 : full [4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 12] [(2080374784, 2516583600)] = true := by decide +kernel

def grp39 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9], [(2044727100, 2080374784)]),
  ([4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 12], [(2080374784, 2516583600)])]

theorem grp39_ok : ∀ g ∈ grp39, full g.1 g.2 = true := by
  intro g hg
  simp only [grp39, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full39_0
  · exact full39_1

end Rime.Lemmas.Sampler.S.Cert
