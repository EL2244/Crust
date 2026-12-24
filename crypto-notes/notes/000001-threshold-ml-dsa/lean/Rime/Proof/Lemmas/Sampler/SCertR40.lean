import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full40_0 : full [4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 11] [(2516583600, 3073500000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full40_1 : full [4, 4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 11] [(3073500000, 3858761520)] = true := by decide +kernel

def grp40 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 11], [(2516583600, 3073500000)]),
  ([4, 4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 11], [(3073500000, 3858761520)])]

theorem grp40_ok : ∀ g ∈ grp40, full g.1 g.2 = true := by
  intro g hg
  simp only [grp40, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full40_0
  · exact full40_1

end Rime.Lemmas.Sampler.S.Cert
