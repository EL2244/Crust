import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full30_0 : full [4, 5, 5, 5, 6, 6, 7, 8, 9, 12] [(130023424, 156000000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full30_1 : full [4, 4, 5, 5, 6, 6, 7, 8, 9, 12] [(156000000, 157287600)] = true := by decide +kernel

def grp30 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 5, 5, 5, 6, 6, 7, 8, 9, 12], [(130023424, 156000000)]),
  ([4, 4, 5, 5, 6, 6, 7, 8, 9, 12], [(156000000, 157287600)])]

theorem grp30_ok : ∀ g ∈ grp30, full g.1 g.2 = true := by
  intro g hg
  simp only [grp30, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full30_0
  · exact full30_1

end Rime.Lemmas.Sampler.S.Cert
