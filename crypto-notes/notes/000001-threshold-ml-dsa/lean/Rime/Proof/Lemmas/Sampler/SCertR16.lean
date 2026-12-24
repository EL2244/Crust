import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full16_0 : full [6, 6, 7, 7, 8, 10] [(1341600, 1350000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full16_1 : full [6, 6, 6, 7, 8, 10] [(1350000, 1847296), (1847296, 2000700)] = true := by decide +kernel

def grp16 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 6, 7, 7, 8, 10], [(1341600, 1350000)]),
  ([6, 6, 6, 7, 8, 10], [(1350000, 1847296), (1847296, 2000700)])]

theorem grp16_ok : ∀ g ∈ grp16, full g.1 g.2 = true := by
  intro g hg
  simp only [grp16, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full16_0
  · exact full16_1

end Rime.Lemmas.Sampler.S.Cert
