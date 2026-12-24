import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full15_0 : full [6, 6, 7, 8, 9, 10] [(943920, 1023000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full15_1 : full [6, 6, 7, 7, 9, 10] [(1023000, 1341600)] = true := by decide +kernel

def grp15 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 6, 7, 8, 9, 10], [(943920, 1023000)]),
  ([6, 6, 7, 7, 9, 10], [(1023000, 1341600)])]

theorem grp15_ok : ∀ g ∈ grp15, full g.1 g.2 = true := by
  intro g hg
  simp only [grp15, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full15_0
  · exact full15_1

end Rime.Lemmas.Sampler.S.Cert
