import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full04_0 : full [10, 10, 11] [(10800, 11700)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full04_1 : full [10, 9, 11] [(11700, 15600)] = true := by decide +kernel

def grp04 : List (List ℕ × List (ℕ × ℕ)) := [
  ([10, 10, 11], [(10800, 11700)]),
  ([10, 9, 11], [(11700, 15600)])]

theorem grp04_ok : ∀ g ∈ grp04, full g.1 g.2 = true := by
  intro g hg
  simp only [grp04, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full04_0
  · exact full04_1

end Rime.Lemmas.Sampler.S.Cert
