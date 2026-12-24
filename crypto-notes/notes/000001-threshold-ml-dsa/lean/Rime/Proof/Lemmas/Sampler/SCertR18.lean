import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full18_0 : full [6, 6, 6, 7, 8, 9, 11] [(2458800, 3770160)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full18_1 : full [6, 6, 6, 7, 8, 9, 10] [(3770160, 3999000)] = true := by decide +kernel

def grp18 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 6, 6, 7, 8, 9, 11], [(2458800, 3770160)]),
  ([6, 6, 6, 7, 8, 9, 10], [(3770160, 3999000)])]

theorem grp18_ok : ∀ g ∈ grp18, full g.1 g.2 = true := by
  intro g hg
  simp only [grp18, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full18_0
  · exact full18_1

end Rime.Lemmas.Sampler.S.Cert
