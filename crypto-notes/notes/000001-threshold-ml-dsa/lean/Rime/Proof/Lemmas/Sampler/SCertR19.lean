import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full19_0 : full [6, 6, 6, 7, 7, 9, 10] [(3999000, 4500000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full19_1 : full [6, 5, 6, 7, 7, 9, 10] [(4500000, 4950000)] = true := by decide +kernel

def grp19 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 6, 6, 7, 7, 9, 10], [(3999000, 4500000)]),
  ([6, 5, 6, 7, 7, 9, 10], [(4500000, 4950000)])]

theorem grp19_ok : ∀ g ∈ grp19, full g.1 g.2 = true := by
  intro g hg
  simp only [grp19, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full19_0
  · exact full19_1

end Rime.Lemmas.Sampler.S.Cert
