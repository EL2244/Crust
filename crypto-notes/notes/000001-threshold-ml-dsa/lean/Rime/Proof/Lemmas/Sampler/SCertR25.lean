import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full25_0 : full [6, 5, 5, 6, 6, 7, 8, 9] [(31952700, 32505856)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full25_1 : full [6, 5, 5, 6, 6, 7, 8, 9, 12] [(32505856, 39322800)] = true := by decide +kernel

def grp25 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 5, 6, 6, 7, 8, 9], [(31952700, 32505856)]),
  ([6, 5, 5, 6, 6, 7, 8, 9, 12], [(32505856, 39322800)])]

theorem grp25_ok : ∀ g ∈ grp25, full g.1 g.2 = true := by
  intro g hg
  simp only [grp25, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full25_0
  · exact full25_1

end Rime.Lemmas.Sampler.S.Cert
