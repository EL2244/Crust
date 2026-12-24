import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full26_0 : full [6, 5, 5, 6, 6, 7, 8, 9, 11] [(39322800, 49500000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full26_1 : full [6, 5, 5, 5, 6, 7, 8, 9, 11] [(49500000, 60294960)] = true := by decide +kernel

def grp26 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 5, 6, 6, 7, 8, 9, 11], [(39322800, 49500000)]),
  ([6, 5, 5, 5, 6, 7, 8, 9, 11], [(49500000, 60294960)])]

theorem grp26_ok : ∀ g ∈ grp26, full g.1 g.2 = true := by
  intro g hg
  simp only [grp26, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full26_0
  · exact full26_1

end Rime.Lemmas.Sampler.S.Cert
