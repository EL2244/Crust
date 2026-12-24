import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full27_0 : full [6, 5, 5, 5, 6, 7, 8, 9, 10] [(60294960, 63519000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full27_1 : full [6, 5, 5, 5, 6, 7, 7, 9, 10] [(63519000, 76950000)] = true := by decide +kernel

def grp27 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 5, 5, 6, 7, 8, 9, 10], [(60294960, 63519000)]),
  ([6, 5, 5, 5, 6, 7, 7, 9, 10], [(63519000, 76950000)])]

theorem grp27_ok : ∀ g ∈ grp27, full g.1 g.2 = true := by
  intro g hg
  simp only [grp27, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full27_0
  · exact full27_1

end Rime.Lemmas.Sampler.S.Cert
