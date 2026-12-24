import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full12_0 : full [6, 7, 7, 9, 10] [(279000, 343200)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full12_1 : full [6, 7, 7, 8, 10] [(343200, 450000)] = true := by decide +kernel

def grp12 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 7, 7, 9, 10], [(279000, 343200)]),
  ([6, 7, 7, 8, 10], [(343200, 450000)])]

theorem grp12_ok : ∀ g ∈ grp12, full g.1 g.2 = true := by
  intro g hg
  simp only [grp12, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full12_0
  · exact full12_1

end Rime.Lemmas.Sampler.S.Cert
