import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full03_0 : full [10, 10] [(5520, 7216), (7216, 7936)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full03_1 : full [10, 10, 12] [(7936, 10800)] = true := by decide +kernel

def grp03 : List (List ℕ × List (ℕ × ℕ)) := [
  ([10, 10], [(5520, 7216), (7216, 7936)]),
  ([10, 10, 12], [(7936, 10800)])]

theorem grp03_ok : ∀ g ∈ grp03, full g.1 g.2 = true := by
  intro g hg
  simp only [grp03, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full03_0
  · exact full03_1

end Rime.Lemmas.Sampler.S.Cert
