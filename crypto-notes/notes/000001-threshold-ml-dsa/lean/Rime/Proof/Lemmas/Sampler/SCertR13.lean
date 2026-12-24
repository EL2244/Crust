import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full13_0 : full [6, 6, 7, 8, 10] [(450000, 461824), (461824, 503100)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full13_1 : full [6, 6, 7, 8, 9] [(503100, 507904)] = true := by decide +kernel

def grp13 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 6, 7, 8, 10], [(450000, 461824), (461824, 503100)]),
  ([6, 6, 7, 8, 9], [(503100, 507904)])]

theorem grp13_ok : ∀ g ∈ grp13, full g.1 g.2 = true := by
  intro g hg
  simp only [grp13, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full13_0
  · exact full13_1

end Rime.Lemmas.Sampler.S.Cert
