import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full24_0 : full [6, 5, 5, 6, 6, 7, 9, 10] [(19350000, 21309600)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full24_1 : full [6, 5, 5, 6, 6, 7, 8, 10] [(21309600, 29556736), (29556736, 31952700)] = true := by decide +kernel

def grp24 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 5, 6, 6, 7, 9, 10], [(19350000, 21309600)]),
  ([6, 5, 5, 6, 6, 7, 8, 10], [(21309600, 29556736), (29556736, 31952700)])]

theorem grp24_ok : ∀ g ∈ grp24, full g.1 g.2 = true := by
  intro g hg
  simp only [grp24, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full24_0
  · exact full24_1

end Rime.Lemmas.Sampler.S.Cert
