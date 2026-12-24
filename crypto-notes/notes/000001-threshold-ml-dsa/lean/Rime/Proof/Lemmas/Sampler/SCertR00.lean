import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full00_0 : full [14] [(496, 1080)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full00_1 : full [12] [(1080, 1804), (1804, 1984)] = true := by decide +kernel

def grp00 : List (List ℕ × List (ℕ × ℕ)) := [
  ([14], [(496, 1080)]),
  ([12], [(1080, 1804), (1804, 1984)])]

theorem grp00_ok : ∀ g ∈ grp00, full g.1 g.2 = true := by
  intro g hg
  simp only [grp00, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full00_0
  · exact full00_1

end Rime.Lemmas.Sampler.S.Cert
