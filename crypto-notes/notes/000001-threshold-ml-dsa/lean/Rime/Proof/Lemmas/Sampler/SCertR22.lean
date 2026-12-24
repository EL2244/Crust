import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full22_0 : full [6, 5, 6, 6, 7, 8, 9, 11] [(9831600, 13500000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full22_1 : full [6, 5, 5, 6, 7, 8, 9, 11] [(13500000, 15075120)] = true := by decide +kernel

def grp22 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 6, 6, 7, 8, 9, 11], [(9831600, 13500000)]),
  ([6, 5, 5, 6, 7, 8, 9, 11], [(13500000, 15075120)])]

theorem grp22_ok : ∀ g ∈ grp22, full g.1 g.2 = true := by
  intro g hg
  simp only [grp22, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full22_0
  · exact full22_1

end Rime.Lemmas.Sampler.S.Cert
