import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full31_0 : full [4, 4, 5, 5, 6, 6, 7, 8, 9, 11] [(157287600, 193500000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full31_1 : full [4, 4, 5, 5, 5, 6, 7, 8, 9, 11] [(193500000, 241174320)] = true := by decide +kernel

def grp31 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 5, 5, 6, 6, 7, 8, 9, 11], [(157287600, 193500000)]),
  ([4, 4, 5, 5, 5, 6, 7, 8, 9, 11], [(193500000, 241174320)])]

theorem grp31_ok : ∀ g ∈ grp31, full g.1 g.2 = true := by
  intro g hg
  simp only [grp31, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full31_0
  · exact full31_1

end Rime.Lemmas.Sampler.S.Cert
