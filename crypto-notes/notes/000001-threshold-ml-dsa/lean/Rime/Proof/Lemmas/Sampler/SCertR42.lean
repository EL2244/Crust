import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full42_0 : full [4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10] [(4915350000, 5452605600)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full42_1 : full [4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 8, 10] [(5452605600, 6708000000)] = true := by decide +kernel

def grp42 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10], [(4915350000, 5452605600)]),
  ([4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 8, 10], [(5452605600, 6708000000)])]

theorem grp42_ok : ∀ g ∈ grp42, full g.1 g.2 = true := by
  intro g hg
  simp only [grp42, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full42_0
  · exact full42_1

end Rime.Lemmas.Sampler.S.Cert
