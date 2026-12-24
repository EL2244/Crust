import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full32_0 : full [4, 4, 5, 5, 5, 6, 7, 8, 9, 10] [(241174320, 253983000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full32_1 : full [4, 4, 5, 5, 5, 6, 7, 7, 9, 10] [(253983000, 307350000)] = true := by decide +kernel

def grp32 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 5, 5, 5, 6, 7, 8, 9, 10], [(241174320, 253983000)]),
  ([4, 4, 5, 5, 5, 6, 7, 7, 9, 10], [(253983000, 307350000)])]

theorem grp32_ok : ∀ g ∈ grp32, full g.1 g.2 = true := by
  intro g hg
  simp only [grp32, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full32_0
  · exact full32_1

end Rime.Lemmas.Sampler.S.Cert
