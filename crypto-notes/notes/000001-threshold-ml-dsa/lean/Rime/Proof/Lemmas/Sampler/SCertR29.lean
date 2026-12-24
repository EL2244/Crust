import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full29_0 : full [4, 5, 5, 5, 6, 6, 7, 8, 10] [(85207200, 118226944), (118226944, 127799100)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full29_1 : full [4, 5, 5, 5, 6, 6, 7, 8, 9] [(127799100, 130023424)] = true := by decide +kernel

def grp29 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 5, 5, 5, 6, 6, 7, 8, 10], [(85207200, 118226944), (118226944, 127799100)]),
  ([4, 5, 5, 5, 6, 6, 7, 8, 9], [(127799100, 130023424)])]

theorem grp29_ok : ∀ g ∈ grp29, full g.1 g.2 = true := by
  intro g hg
  simp only [grp29, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full29_0
  · exact full29_1

end Rime.Lemmas.Sampler.S.Cert
