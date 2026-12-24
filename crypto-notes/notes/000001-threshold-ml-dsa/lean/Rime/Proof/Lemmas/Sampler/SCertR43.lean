import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full43_0 : full [4, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 10] [(6708000000, 7566524416), (7566524416, 8178896700)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full43_1 : full [4, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9] [(8178896700, 8321499136)] = true := by decide +kernel

def grp43 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 10], [(6708000000, 7566524416), (7566524416, 8178896700)]),
  ([4, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9], [(8178896700, 8321499136)])]

theorem grp43_ok : ∀ g ∈ grp43, full g.1 g.2 = true := by
  intro g hg
  simp only [grp43, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full43_0
  · exact full43_1

end Rime.Lemmas.Sampler.S.Cert
