import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full23_0 : full [6, 5, 5, 6, 7, 8, 9, 10] [(15075120, 15903000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full23_1 : full [6, 5, 5, 6, 7, 7, 9, 10] [(15903000, 19350000)] = true := by decide +kernel

def grp23 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 5, 6, 7, 8, 9, 10], [(15075120, 15903000)]),
  ([6, 5, 5, 6, 7, 7, 9, 10], [(15903000, 19350000)])]

theorem grp23_ok : ∀ g ∈ grp23, full g.1 g.2 = true := by
  intro g hg
  simp only [grp23, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full23_0
  · exact full23_1

end Rime.Lemmas.Sampler.S.Cert
