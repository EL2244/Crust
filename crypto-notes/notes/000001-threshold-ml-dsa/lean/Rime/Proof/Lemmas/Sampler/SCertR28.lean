import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full28_0 : full [6, 5, 5, 5, 6, 6, 7, 9, 10] [(76950000, 78000000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full28_1 : full [4, 5, 5, 5, 6, 6, 7, 9, 10] [(78000000, 85207200)] = true := by decide +kernel

def grp28 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 5, 5, 6, 6, 7, 9, 10], [(76950000, 78000000)]),
  ([4, 5, 5, 5, 6, 6, 7, 9, 10], [(78000000, 85207200)])]

theorem grp28_ok : ∀ g ∈ grp28, full g.1 g.2 = true := by
  intro g hg
  simp only [grp28, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full28_0
  · exact full28_1

end Rime.Lemmas.Sampler.S.Cert
