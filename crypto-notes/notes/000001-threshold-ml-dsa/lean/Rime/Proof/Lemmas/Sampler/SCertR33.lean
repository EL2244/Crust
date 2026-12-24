import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full33_0 : full [4, 4, 5, 5, 5, 6, 6, 7, 9, 10] [(307350000, 340797600)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full33_1 : full [4, 4, 5, 5, 5, 6, 6, 7, 8, 10] [(340797600, 468000000)] = true := by decide +kernel

def grp33 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 5, 5, 5, 6, 6, 7, 9, 10], [(307350000, 340797600)]),
  ([4, 4, 5, 5, 5, 6, 6, 7, 8, 10], [(340797600, 468000000)])]

theorem grp33_ok : ∀ g ∈ grp33, full g.1 g.2 = true := by
  intro g hg
  simp only [grp33, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full33_0
  · exact full33_1

end Rime.Lemmas.Sampler.S.Cert
