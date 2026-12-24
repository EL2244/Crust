import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full35_0 : full [4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 12] [(520093696, 629146800)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full35_1 : full [4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 11] [(629146800, 769500000)] = true := by decide +kernel

def grp35 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 12], [(520093696, 629146800)]),
  ([4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 11], [(629146800, 769500000)])]

theorem grp35_ok : ∀ g ∈ grp35, full g.1 g.2 = true := by
  intro g hg
  simp only [grp35, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full35_0
  · exact full35_1

end Rime.Lemmas.Sampler.S.Cert
