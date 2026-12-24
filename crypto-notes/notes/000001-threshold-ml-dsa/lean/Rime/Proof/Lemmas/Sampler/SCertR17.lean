import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full17_0 : full [6, 6, 6, 7, 8, 9] [(2000700, 2031616)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full17_1 : full [6, 6, 6, 7, 8, 9, 12] [(2031616, 2458800)] = true := by decide +kernel

def grp17 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 6, 6, 7, 8, 9], [(2000700, 2031616)]),
  ([6, 6, 6, 7, 8, 9, 12], [(2031616, 2458800)])]

theorem grp17_ok : ∀ g ∈ grp17, full g.1 g.2 = true := by
  intro g hg
  simp only [grp17, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full17_0
  · exact full17_1

end Rime.Lemmas.Sampler.S.Cert
