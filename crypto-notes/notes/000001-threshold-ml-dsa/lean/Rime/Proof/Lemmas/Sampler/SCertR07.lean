import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full07_0 : full [8, 8, 9, 12] [(35100, 39600)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full07_1 : full [8, 8, 9, 11] [(39600, 60720)] = true := by decide +kernel

def grp07 : List (List ℕ × List (ℕ × ℕ)) := [
  ([8, 8, 9, 12], [(35100, 39600)]),
  ([8, 8, 9, 11], [(39600, 60720)])]

theorem grp07_ok : ∀ g ∈ grp07, full g.1 g.2 = true := by
  intro g hg
  simp only [grp07, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full07_0
  · exact full07_1

end Rime.Lemmas.Sampler.S.Cert
