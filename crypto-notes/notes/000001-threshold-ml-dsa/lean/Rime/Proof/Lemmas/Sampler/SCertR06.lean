import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full06_0 : full [8, 8, 10] [(31200, 31744)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full06_1 : full [8, 8, 10, 12] [(31744, 35100)] = true := by decide +kernel

def grp06 : List (List ℕ × List (ℕ × ℕ)) := [
  ([8, 8, 10], [(31200, 31744)]),
  ([8, 8, 10, 12], [(31744, 35100)])]

theorem grp06_ok : ∀ g ∈ grp06, full g.1 g.2 = true := by
  intro g hg
  simp only [grp06, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full06_0
  · exact full06_1

end Rime.Lemmas.Sampler.S.Cert
