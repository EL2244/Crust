import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full05_0 : full [8, 9, 11] [(15600, 16560)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full05_1 : full [8, 9, 10] [(16560, 28864), (28864, 31200)] = true := by decide +kernel

def grp05 : List (List ℕ × List (ℕ × ℕ)) := [
  ([8, 9, 11], [(15600, 16560)]),
  ([8, 9, 10], [(16560, 28864), (28864, 31200)])]

theorem grp05_ok : ∀ g ∈ grp05, full g.1 g.2 = true := by
  intro g hg
  simp only [grp05, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full05_0
  · exact full05_1

end Rime.Lemmas.Sampler.S.Cert
