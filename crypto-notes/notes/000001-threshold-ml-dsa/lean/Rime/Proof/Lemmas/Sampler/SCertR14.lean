import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full14_0 : full [6, 6, 7, 8, 9, 12] [(507904, 615600)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full14_1 : full [6, 6, 7, 8, 9, 11] [(615600, 943920)] = true := by decide +kernel

def grp14 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 6, 7, 8, 9, 12], [(507904, 615600)]),
  ([6, 6, 7, 8, 9, 11], [(615600, 943920)])]

theorem grp14_ok : ∀ g ∈ grp14, full g.1 g.2 = true := by
  intro g hg
  simp only [grp14, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full14_0
  · exact full14_1

end Rime.Lemmas.Sampler.S.Cert
