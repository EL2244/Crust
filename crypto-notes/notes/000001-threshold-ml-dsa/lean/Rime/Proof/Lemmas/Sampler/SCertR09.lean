import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full09_0 : full [8, 7, 8, 10] [(93600, 115456), (115456, 126976)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full09_1 : full [8, 7, 8, 10, 12] [(126976, 128700)] = true := by decide +kernel

def grp09 : List (List ℕ × List (ℕ × ℕ)) := [
  ([8, 7, 8, 10], [(93600, 115456), (115456, 126976)]),
  ([8, 7, 8, 10, 12], [(126976, 128700)])]

theorem grp09_ok : ∀ g ∈ grp09, full g.1 g.2 = true := by
  intro g hg
  simp only [grp09, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full09_0
  · exact full09_1

end Rime.Lemmas.Sampler.S.Cert
