import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full21_0 : full [6, 5, 6, 6, 7, 8, 9] [(7991100, 8126464)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full21_1 : full [6, 5, 6, 6, 7, 8, 9, 12] [(8126464, 9831600)] = true := by decide +kernel

def grp21 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 6, 6, 7, 8, 9], [(7991100, 8126464)]),
  ([6, 5, 6, 6, 7, 8, 9, 12], [(8126464, 9831600)])]

theorem grp21_ok : ∀ g ∈ grp21, full g.1 g.2 = true := by
  intro g hg
  simp only [grp21, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full21_0
  · exact full21_1

end Rime.Lemmas.Sampler.S.Cert
