import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full20_0 : full [6, 5, 6, 6, 7, 9, 10] [(4950000, 5335200)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full20_1 : full [6, 5, 6, 6, 7, 8, 10] [(5335200, 7389184), (7389184, 7991100)] = true := by decide +kernel

def grp20 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 5, 6, 6, 7, 9, 10], [(4950000, 5335200)]),
  ([6, 5, 6, 6, 7, 8, 10], [(5335200, 7389184), (7389184, 7991100)])]

theorem grp20_ok : ∀ g ∈ grp20, full g.1 g.2 = true := by
  intro g hg
  simp only [grp20, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full20_0
  · exact full20_1

end Rime.Lemmas.Sampler.S.Cert
