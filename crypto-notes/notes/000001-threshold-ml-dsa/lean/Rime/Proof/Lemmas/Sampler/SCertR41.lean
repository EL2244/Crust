import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full41_0 : full [4, 4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 10] [(3858761520, 4063263000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full41_1 : full [4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10] [(4063263000, 4915350000)] = true := by decide +kernel

def grp41 : List (List ℕ × List (ℕ × ℕ)) := [
  ([4, 4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 10], [(3858761520, 4063263000)]),
  ([4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10], [(4063263000, 4915350000)])]

theorem grp41_ok : ∀ g ∈ grp41, full g.1 g.2 = true := by
  intro g hg
  simp only [grp41, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full41_0
  · exact full41_1

end Rime.Lemmas.Sampler.S.Cert
