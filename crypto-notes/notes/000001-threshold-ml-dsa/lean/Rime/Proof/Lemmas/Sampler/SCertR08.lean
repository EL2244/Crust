import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full08_0 : full [8, 8, 9, 10] [(60720, 93000)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full08_1 : full [8, 7, 9, 10] [(93000, 93600)] = true := by decide +kernel

def grp08 : List (List ℕ × List (ℕ × ℕ)) := [
  ([8, 8, 9, 10], [(60720, 93000)]),
  ([8, 7, 9, 10], [(93000, 93600)])]

theorem grp08_ok : ∀ g ∈ grp08, full g.1 g.2 = true := by
  intro g hg
  simp only [grp08, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full08_0
  · exact full08_1

end Rime.Lemmas.Sampler.S.Cert
