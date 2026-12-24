import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full01_0 : full [12, 13] [(1984, 2160)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full01_1 : full [12, 12] [(2160, 2760)] = true := by decide +kernel

def grp01 : List (List ℕ × List (ℕ × ℕ)) := [
  ([12, 13], [(1984, 2160)]),
  ([12, 12], [(2160, 2760)])]

theorem grp01_ok : ∀ g ∈ grp01, full g.1 g.2 = true := by
  intro g hg
  simp only [grp01, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full01_0
  · exact full01_1

end Rime.Lemmas.Sampler.S.Cert
