import Rime.Proof.Lemmas.Sampler.SCertFull

set_option Elab.async false

namespace Rime.Lemmas.Sampler.S.Cert

set_option maxRecDepth 100000 in
theorem full11_0 : full [6, 7, 8, 9, 11] [(225000, 237360)] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem full11_1 : full [6, 7, 8, 9, 10] [(237360, 279000)] = true := by decide +kernel

def grp11 : List (List ℕ × List (ℕ × ℕ)) := [
  ([6, 7, 8, 9, 11], [(225000, 237360)]),
  ([6, 7, 8, 9, 10], [(237360, 279000)])]

theorem grp11_ok : ∀ g ∈ grp11, full g.1 g.2 = true := by
  intro g hg
  simp only [grp11, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl
  · exact full11_0
  · exact full11_1

end Rime.Lemmas.Sampler.S.Cert
