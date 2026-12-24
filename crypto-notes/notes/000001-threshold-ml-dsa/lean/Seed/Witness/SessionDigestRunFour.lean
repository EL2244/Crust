import Seed.Witness.SessionDigestRun
import Seed.Witness.SessionControls
import Seed.Witness.SessionDigests
import Seed.Proof.SessionDigests
/-! # The session with digests of 48 bytes can be played

Four parties at the points 1 to 4 of F_3329, with f = 1, T = 3 and one process for each party. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Seed.Session Seed.Session.Frame
variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop) (u : U)

theorem four_code : Nonempty (Real.Code (four row keyed) Digest) := by
  obtain ⟨a, b, c⟩ := digests_fit 4 1 3 1 (by norm_num) row keyed
  exact Real.exists_code (Dg := Digest) (small_ok 1 row keyed) a (by convert b) (by convert c)
theorem digest_play {n : ℕ} (h3 : 3 ≤ n) (h4 : n ≤ 4) (real : Bool) :
    Real.play Safe real (Dig.player Key (four row keyed) Digest procOf () (pts n) 1 u 0)
      (fun b _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  obtain ⟨c⟩ := four_code row keyed
  exact Dig.player_play (small_ok 1 row keyed) (finds_all row keyed) (team row keyed h3 h4)
    (by change 1 < 3; norm_num) c u 0 real
/-- All four parties run the session on digests. On every draw a table becomes final, and a vote and a test are
answered. -/
theorem digests_all_honest (real : Bool) :
    Real.play Safe real (Dig.player Key (four row keyed) Digest procOf () (pts 4) 1 u 0)
      (fun b _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := digest_play row keyed u (by norm_num) le_rfl real
/-- So it is if the party 4 is missing, and three helpers post files for it. -/
theorem digests_one_missing (real : Bool) :
    Real.play Safe real (Dig.player Key (four row keyed) Digest procOf () (pts 3) 1 u 0)
      (fun b _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := digest_play row keyed u le_rfl (by norm_num) real
end Seed.Witness.Session
