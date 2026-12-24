import Refine.Serac.Statement.Unseeded
/-! # Join in the sealed form -/
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Rust serac
variable [X : serac.Ext]

theorem noises_sealed {sh : key.Share} (z : sh.group.profile.sealed) (noise L fresh fresh') :
    attempts.noises sh noise L fresh = attempts.noises sh noise L fresh' := by
  have seed (rid k) : attempts.seed sh L fresh rid k = attempts.seed sh L fresh' rid k := by
    simp only [attempts.seed, z, view.Limits.holds, bind_tc_ok, if_true]
  funext rid items nonces each
  unfold attempts.noises attempts.noises_loop attempts.noises_loop.body
  simp only [seed]
theorem unseeded_holds : Unseeded := by
  refine ⟨fun P fresh fresh' b z => ?_, fun sh d fresh fresh' rid l blocks shares z => by simp only [Attempts.atJoin, Attempts.noiseSeed, sealedKid, z, if_true]⟩
  unfold party.Party.join party.Party.begin attempts.Batch.start
  simp only [noises_sealed z _ _ fresh fresh']

end Refine.Serac.Proof
