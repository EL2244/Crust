import Refine.AllLive.Main
import Fips204.Witness.Main
/-! # Verify accepts and refuses under the key of a record -/
noncomputable section
namespace AllLive.Tie.Witness
open AllLive (Record stock3of5)

theorem bothWays : BothWays := by
  have more : Fips204.Bound.least.Le Refine.Mldsa.used := by simp [Fips204.Bound.Le, Fips204.Bound.least, Refine.Mldsa.used]
  obtain ⟨l1, l2⟩ : Fips204.Witness.verify65.pk.length = 1952 ∧ Fips204.Witness.verify65.ctx.length = 133 := by
    have hl (n N : ℕ) : (Fips204.Witness.hex n N).length = n := by simp [Fips204.Witness.hex, Fips204.integerToBytes]
    simp only [Fips204.Witness.verify65, hl, and_self]
  have yes := (Fips204.Main.monotone _ _ _ _ _ _ []).2.2.1 _ _ more _ Fips204.Witness.accepts_published.2.1
  have no := (Fips204.Main.monotone _ _ _ _ _ _ []).2.2.1 _ _ more _ Fips204.Witness.refuses.1
  beta_reduce at yes no
  generalize Fips204.Witness.verify65.pk = pk at *
  generalize Fips204.Witness.verify65.ctx = ctx at *
  generalize Fips204.Witness.verify65.msg = msg at *
  generalize Fips204.Witness.verify65.sig = sig at *
  let k := Fips204.toPK pk (hat 0)
  let rc : Record stock3of5 := ⟨⟨k.rho, k.t1, 0⟩, 0⟩
  have e : pkBytes rc = pk := Fips204.encode_toPK l1 (hat 0)
  exact ⟨rc, ctx, msg, 0 :: msg, sig, by omega, by rw [e]; exact yes, by rw [e]; exact no⟩
end AllLive.Tie.Witness
