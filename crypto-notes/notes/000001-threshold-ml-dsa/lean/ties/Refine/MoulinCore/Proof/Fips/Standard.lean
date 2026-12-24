import Fips204.Main
import Refine.MoulinCore.Proof.Fips.Encode
import Refine.MoulinCore.Statement.Encodes
import Shared.Games.Signatures.BytesOneRime
/-! # The reading of signatures against the folder Fips204 -/
noncomputable section
namespace Refine.MoulinCore.Standard
open Classical Common Fips204 Shared.Games
export Shared.Games.SigBytes (strong_decode)

theorem encodes : Encodes := fun ct z h a b c => by
  obtain ⟨l, e⟩ := (Fips204.Main.roundTrips ml65 (.inr (.inl rfl))).2.2 ct z h a b c
  have one := strong_decode l e
  have hz : ∀ i, -524288 < centred (toSig ct z h).z i ∧ centred (toSig ct z h).z i ≤ 524288 := fun i => by
    have w := b i.divNat i.modNat
    have g : (ml65.gamma1 : ℤ) = 524288 := rfl
    rw [g] at w
    have : centred (toSig ct z h).z i = z[i.divNat][i.modNat] := by
      show ((z[i.divNat][i.modNat] : ℤ) : Fq).valMinAbs = _
      refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
      have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
      constructor <;> (try rw [hq]) <;> omega
    rw [this]; exact w
  have two := Refine.Moulin.sigOf_sigEncode (s := toSig ct z h) a hz ((weight_toVec h).le.trans c)
  exact Shared.GamesRime.Strong.oneString _ _ _ two one
end Refine.MoulinCore.Standard
