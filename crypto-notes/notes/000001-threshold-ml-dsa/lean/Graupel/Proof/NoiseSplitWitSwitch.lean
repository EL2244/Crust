import Graupel.Proof.NoiseMoveWitSpec
import Graupel.Proof.NoiseSplitGain
import Graupel.Proof.NoiseSplitWitSpec
import Graupel.Proof.NoiseWitSpec
noncomputable section
namespace Graupel.Proof.Noise.Splits
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Walk Graupel.Proof.Noise.Name
open Graupel.RingOk (X zeta7 zeta11)

theorem six_le : ∀ n : Name, 6 ≤ n.shape.2.1
  | .dealt i => by revert i; decide +kernel
  | .made i => by revert i; decide +kernel
theorem applicable (hD : Moves.Digits) : Applicable := fun G n c => by
  obtain ⟨D, cuts, rounded⟩ := hD.1 n 6 _ (n.map c.2) (six_le n) le_rfl
  have pos := Nat.pos_of_ne_zero (laid n).2.2.2.2.2.1
  obtain ⟨r, u, a, b⟩ := hD.2 _ (gathered G n n.shape.2.2.1 (n.map c.1, 0) D).1 pos
  obtain ⟨r', u', a', b'⟩ := hD.2 _ (gathered G n n.shape.2.2.1 (n.map c.1, 0) D).2 pos
  refine ⟨(u, u'), _, D, (r, r'), cuts, rounded, a, a', ⟨fun p hp => ?_, fun p hp => ?_⟩, fun p _ => ?_, fun p _ => ?_⟩
  · exact b ▸ (Nat.cast_dvd_cast (List.dvd_prod hp)).mul_right u
  · exact b' ▸ (Nat.cast_dvd_cast (List.dvd_prod hp)).mul_right u'
  · rw [Prod.fst_sub, b, Prod.smul_fst, nsmul_eq_mul, sub_self]; exact dvd_zero _
  · rw [Prod.snd_sub, b', Prod.smul_snd, nsmul_eq_mul, sub_self]; exact dvd_zero _
theorem switches (hD : Moves.Digits) : Wit.Switches := fun G => by
  choose sw h using applicable hD G
  exact ⟨sw, fun n _ => h n⟩

end Graupel.Proof.Noise.Splits
