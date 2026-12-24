import Gyre.Party.Proof.Outputs
import Fips204.Main
/-! # The signatures of the coordinator pass Verify of FIPS 204 -/
noncomputable section
namespace Gyre.Party
open Common Classical Fips204

theorem w1Encode_lift (w : Vec 6 (ZMod 16)) :
    Fips204.w1Encode ml65 (.ofFn fun i => .ofFn fun j => ((w (finProdFinEquiv (i, j))).val : ℤ)) = Common.w1Encode w := by
  have f : (Common.q - 1) / (2 * ml65.gamma2) - 1 = 15 := rfl
  have f4 : bitlen 15 = 4 := bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, Common.w1Encode_form, ← flatMap_bitPack 4 _ fun _ => ZMod.val_lt _, Vector.toList_ofFn, List.ofFn_eq_map,
    List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [simpleBitPack_eq _ _ fun j => by
    simp only [f4, Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast]; exact ZMod.val_lt (n := 16) _, f4]
  exact congrArg _ (funext fun j => by simp only [Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast]; rfl)
theorem verifies (O E Ends dec) : Verifies O E Ends dec := by
  intro X b c ms r σ t h e
  obtain ⟨s, hs, m, hm, ct, z, w1, e1, e2⟩ := outputs X.out E O Ends dec (stock X b) c ms r σ t h e
  refine ⟨s, hs, m, hm, Fips204.Main.assembleSound ml65 (.inr (.inl rfl)) X b _ _ ct _ _ σ ?_ ?_ e1.symm⟩
  · simp only [PK.encode_form, Common.bitPack, List.length_append, List.length_ofFn]; rfl
  · rw [e2, w1Encode_lift, take_out _ (by norm_num), take_out _ (by norm_num), take_out _ (by norm_num)]; rfl
end Gyre.Party
