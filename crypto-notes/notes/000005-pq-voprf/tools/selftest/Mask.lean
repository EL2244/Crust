import Sylvanite.Gen.Mask
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Mask

@[step] theorem mask64_spec (bit : U64) :
    mask.mask64 bit ⦃ m => m.bv = if bit.bv.getLsbD 0 then BitVec.allOnes 64 else 0 ⦄ := by
  unfold mask.mask64
  step*
  have h : bit.bv &&& 1#64 = if bit.bv.getLsbD 0 then 1#64 else 0#64 := by
    ext i hi
    by_cases h0 : i = 0
    · subst h0; cases hb : bit.bv.getLsbD 0 <;> simp_all
    · cases hb : bit.bv.getLsbD 0 <;> simp [BitVec.getElem_one, h0]
  simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub_bv_eq, i1_post, i_post1]
  have : (1#u64).bv = 1#64 := rfl
  rw [this, h]
  split <;> rfl

@[step] theorem select64_spec (bit a b : U64) :
    mask.select64 bit a b ⦃ r => r = if bit.bv.getLsbD 0 then a else b ⦄ := by
  unfold mask.select64
  step*
  apply U64.bv_eq_imp_eq
  split <;> simp_all

end Sylvanite.Impl.Mask
