import Honest.Links
import Honest.LMask
/-! Any t holders serve. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO

theorem serve : Serve := by
  intro U hd P I M U' A X Z R c ok sh hM h255 nA sA nZ sZ lZ hV un
  obtain ⟨u1, u2, u3, u4⟩ := hV U' (List.mem_cons_self ..)
  obtain ⟨x1, x2, x3, x4⟩ := hV X (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have mU : ∀ i, i ∈ inMask (maskOf U' ++ maskOf A) 0 ↔ i ∈ U' := fun i => mem_mask u1 (fun j hj => ok.S_old j (u2 hj)) [] _ i
  have mA : ∀ i, i ∈ inMask (maskOf U' ++ maskOf A) 16 ↔ i ∈ A := fun i => by
    have := mem_mask nA (fun j hj => ok.S_old j (sA hj)) (maskOf U') [] i
    rwa [List.append_nil, mask_len] at this
  have pos : 0 < 4 ^ (nonces I).length := Nat.pow_pos (by decide)
  refine ⟨⟨⟨sh, fun b hb => ?_, hM, fun _ h => h, sZ, x2, fun _ => Nat.sub_lt pos (by decide)⟩, h255, ⟨x1, nZ, nZ⟩, fun i hi => ⟨⟨?_, fun j hj => u2 ((mU j).1 hj),
    fun j hj => sA ((mA j).1 hj), wide_of u1 u2 (fun j hj => (mU j).2 hj) (fun j hj => (mA j).2 hj) u3 u4 i⟩,
    wide_of x1 x2 (fun _ h => h) (fun j hj => (mA j).2 hj) x3 x4 i, un i hi⟩, lZ, fun g hg => ?_⟩, mA⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact mask_bytes u1 b hb
    · exact mask_bytes nA b hb
  · show (maskOf U' ++ maskOf A).length = 32
    rw [List.length_append, mask_len, mask_len]
  · have hg' : g < 2 * (nonces I).length := hg
    have b : (4 ^ (nonces I).length - 1).testBit g = true := by
      rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hg'
    show R.f < (Z.filter fun _ => (4 ^ (nonces I).length - 1).testBit g || false).length
    rw [b, Bool.true_or, List.filter_eq_self.2 fun _ _ => rfl]; omega
end Threshold.Moulin.Hon
