import Frm.TestInv
import Frm.InvStored
import Frm.InvCurve
/-! Tests of the plain signers of the inversion class and of the values made from their outputs, over Z/7 with g₂ = 1. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Inv

abbrev F7 := Zp 7
/-- The point of H for every input. -/
def pt7 (_ : F7) : Unit := ()

/-- BBS+ signs with (x + e)⁻¹ B. The signers that draw again skip the e with x + e = 0, and no other. -/
theorem bbs_signers :
    ((bbs (K := F7) [2, 3] (1 : F7) pt7 fun m h s : F7 => m + h * s).ev 1 1 2).atoms =
      [((4, 2, 2), 1 / 4), ((0, 2, 3), 1 / 4), ((3, 3, 2), 1 / 4), ((0, 3, 3), 1 / 4)] ∧
    ((bbsAgain (K := F7) [3, 4, 5] (1 : F7) pt7 fun m h : F7 => m + h).ev 3 1 1).atoms = [((5, 3), 1 / 2), ((2, 5), 1 / 2)] ∧
    ((bbsInv (K := F7) [3, 4, 5] (1 : F7) pt7 fun m h : F7 => m + h).ev 3 1 1).atoms = [((5, 3), 1 / 2), ((2, 5), 1 / 2)] := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> simp +decide only [bbsAgain, bbsInv, having, List.filter, dec_true, dec_false] <;> decide +kernel

/-- From the output A = (x + e)⁻¹ B the masked pair is (t, t A), and it is (0, t B) where the public key shows x + e = 0. -/
theorem masked_pairs :
    let B (m h : F7) := m + h
    let B' (m h s : F7) := m + h * s
    (((bb (K := F7) [2] (1 : F7) pt7 (2 : F7) B).fake (3 : F7) 1 1 6).atoms = [([(2, 0, 5)], 1)] ∧
      ((bb (K := F7) [2] (1 : F7) pt7 (2 : F7) B).fake (5 : F7) 1 1 0).atoms = [([(0, 0, 4)], 1)]) ∧
    (((bbFull (K := F7) [2] (1 : F7) pt7 (2 : F7) B).fake ((1 : F7), (2 : F7)) 1 1 (4, 4)).atoms = [([(4, 2, 1)], 1)] ∧
      ((bbFull (K := F7) [2] (1 : F7) pt7 (2 : F7) B).fake ((1 : F7), (2 : F7)) 1 1 (0, 2)).atoms = [([(2, 0, 4)], 1)]) ∧
    (((bbs (K := F7) [2] (1 : F7) pt7 B').fake (1 : F7) 1 2 (3, 3, 2)).atoms = [([(3, 2, 0), (2, 0, 6)], 1)] ∧
      ((bbs (K := F7) [2] (1 : F7) pt7 B').fake (1 : F7) 1 2 (0, 6, 2)).atoms = [([(6, 2, 0), (0, 0, 3)], 1)]) ∧
    ((bbsTwo (K := F7) [2] (1 : F7) pt7 B).fake (3 : F7) 1 1 (5, 3)).atoms = [([(3, 0, 0), (2, 0, 3)], 1)] ∧
      ((bbsTwo (K := F7) [2] (1 : F7) pt7 B).fake (3 : F7) 1 1 (0, 4)).atoms = [([(4, 0, 0), (0, 0, 4)], 1)] := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp +decide only [bb, bbFull, bbs, bbsTwo, fakeInv, if_true, if_false] <;> decide +kernel

/-- Where the slot stores the inverse, the opened value is the signature. For ECDSA with x = 3 and k = 2, R = k g is recovered from (r, s). -/
theorem opened_signatures :
    let B (m h : F7) := m + h
    ((bbsPlus (K := F7) [] (1 : F7) pt7 B (3 : F7)).fake (3 : F7) 1 1 (4, 5, 6)).atoms = [([(5, 6, 4)], 1)] ∧
    ((bbsStored (K := F7) [] (1 : F7) pt7 B).fake (3 : F7) 1 1 (5, 3)).atoms = [([(3, 0, 5)], 1)] ∧
    ((bbsInv (K := F7) [] (1 : F7) pt7 B).fake (3 : F7) 1 1 (5, 3)).atoms = [([(3, 0, 5)], 1)] ∧
    ((ecdsa (K := F7) [] (3 : F7) (fun R : F7 => R + 3) pt7 id).fake (2 : F7) 0 4 (2, 5)).atoms = [([(0, 0, 6), (5, 0, 0)], 1)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The field of a curve has at most as many elements as its bound q: Z/7 is not numbered below 2. -/
theorem curve_numbering : Nonempty (Curve F7 (Fin 2) 7) ∧ ¬ Nonempty (Curve F7 (Fin 2) 2) := by
  refine ⟨⟨⟨0, 1, fun _ => 0, fun _ => 1, by decide, by decide, (·.val), fun c => c.isLt, fun _ _ => Fin.ext⟩⟩, fun ⟨E⟩ => ?_⟩
  have := E.num_lt 0; have := E.num_lt 1; have := E.num_lt 2
  have := mt (E.num_inj 0 1) (by decide); have := mt (E.num_inj 0 2) (by decide); have := mt (E.num_inj 1 2) (by decide)
  omega

end Frm.Test
