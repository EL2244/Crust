import LedgerRules.LaneRing
import SigningProofs.LaneStages
/-! The join with the lane's five stages: stage equations on bits whose h part is the hashed planes give ord_dec's premise. -/
namespace EitherOrderSigning
open OneMessageSigner LedgerRules.ChainCircuits
theorem rd_dec {b : RingIntegerLemmas.Pl 8} {l : List W4} (e : ∀ q : Fin 8 × N, ∀ p < 12, b q.1 (RingIntegerLemmas.dv q.2) (RingIntegerLemmas.md q.2) p = (l.getD (8 * p + q.2.val / 32) .z).toNat.testBit (8 * (q.2.val % 32) + q.1)) :
    RingIntegerLemmas.rdF 12 b = dec12 l := funext fun q => Fin.ext <| by
  have := bsum (dec12 l q).val 12
  rw [Nat.mod_eq_of_lt (b := 2 ^ 12) (dec12 l q).2] at this
  simp only [RingIntegerLemmas.rdF, RingIntegerLemmas.rd, RingIntegerLemmas.wsum, show (RingIntegerLemmas.bin 12).length = 12 from rfl]
  refine (congrArg Int.toNat (Eq.trans (Finset.sum_congr rfl fun p m => ?_) this)).trans (Int.toNat_natCast _)
  have m : p < 12 := Finset.mem_range.1 m
  rw [e q p m, show (RingIntegerLemmas.bin 12).getD p 0 = 2 ^ p by interval_cases p <;> rfl]; simp only [dec12, decP, bit_of _ m]; congr 1; cases Nat.testBit .. <;> rfl
theorem stage_ring {A B} {l : List W4} (h : RingIntegerLemmas.Stages A 1753 B)
    (e : ∀ q : Fin 8 × N, ∀ p < 12, B.h q.1 (RingIntegerLemmas.dv q.2) (RingIntegerLemmas.md q.2) p = (l.getD (8 * p + q.2.val / 32) .z).toNat.testBit (8 * (q.2.val % 32) + q.1)) :
    let x := (RingIntegerLemmas.rd RingIntegerLemmas.wr B.r, -RingIntegerLemmas.rd RingIntegerLemmas.we B.e)
    (clsOne A).lift (RingIntegerLemmas.rdF 10 B.t1) = (clsOne A).up (dec12 l) + (clsOne A).f x ∧ (clsOne A).P x = true := rd_dec e ▸ RingIntegerLemmas.stages_link RingIntegerLemmas.psi h
#print axioms stage_ring
end EitherOrderSigning
