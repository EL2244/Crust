import MoulinMajority.Sealed.Keys.RealKem.Witness
import MoulinMajority.Sealed.Keys.Proof.TablesThin
/-! # Both ends form one key if decapsulation is right -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.RealKem
open Classical Function Common Common.Threshold
variable {G : Setup}

theorem formedKey_eq (K : MoulinMajority.Kem) (o : (z : Oracle G) → Oracle.Ans G z) {i j : Party G} (ne : i ≠ j) (h : Handle G) (b : Purse G) :
    formedKey K o i j h b = .pure fun n => o (.inr (.half ((b.made.lookup (j, h.from i j)).getD 0) i j h)) n ^^^ o (.inr (.half (decaps K b.seed (h.from j i)) j i h)) n := by
  have e : formedKey K o i j h b = .pure fun n => o (.inr (.half (if j = i then decaps K b.seed (h.from i j) else (b.made.lookup (j, h.from i j)).getD 0) i j h)) n ^^^
      o (.inr (.half (if i = i then decaps K b.seed (h.from j i) else (b.made.lookup (i, h.from j i)).getD 0) j i h)) n := rfl
  rw [e, if_neg ne.symm, if_pos rfl]
theorem keysMatch : KeysMatch := fun G K i j h b b' k k' ne m m' d => by
  refine ⟨fun d' o => ?_, fun d' => ?_⟩
  · rw [formedKey_eq K o ne, formedKey_eq K o ne.symm, m, m', d, d']
    exact ⟨rfl, congrArg PMF.pure (funext fun n => xor_swap ..)⟩
  · let o : (z : Oracle G) → Oracle.Ans G z := fun
      | .inr (.half x a _ _) => if x = k ∧ a = i then 1 else 0
      | z => (Oracle.law G z).support_nonempty.some
    refine ⟨o, fun e => ?_⟩
    rw [formedKey_eq K o ne, formedKey_eq K o ne.symm, m, m', d] at e
    have inj {a b : Dig} (e : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff b a).1 (e ▸ (PMF.mem_support_pure_iff a a).2 rfl)
    have := congrFun (inj e) 0
    simp only [o, Option.getD_some, d', ne.symm, and_false, false_and, if_false, and_self, if_true] at this
    exact absurd this (show ¬ (0 : Fin 256) ^^^ 0 = 1 ^^^ 0 by decide)
end MoulinMajority.Sealed.Keys.RealKem
