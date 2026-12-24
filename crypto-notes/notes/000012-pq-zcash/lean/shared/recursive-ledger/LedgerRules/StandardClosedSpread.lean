import LedgerRules.StandardSpreadExample
/-! The spread example under the closed instance (tagged BLAKE3, Keccak-p[1600,12], 16,384 history rows), in the kernel.
    The hash is read from a table, as in StandardClosedExample. -/
namespace LedgerRules.Safe.Demo.Standard
open LedgerRules.ChainCircuits List Fam Lean Elab Term
set_option maxRecDepth 100000
unsafe def genW : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do let y := oQ.H t xs; ref.modify (·.put (fp t xs) (t, y :: xs)); pure y
  let F := FH 16384 H lcProof; let F0 := FH 0 H lcProof
  if okW _ F F0 16384 (tabW _ F F0 16384) then ref.get else pure .nil
elab "tabW%" : term => do pure (toExpr (← unsafe genW))
def tw : BT W4 := tabW%
theorem w0 : part oQ.H tw 0 = true := by rw [oQ_fast]; decide +kernel
theorem w1 : part oQ.H tw 1 = true := by rw [oQ_fast]; decide +kernel
theorem w2 : part oQ.H tw 2 = true := by rw [oQ_fast]; decide +kernel
theorem w3 : part oQ.H tw 3 = true := by rw [oQ_fast]; decide +kernel
theorem w4 : part oQ.H tw 4 = true := by rw [oQ_fast]; decide +kernel
theorem w5 : part oQ.H tw 5 = true := by rw [oQ_fast]; decide +kernel
theorem w6 : part oQ.H tw 6 = true := by rw [oQ_fast]; decide +kernel
theorem w7 : part oQ.H tw 7 = true := by rw [oQ_fast]; decide +kernel
theorem w8 : part oQ.H tw 8 = true := by rw [oQ_fast]; decide +kernel
theorem w9 : part oQ.H tw 9 = true := by rw [oQ_fast]; decide +kernel
theorem w10 : part oQ.H tw 10 = true := by rw [oQ_fast]; decide +kernel
theorem w11 : part oQ.H tw 11 = true := by rw [oQ_fast]; decide +kernel
theorem w12 : part oQ.H tw 12 = true := by rw [oQ_fast]; decide +kernel
theorem w13 : part oQ.H tw 13 = true := by rw [oQ_fast]; decide +kernel
theorem w14 : part oQ.H tw 14 = true := by rw [oQ_fast]; decide +kernel
theorem w15 : part oQ.H tw 15 = true := by rw [oQ_fast]; decide +kernel
theorem w16 : part oQ.H tw 16 = true := by rw [oQ_fast]; decide +kernel
theorem w17 : part oQ.H tw 17 = true := by rw [oQ_fast]; decide +kernel
theorem w18 : part oQ.H tw 18 = true := by rw [oQ_fast]; decide +kernel
theorem w19 : part oQ.H tw 19 = true := by rw [oQ_fast]; decide +kernel
theorem w20 : part oQ.H tw 20 = true := by rw [oQ_fast]; decide +kernel
theorem w21 : part oQ.H tw 21 = true := by rw [oQ_fast]; decide +kernel
theorem w22 : part oQ.H tw 22 = true := by rw [oQ_fast]; decide +kernel
theorem w23 : part oQ.H tw 23 = true := by rw [oQ_fast]; decide +kernel
theorem w24 : part oQ.H tw 24 = true := by rw [oQ_fast]; decide +kernel
theorem w25 : part oQ.H tw 25 = true := by rw [oQ_fast]; decide +kernel
theorem w26 : part oQ.H tw 26 = true := by rw [oQ_fast]; decide +kernel
theorem w27 : part oQ.H tw 27 = true := by rw [oQ_fast]; decide +kernel
theorem w28 : part oQ.H tw 28 = true := by rw [oQ_fast]; decide +kernel
theorem w29 : part oQ.H tw 29 = true := by rw [oQ_fast]; decide +kernel
theorem w30 : part oQ.H tw 30 = true := by rw [oQ_fast]; decide +kernel
theorem w31 : part oQ.H tw 31 = true := by rw [oQ_fast]; decide +kernel
theorem w32 : part oQ.H tw 32 = true := by rw [oQ_fast]; decide +kernel
theorem w33 : part oQ.H tw 33 = true := by rw [oQ_fast]; decide +kernel
theorem w34 : part oQ.H tw 34 = true := by rw [oQ_fast]; decide +kernel
theorem w35 : part oQ.H tw 35 = true := by rw [oQ_fast]; decide +kernel
theorem w36 : part oQ.H tw 36 = true := by rw [oQ_fast]; decide +kernel
theorem w37 : part oQ.H tw 37 = true := by rw [oQ_fast]; decide +kernel
theorem w38 : part oQ.H tw 38 = true := by rw [oQ_fast]; decide +kernel
theorem w39 : part oQ.H tw 39 = true := by rw [oQ_fast]; decide +kernel
theorem w40 : part oQ.H tw 40 = true := by rw [oQ_fast]; decide +kernel
theorem w41 : part oQ.H tw 41 = true := by rw [oQ_fast]; decide +kernel
theorem w42 : part oQ.H tw 42 = true := by rw [oQ_fast]; decide +kernel
theorem tw_ok : memo oQ.H tw = oQ.H := memo_eq _ _ (n := 43) (by decide +kernel) (by
  simp only [range_succ, forall_mem_append, forall_mem_singleton, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42]; simp)
def twP : BT W4 := eval% tabW oQ (FS 16384) (FS 0) 16384
theorem okW_std : okW oQ (FS 16384) (FS 0) 16384 twP = true :=
  have g : ∀ H e, okW _ (FH 16384 H e) (FH 0 H e) 16384 twP = true → okW oQ (FS 16384) (FS 0) 16384 twP = true := fun _ e => by subst e; exact id
  g _ tw_ok (by decide +kernel)
/-- three seats sign a payment in two groups of two rows; the premises of Hon.words hold (a witnessed chain, clean calls), and so does Hon.Safe -/
theorem spread_std : type_of% (resW okW_std) := resW okW_std
end LedgerRules.Safe.Demo.Standard
#print axioms LedgerRules.Safe.Demo.Standard.spread_std
