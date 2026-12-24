import LedgerRules.StandardDeviceExample
/-! The device example under the closed instance (tagged BLAKE3, Keccak-p[1600,12], 16,384 history rows), in the kernel: premises and result of dev_words.
    The hash is read from a table, as in StandardClosedExample. -/
namespace LedgerRules.Safe.Demo.Standard
open LedgerRules.ChainCircuits List Fam Lean Elab Term
set_option maxRecDepth 100000
unsafe def genD : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do let y := oQ.H t xs; ref.modify (·.put (fp t xs) (t, y :: xs)); pure y
  let F := FH 16384 H lcProof; let F0 := FH 0 H lcProof
  if okD _ F F0 16384 (tabD _ F F0 16384) then ref.get else pure .nil
elab "tabD%" : term => do pure (toExpr (← unsafe genD))
def td : BT W4 := tabD%
theorem d0 : part oQ.H td 0 = true := by rw [oQ_fast]; decide +kernel
theorem d1 : part oQ.H td 1 = true := by rw [oQ_fast]; decide +kernel
theorem d2 : part oQ.H td 2 = true := by rw [oQ_fast]; decide +kernel
theorem d3 : part oQ.H td 3 = true := by rw [oQ_fast]; decide +kernel
theorem d4 : part oQ.H td 4 = true := by rw [oQ_fast]; decide +kernel
theorem d5 : part oQ.H td 5 = true := by rw [oQ_fast]; decide +kernel
theorem d6 : part oQ.H td 6 = true := by rw [oQ_fast]; decide +kernel
theorem d7 : part oQ.H td 7 = true := by rw [oQ_fast]; decide +kernel
theorem d8 : part oQ.H td 8 = true := by rw [oQ_fast]; decide +kernel
theorem d9 : part oQ.H td 9 = true := by rw [oQ_fast]; decide +kernel
theorem d10 : part oQ.H td 10 = true := by rw [oQ_fast]; decide +kernel
theorem d11 : part oQ.H td 11 = true := by rw [oQ_fast]; decide +kernel
theorem d12 : part oQ.H td 12 = true := by rw [oQ_fast]; decide +kernel
theorem d13 : part oQ.H td 13 = true := by rw [oQ_fast]; decide +kernel
theorem d14 : part oQ.H td 14 = true := by rw [oQ_fast]; decide +kernel
theorem d15 : part oQ.H td 15 = true := by rw [oQ_fast]; decide +kernel
theorem d16 : part oQ.H td 16 = true := by rw [oQ_fast]; decide +kernel
theorem d17 : part oQ.H td 17 = true := by rw [oQ_fast]; decide +kernel
theorem d18 : part oQ.H td 18 = true := by rw [oQ_fast]; decide +kernel
theorem d19 : part oQ.H td 19 = true := by rw [oQ_fast]; decide +kernel
theorem d20 : part oQ.H td 20 = true := by rw [oQ_fast]; decide +kernel
theorem d21 : part oQ.H td 21 = true := by rw [oQ_fast]; decide +kernel
theorem d22 : part oQ.H td 22 = true := by rw [oQ_fast]; decide +kernel
theorem d23 : part oQ.H td 23 = true := by rw [oQ_fast]; decide +kernel
theorem d24 : part oQ.H td 24 = true := by rw [oQ_fast]; decide +kernel
theorem d25 : part oQ.H td 25 = true := by rw [oQ_fast]; decide +kernel
theorem d26 : part oQ.H td 26 = true := by rw [oQ_fast]; decide +kernel
theorem d27 : part oQ.H td 27 = true := by rw [oQ_fast]; decide +kernel
theorem d28 : part oQ.H td 28 = true := by rw [oQ_fast]; decide +kernel
theorem d29 : part oQ.H td 29 = true := by rw [oQ_fast]; decide +kernel
theorem d30 : part oQ.H td 30 = true := by rw [oQ_fast]; decide +kernel
theorem d31 : part oQ.H td 31 = true := by rw [oQ_fast]; decide +kernel
theorem d32 : part oQ.H td 32 = true := by rw [oQ_fast]; decide +kernel
theorem d33 : part oQ.H td 33 = true := by rw [oQ_fast]; decide +kernel
theorem d34 : part oQ.H td 34 = true := by rw [oQ_fast]; decide +kernel
theorem d35 : part oQ.H td 35 = true := by rw [oQ_fast]; decide +kernel
theorem d36 : part oQ.H td 36 = true := by rw [oQ_fast]; decide +kernel
theorem d37 : part oQ.H td 37 = true := by rw [oQ_fast]; decide +kernel
theorem d38 : part oQ.H td 38 = true := by rw [oQ_fast]; decide +kernel
theorem d39 : part oQ.H td 39 = true := by rw [oQ_fast]; decide +kernel
theorem d40 : part oQ.H td 40 = true := by rw [oQ_fast]; decide +kernel
theorem d41 : part oQ.H td 41 = true := by rw [oQ_fast]; decide +kernel
theorem d42 : part oQ.H td 42 = true := by rw [oQ_fast]; decide +kernel
theorem d43 : part oQ.H td 43 = true := by rw [oQ_fast]; decide +kernel
theorem d44 : part oQ.H td 44 = true := by rw [oQ_fast]; decide +kernel
theorem d45 : part oQ.H td 45 = true := by rw [oQ_fast]; decide +kernel
theorem d46 : part oQ.H td 46 = true := by rw [oQ_fast]; decide +kernel
theorem d47 : part oQ.H td 47 = true := by rw [oQ_fast]; decide +kernel
theorem d48 : part oQ.H td 48 = true := by rw [oQ_fast]; decide +kernel
theorem d49 : part oQ.H td 49 = true := by rw [oQ_fast]; decide +kernel
theorem d50 : part oQ.H td 50 = true := by rw [oQ_fast]; decide +kernel
theorem d51 : part oQ.H td 51 = true := by rw [oQ_fast]; decide +kernel
theorem d52 : part oQ.H td 52 = true := by rw [oQ_fast]; decide +kernel
theorem d53 : part oQ.H td 53 = true := by rw [oQ_fast]; decide +kernel
theorem d54 : part oQ.H td 54 = true := by rw [oQ_fast]; decide +kernel
theorem d55 : part oQ.H td 55 = true := by rw [oQ_fast]; decide +kernel
theorem d56 : part oQ.H td 56 = true := by rw [oQ_fast]; decide +kernel
theorem d57 : part oQ.H td 57 = true := by rw [oQ_fast]; decide +kernel
theorem d58 : part oQ.H td 58 = true := by rw [oQ_fast]; decide +kernel
theorem d59 : part oQ.H td 59 = true := by rw [oQ_fast]; decide +kernel
theorem d60 : part oQ.H td 60 = true := by rw [oQ_fast]; decide +kernel
theorem d61 : part oQ.H td 61 = true := by rw [oQ_fast]; decide +kernel
theorem d62 : part oQ.H td 62 = true := by rw [oQ_fast]; decide +kernel
theorem d63 : part oQ.H td 63 = true := by rw [oQ_fast]; decide +kernel
theorem d64 : part oQ.H td 64 = true := by rw [oQ_fast]; decide +kernel
theorem td_ok : memo oQ.H td = oQ.H := memo_eq _ _ (n := 65) (by decide +kernel) (by
  simp only [range_succ, forall_mem_append, forall_mem_singleton, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64]; simp)
def tdP : BT W4 := eval% tabD oQ (FS 16384) (FS 0) 16384
theorem okD_std : okD oQ (FS 16384) (FS 0) 16384 tdP = true :=
  have g : ∀ H e, okD _ (FH 16384 H e) (FH 0 H e) 16384 tdP = true → okD oQ (FS 16384) (FS 0) 16384 tdP = true := fun _ e => by subst e; exact id
  g _ td_ok (by decide +kernel)
/-- dev_words applies to a mined payment that the device released, the body did what the user meant, and the payee finds the payment (dev_found) -/
theorem device_std : ∃ x, PreD oQ (FS 16384) x ∧ ResD oQ (FS 16384) x ∧ PaidD oQ x := resD okD_std
end LedgerRules.Safe.Demo.Standard
#print axioms LedgerRules.Safe.Demo.Standard.device_std
