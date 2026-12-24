import LedgerRules.StandardSeedExample
/-! The seed example under the closed instance (tagged BLAKE3, Keccak-p[1600,12], 16,384 history rows, the account seed by SHA-256), in the kernel.
    The hash is read from a table, as in StandardClosedExample. -/
namespace LedgerRules.Safe.Demo.Standard
open LedgerRules.ChainCircuits List Fam Lean Elab Term
set_option maxRecDepth 100000
def sdW : W4 := eval% TransparentLane.acctSeed { id := 1 } 7
theorem sd_eq : TransparentLane.acctSeed { id := 1 } 7 = sdW := by
  show TransparentLane.shaH 1 303 [.ofNat 7] = _; rw [TransparentLane.shaH, TransparentLane.sha256_eq_fast]; decide +kernel
unsafe def genS : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do let y := oQ.H t xs; ref.modify (·.put (fp t xs) (t, y :: xs)); pure y
  let F := FH 16384 H lcProof; let F0 := FH 0 H lcProof
  if okS1 _ F F0 16384 sdW && okS2 _ F F0 16384 sdW (tabSeed _ F F0 16384 sdW) then ref.get else pure .nil
elab "tabS%" : term => do pure (toExpr (← unsafe genS))
def ts : BT W4 := tabS%
theorem s0 : part oQ.H ts 0 = true := by rw [oQ_fast]; decide +kernel
theorem s1 : part oQ.H ts 1 = true := by rw [oQ_fast]; decide +kernel
theorem s2 : part oQ.H ts 2 = true := by rw [oQ_fast]; decide +kernel
theorem s3 : part oQ.H ts 3 = true := by rw [oQ_fast]; decide +kernel
theorem s4 : part oQ.H ts 4 = true := by rw [oQ_fast]; decide +kernel
theorem s5 : part oQ.H ts 5 = true := by rw [oQ_fast]; decide +kernel
theorem s6 : part oQ.H ts 6 = true := by rw [oQ_fast]; decide +kernel
theorem s7 : part oQ.H ts 7 = true := by rw [oQ_fast]; decide +kernel
theorem s8 : part oQ.H ts 8 = true := by rw [oQ_fast]; decide +kernel
theorem s9 : part oQ.H ts 9 = true := by rw [oQ_fast]; decide +kernel
theorem s10 : part oQ.H ts 10 = true := by rw [oQ_fast]; decide +kernel
theorem s11 : part oQ.H ts 11 = true := by rw [oQ_fast]; decide +kernel
theorem s12 : part oQ.H ts 12 = true := by rw [oQ_fast]; decide +kernel
theorem s13 : part oQ.H ts 13 = true := by rw [oQ_fast]; decide +kernel
theorem s14 : part oQ.H ts 14 = true := by rw [oQ_fast]; decide +kernel
theorem s15 : part oQ.H ts 15 = true := by rw [oQ_fast]; decide +kernel
theorem s16 : part oQ.H ts 16 = true := by rw [oQ_fast]; decide +kernel
theorem s17 : part oQ.H ts 17 = true := by rw [oQ_fast]; decide +kernel
theorem s18 : part oQ.H ts 18 = true := by rw [oQ_fast]; decide +kernel
theorem s19 : part oQ.H ts 19 = true := by rw [oQ_fast]; decide +kernel
theorem s20 : part oQ.H ts 20 = true := by rw [oQ_fast]; decide +kernel
theorem s21 : part oQ.H ts 21 = true := by rw [oQ_fast]; decide +kernel
theorem s22 : part oQ.H ts 22 = true := by rw [oQ_fast]; decide +kernel
theorem s23 : part oQ.H ts 23 = true := by rw [oQ_fast]; decide +kernel
theorem s24 : part oQ.H ts 24 = true := by rw [oQ_fast]; decide +kernel
theorem s25 : part oQ.H ts 25 = true := by rw [oQ_fast]; decide +kernel
theorem s26 : part oQ.H ts 26 = true := by rw [oQ_fast]; decide +kernel
theorem s27 : part oQ.H ts 27 = true := by rw [oQ_fast]; decide +kernel
theorem s28 : part oQ.H ts 28 = true := by rw [oQ_fast]; decide +kernel
theorem s29 : part oQ.H ts 29 = true := by rw [oQ_fast]; decide +kernel
theorem s30 : part oQ.H ts 30 = true := by rw [oQ_fast]; decide +kernel
theorem s31 : part oQ.H ts 31 = true := by rw [oQ_fast]; decide +kernel
theorem s32 : part oQ.H ts 32 = true := by rw [oQ_fast]; decide +kernel
theorem s33 : part oQ.H ts 33 = true := by rw [oQ_fast]; decide +kernel
theorem s34 : part oQ.H ts 34 = true := by rw [oQ_fast]; decide +kernel
theorem s35 : part oQ.H ts 35 = true := by rw [oQ_fast]; decide +kernel
theorem s36 : part oQ.H ts 36 = true := by rw [oQ_fast]; decide +kernel
theorem s37 : part oQ.H ts 37 = true := by rw [oQ_fast]; decide +kernel
theorem s38 : part oQ.H ts 38 = true := by rw [oQ_fast]; decide +kernel
theorem s39 : part oQ.H ts 39 = true := by rw [oQ_fast]; decide +kernel
theorem s40 : part oQ.H ts 40 = true := by rw [oQ_fast]; decide +kernel
theorem s41 : part oQ.H ts 41 = true := by rw [oQ_fast]; decide +kernel
theorem s42 : part oQ.H ts 42 = true := by rw [oQ_fast]; decide +kernel
theorem s43 : part oQ.H ts 43 = true := by rw [oQ_fast]; decide +kernel
theorem ts_ok : memo oQ.H ts = oQ.H := memo_eq _ _ (n := 44) (by decide +kernel) (by
  simp only [range_succ, forall_mem_append, forall_mem_singleton, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43]; simp)
def tsP : BT W4 := eval% tabSeed oQ (FS 16384) (FS 0) 16384 sdW
theorem okS_std : okS1 oQ (FS 16384) (FS 0) 16384 sdW = true ∧ okS2 oQ (FS 16384) (FS 0) 16384 sdW tsP = true :=
  have g : ∀ H e, okS1 _ (FH 16384 H e) (FH 0 H e) 16384 sdW = true → okS2 _ (FH 16384 H e) (FH 0 H e) 16384 sdW tsP = true →
      okS1 oQ (FS 16384) (FS 0) 16384 sdW = true ∧ okS2 oQ (FS 16384) (FS 0) 16384 sdW tsP = true := fun _ e => by subst e; exact And.intro
  g _ ts_ok (by decide +kernel) (by decide +kernel)
/-- seed_back applies: the note that a scan finds is swept, and the validator accepts the sweep -/
theorem seed_std : Swept { id := 1 } 7 16384 := swept (sd_eq ▸ okS_std.1) (sd_eq ▸ okS_std.2)
end LedgerRules.Safe.Demo.Standard
#print axioms LedgerRules.Safe.Demo.Standard.seed_std
