import LedgerRules.SeedStory
/-! The live example under the closed instance (tagged BLAKE3, Keccak-p[1600,12], C = 4), checked in the kernel. -/
namespace LedgerRules.Safe.Demo.SeedStory
open LedgerRules.ChainCircuits List Fam Lean Elab Term
set_option maxRecDepth 100000
unsafe def genT : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do let y := oQ.H t xs; ref.modify (·.put (fp t xs) (t, y :: xs)); pure y
  let F := FHSeal H lcProof
  if okA _ F && okB _ F (tabL _ F) then ref.get else pure .nil
elab "tabw%" : term => do pure (toExpr (← unsafe genT))
def tbSeed : BT W4 := tabw%
theorem l0 : part oQ.H tbSeed 0 = true := by rw [oQ_fast]; decide +kernel
theorem l1 : part oQ.H tbSeed 1 = true := by rw [oQ_fast]; decide +kernel
theorem l2 : part oQ.H tbSeed 2 = true := by rw [oQ_fast]; decide +kernel
theorem l3 : part oQ.H tbSeed 3 = true := by rw [oQ_fast]; decide +kernel
theorem l4 : part oQ.H tbSeed 4 = true := by rw [oQ_fast]; decide +kernel
theorem l5 : part oQ.H tbSeed 5 = true := by rw [oQ_fast]; decide +kernel
theorem l6 : part oQ.H tbSeed 6 = true := by rw [oQ_fast]; decide +kernel
theorem l7 : part oQ.H tbSeed 7 = true := by rw [oQ_fast]; decide +kernel
theorem l8 : part oQ.H tbSeed 8 = true := by rw [oQ_fast]; decide +kernel
theorem l9 : part oQ.H tbSeed 9 = true := by rw [oQ_fast]; decide +kernel
theorem l10 : part oQ.H tbSeed 10 = true := by rw [oQ_fast]; decide +kernel
theorem l11 : part oQ.H tbSeed 11 = true := by rw [oQ_fast]; decide +kernel
theorem l12 : part oQ.H tbSeed 12 = true := by rw [oQ_fast]; decide +kernel
theorem l13 : part oQ.H tbSeed 13 = true := by rw [oQ_fast]; decide +kernel
theorem l14 : part oQ.H tbSeed 14 = true := by rw [oQ_fast]; decide +kernel
theorem l15 : part oQ.H tbSeed 15 = true := by rw [oQ_fast]; decide +kernel
theorem l16 : part oQ.H tbSeed 16 = true := by rw [oQ_fast]; decide +kernel
theorem l17 : part oQ.H tbSeed 17 = true := by rw [oQ_fast]; decide +kernel
theorem l18 : part oQ.H tbSeed 18 = true := by rw [oQ_fast]; decide +kernel
theorem l19 : part oQ.H tbSeed 19 = true := by rw [oQ_fast]; decide +kernel
theorem tbSeed_ok : memo oQ.H tbSeed = oQ.H := memo_eq _ _ (n := 20) (by decide +kernel) (by
  simp only [range_succ, forall_mem_append, forall_mem_singleton, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19]; simp)
def tbSeal : BT W4 := eval% tabL oQ FSeal
theorem okA_seed : okA _ (FHSeal _ tbSeed_ok) = true := by decide +kernel
theorem okB_seed : okB _ (FHSeal _ tbSeed_ok) tbSeal = true := by decide +kernel
/-- the premises of whole_seed (so of whole_payS, whole_live) hold, the calls are clean, and checkNode accepts -/
theorem seed_ex : Seeded :=
  have g : ∀ H e, okA _ (FHSeal H e) = true → okB _ (FHSeal H e) tbSeal = true → Seeded := fun _ e => by subst e; exact seeded
  g _ tbSeed_ok okA_seed okB_seed
end LedgerRules.Safe.Demo.SeedStory
#print axioms LedgerRules.Safe.Demo.SeedStory.seed_ex
