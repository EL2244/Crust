import LedgerRules.QuorumAccountExample
/-! The quorum example under the closed instance (opsQuad: tagged BLAKE3, Keccak-p[1600,12], the virtual slot), in the kernel: premises and result of endQuad and whole_*.
    Each call is hashed once, into a table made by untrusted meta code, checked entry by entry and proved to leave the hash unchanged. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List Fam Lean Elab Term
set_option maxRecDepth 100000
unsafe def gen : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do let y := oQ.H t xs; ref.modify (·.put (fp t xs) (t, y :: xs)); pure y
  let F := FH H lcProof
  if (accQ _ F).any fun s => PreQ _ F s && okN _ F s (tabQ _ F s) then ref.get else pure .nil
elab "tab%" : term => do pure (toExpr (← unsafe gen))
def tb : BT W4 := tab%
theorem c0 : part oQ.H tb 0 = true := by rw [oQ_fast]; decide +kernel
theorem c1 : part oQ.H tb 1 = true := by rw [oQ_fast]; decide +kernel
theorem c2 : part oQ.H tb 2 = true := by rw [oQ_fast]; decide +kernel
theorem c3 : part oQ.H tb 3 = true := by rw [oQ_fast]; decide +kernel
theorem c4 : part oQ.H tb 4 = true := by rw [oQ_fast]; decide +kernel
theorem c5 : part oQ.H tb 5 = true := by rw [oQ_fast]; decide +kernel
theorem c6 : part oQ.H tb 6 = true := by rw [oQ_fast]; decide +kernel
theorem c7 : part oQ.H tb 7 = true := by rw [oQ_fast]; decide +kernel
theorem c8 : part oQ.H tb 8 = true := by rw [oQ_fast]; decide +kernel
theorem c9 : part oQ.H tb 9 = true := by rw [oQ_fast]; decide +kernel
theorem c10 : part oQ.H tb 10 = true := by rw [oQ_fast]; decide +kernel
theorem c11 : part oQ.H tb 11 = true := by rw [oQ_fast]; decide +kernel
theorem c12 : part oQ.H tb 12 = true := by rw [oQ_fast]; decide +kernel
theorem c13 : part oQ.H tb 13 = true := by rw [oQ_fast]; decide +kernel
theorem c14 : part oQ.H tb 14 = true := by rw [oQ_fast]; decide +kernel
theorem c15 : part oQ.H tb 15 = true := by rw [oQ_fast]; decide +kernel
theorem c16 : part oQ.H tb 16 = true := by rw [oQ_fast]; decide +kernel
theorem c17 : part oQ.H tb 17 = true := by rw [oQ_fast]; decide +kernel
theorem c18 : part oQ.H tb 18 = true := by rw [oQ_fast]; decide +kernel
theorem c19 : part oQ.H tb 19 = true := by rw [oQ_fast]; decide +kernel
theorem tb_ok : memo oQ.H tb = oQ.H := memo_eq _ _ (n := 20) (by decide +kernel) (by
  simp only [range_succ, forall_mem_append, forall_mem_singleton, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19]; simp)
def tbAcc : BT W4 := eval% ((accQ oQ FOneLane).map (tabQ oQ FOneLane)).getD .nil
theorem acct_Q : AllQ oQ FOneLane ∧ (vsQ oQ FOneLane).length = 2 :=
  have g : ∀ H e, AllQ _ (FH H e) → AllQ oQ FOneLane := fun _ e => by subst e; exact id
  ⟨g _ tb_ok (resQ' (opsQuad_num 1 .z .z QuadByteHash.p12) (opsQuad_ord 1 .z .z QuadByteHash.p12) (fun _ => rfl) (t := tbAcc) (by decide +kernel) (by decide +kernel)), rfl⟩
/-- endQuad and whole_bytes apply (one statement, two proofs) -/
def EndLane : Prop := ∃ s, accQ oQ FOneLane = some s ∧ ResQ oQ FOneLane s ∧ OrBreak QuadByteHash.p12 (fun c => lanesQuad .z c.1 c.2) oQ.H (zero oQ) (clear2 FOneLane s.ch) (UQ s) (cl2 FOneLane)
    (OrBreak ByteBridge.hash (b3in 1 .z) oQ.H (zero oQ) (clear1 FOneLane s.ch ++ (stmtC (o := oQ) FOneLane.at' LQ s.ch ++ BQ oQ FOneLane s ++ (hon oQ s).calls 2 FOneLane (JQ s))) (UQ s)
      (cl1 2 FOneLane) ((hon oQ s).Safe oQ P0 ((dialQuorum 0).h P0) 2 (Ver s) (JQ s) s.ch))
theorem endQuad_ex : EndLane := let ⟨s, e, _, r, _⟩ := acct_Q.1; let ⟨_, a⟩ := r.acc; let ⟨b, c, d, f, _, g⟩ := r.pre; ⟨s, e, r, endQuad okQuad b c d a.split.1 fun _ => ⟨f, g⟩⟩
theorem whole_ex : EndLane := let ⟨s, e, _, r, _⟩ := acct_Q.1; let ⟨_, a⟩ := r.acc; let ⟨b, c, d, f, g, _⟩ := r.pre; ⟨s, e, r, whole_bytes okQuad b c d a.split.1 fun _ => ⟨f, g⟩⟩
/-- whole_node applies, with the lift row as a unit of its own -/
theorem node_ex : ∃ s, accQ oQ FOneLane = some s ∧ ResQ oQ FOneLane s ∧ OrBreak QuadByteHash.p12 (fun c => lanesQuad .z c.1 c.2) oQ.H (zero oQ) (clear2 FOneLane s.ch) (U0 s) (cl2 FOneLane)
    (OrBreak ByteBridge.hash (b3in 1 .z) oQ.H (zero oQ) (clear1 FOneLane s.ch ++ (BQ oQ FOneLane s ++ (hon oQ s).calls 2 FOneLane (JQ s))) (U0 s)
      (cl1 2 FOneLane) ((hon oQ s).Safe oQ P0 ((dialQuorum 0).h P0) 2 (Ver s) (JQ s) s.ch)) :=
  let ⟨s, e, _, r, _⟩ := acct_Q.1; let ⟨_, a⟩ := r.acc; let ⟨_, c, d, f, _⟩ := r.pre
  ⟨s, e, r, whole_node okQuad r.node.1 c d a.split.1.toNode fun _ => ⟨f, r.node.2.2.2⟩⟩
/-- whole_toy (hence whole_paid) and whole_N apply -/
theorem toy_ex : ∃ s, accQ oQ FOneLane = some s ∧ ∃ (r : ResQ oQ FOneLane s) (st : _) (a : AcceptedN oQ P0 _ FOneLane.sch LQ (LbQ oQ) (chkQ oQ s) (xsQ oQ FOneLane (LbQ oQ) s.cl) s.ch st),
    type_of% (whole_toy okQuad r.pre.1 r.pre.2.1 r.pre.2.2.1 a fun _ => r.pre.2.2.2.2.1) ∧
    type_of% (whole_N okQuad r.pre.1 r.pre.2.1 r.pre.2.2.1 a (fun _ _ => r.pre.2.2.2.1) fun _ => r.pre.2.2.2.2.1) :=
  let ⟨s, e, _, r, _⟩ := acct_Q.1; let ⟨st, a⟩ := r.acc; ⟨s, e, r, st, a, whole_toy okQuad r.pre.1 r.pre.2.1 r.pre.2.2.1 a fun _ => r.pre.2.2.2.2.1,
    whole_N okQuad r.pre.1 r.pre.2.1 r.pre.2.2.1 a (fun _ _ => r.pre.2.2.2.1) fun _ => r.pre.2.2.2.2.1⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.endQuad_ex
#print axioms LedgerRules.Safe.Demo.whole_ex
#print axioms LedgerRules.Safe.Demo.node_ex
#print axioms LedgerRules.Safe.Demo.toy_ex
