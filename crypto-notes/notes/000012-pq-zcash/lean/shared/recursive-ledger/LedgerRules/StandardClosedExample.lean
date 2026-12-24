import LedgerRules.StandardAccountExample
/-! The account example at the standard dials under the closed instance (tagged BLAKE3, Keccak-p[1600,12], 16,384 history rows), in the kernel:
    a witnessed chain with clean calls, and the premises and result of endQuad. Each call is hashed once, into a table made by untrusted meta code,
    checked entry by entry and proved to leave the hash unchanged. -/
namespace LedgerRules.Safe.Demo.Standard
open LedgerRules.ChainCircuits List Fam Lean Elab Term
set_option maxRecDepth 100000
unsafe def gen : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do let y := oQ.H t xs; ref.modify (·.put (fp t xs) (t, y :: xs)); pure y
  let F := FH 16384 H lcProof; let F0 := FH 0 H lcProof
  if okP _ F F0 16384 (tabP _ F F0 16384) then ref.get else pure .nil
elab "tabS%" : term => do pure (toExpr (← unsafe gen))
def tb : BT W4 := tabS%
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
theorem c20 : part oQ.H tb 20 = true := by rw [oQ_fast]; decide +kernel
theorem c21 : part oQ.H tb 21 = true := by rw [oQ_fast]; decide +kernel
theorem c22 : part oQ.H tb 22 = true := by rw [oQ_fast]; decide +kernel
theorem c23 : part oQ.H tb 23 = true := by rw [oQ_fast]; decide +kernel
theorem c24 : part oQ.H tb 24 = true := by rw [oQ_fast]; decide +kernel
theorem c25 : part oQ.H tb 25 = true := by rw [oQ_fast]; decide +kernel
theorem c26 : part oQ.H tb 26 = true := by rw [oQ_fast]; decide +kernel
theorem c27 : part oQ.H tb 27 = true := by rw [oQ_fast]; decide +kernel
theorem c28 : part oQ.H tb 28 = true := by rw [oQ_fast]; decide +kernel
theorem c29 : part oQ.H tb 29 = true := by rw [oQ_fast]; decide +kernel
theorem c30 : part oQ.H tb 30 = true := by rw [oQ_fast]; decide +kernel
theorem c31 : part oQ.H tb 31 = true := by rw [oQ_fast]; decide +kernel
theorem c32 : part oQ.H tb 32 = true := by rw [oQ_fast]; decide +kernel
theorem c33 : part oQ.H tb 33 = true := by rw [oQ_fast]; decide +kernel
theorem c34 : part oQ.H tb 34 = true := by rw [oQ_fast]; decide +kernel
theorem c35 : part oQ.H tb 35 = true := by rw [oQ_fast]; decide +kernel
theorem c36 : part oQ.H tb 36 = true := by rw [oQ_fast]; decide +kernel
theorem c37 : part oQ.H tb 37 = true := by rw [oQ_fast]; decide +kernel
theorem c38 : part oQ.H tb 38 = true := by rw [oQ_fast]; decide +kernel
theorem c39 : part oQ.H tb 39 = true := by rw [oQ_fast]; decide +kernel
theorem c40 : part oQ.H tb 40 = true := by rw [oQ_fast]; decide +kernel
theorem c41 : part oQ.H tb 41 = true := by rw [oQ_fast]; decide +kernel
theorem c42 : part oQ.H tb 42 = true := by rw [oQ_fast]; decide +kernel
theorem c43 : part oQ.H tb 43 = true := by rw [oQ_fast]; decide +kernel
theorem c44 : part oQ.H tb 44 = true := by rw [oQ_fast]; decide +kernel
theorem c45 : part oQ.H tb 45 = true := by rw [oQ_fast]; decide +kernel
theorem tb_ok : memo oQ.H tb = oQ.H := memo_eq _ _ (n := 46) (by decide +kernel) (by
  simp only [range_succ, forall_mem_append, forall_mem_singleton, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45]; simp)
def tbP : BT W4 := eval% tabP oQ (FS 16384) (FS 0) 16384
theorem okP_std : okP oQ (FS 16384) (FS 0) 16384 tbP = true :=
  have g : ∀ H e, okP _ (FH 16384 H e) (FH 0 H e) 16384 tbP = true → okP oQ (FS 16384) (FS 0) 16384 tbP = true := fun _ e => by subst e; exact id
  g _ tb_ok (by decide +kernel)
abbrev F := FS 16384
/-- the premises of the account example, and its results -/
theorem account_std : ∃ s, (∃ s0, accQ oQ (FS 0) = some s0 ∧ s = pad oQ 16384 s0) ∧ PreQ oQ F s ∧ ResQ oQ F s := let ⟨_, e, k⟩ := resP okP_std; ⟨_, ⟨_, e, rfl⟩, k⟩
/-- The chain of the account example (accQ) is a witnessed chain at the standard dials: seven blocks, one mint and a spend, with clean lists of calls. -/
theorem ledger_std : ∃ (ch : List (Blk W4 × List (Mt W4))) (Sg D D2 : _) (nc : NC oQ.H (zero oQ) D2) (Z : List (WB W4)),
    (∃ s0, accQ oQ (FS 0) = some s0 ∧ let s := pad oQ 16384 s0; ch = s.ch ∧ Sg = SQ oQ F s ∧ D = DQ oQ F s ∧ D2 = EQ oQ F s) ∧ Cx oQ Pst D ∧
    Z.map (·.b) = bodies (ch.map (·.1)) ∧ (F.split D2 nc).Ok Sg D (leavesM (ch.map (mb oQ))) (viewsM oQ Pst (ch.map (mb oQ))) Z (mkM oQ Pst ch) ∧
    (F.split D2 nc).Ledger Z (mkM oQ Pst ch) ∧ ch.length = 7 ∧ (mints ch).length = 1 ∧ ∃ z ∈ Z, ∃ n, n ∈ (F.mv z).ins := by
  obtain ⟨s, ⟨s0, e0, e1⟩, p, r⟩ := account_std
  obtain ⟨nc, c, Z, e, ok, l⟩ := r.wit
  obtain ⟨⟨_, _, _, _, ⟨ln, mn, _, sh⟩, _⟩, ⟨pk, _⟩, _⟩ := p
  obtain ⟨lv, ml, mc⟩ := mem_flatten.1 (pk _ (.head _)).2
  have k : (xq oQ s).calls (F.N 0).sc (JQ s) ⊆ DQ oQ F s := fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _
    (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_append_left _ q⟩))))
  simp only [HN.calls, append_subset] at k
  obtain ⟨z, mz, q⟩ := ok.noBurn c k.1.1 (pk _ (.head _)).1 ml mc (j := 0) (fun _ q => k.2 (mem_flatMap.2 ⟨0, mem_range.2 (Nat.succ_pos _), q⟩)) sh rfl
  exact ⟨_, _, _, _, nc, Z, ⟨s0, e0, e1 ▸ ⟨rfl, rfl, rfl, rfl⟩⟩, c, e, ok, l, ln, mn, z, mz, _, q⟩
/-- endQuad applies to the same chain, and its first case holds -/
theorem endQuad_std : ∃ s, (∃ s0, accQ oQ (FS 0) = some s0 ∧ s = pad oQ 16384 s0) ∧ ResQ oQ F s ∧ ∃ st, ∃ a : AcceptedN oQ Pst _ F.sch LQ (LbQ oQ) (chkQ oQ s) (xsQ oQ F (LbQ oQ) s.cl) s.ch st,
    ∃ (tr : _) (hB : Tg (BQ oQ F s)) (ho : (hon oQ s).Ok 4 F), ∃ g, type_of% (endQuad (okS 16384) (X := UQ s) (Ver := Ver s) tr hB ho a.split.1 g) ∧
      (hon oQ s).Safe oQ Pst ((dialS 16384 0).h Pst) 4 (Ver s) (JQ s) s.ch :=
  let ⟨s, n, _, r⟩ := account_std; let ⟨st, a⟩ := r.acc; let ⟨b, c, d, f, _, g⟩ := r.pre
  ⟨s, n, r, st, a, b, c, d, fun _ => ⟨f, g⟩, endQuad (okS 16384) b c d a.split.1 fun _ => ⟨f, g⟩, r.safe⟩
end LedgerRules.Safe.Demo.Standard
#print axioms LedgerRules.Safe.Demo.Standard.account_std
#print axioms LedgerRules.Safe.Demo.Standard.ledger_std
#print axioms LedgerRules.Safe.Demo.Standard.endQuad_std
