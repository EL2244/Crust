import Advice.WalletParts
import TowerChecks.LeafCircuits
/-! members S|V EXPANDED ADVICE TABLES : for each table, prints whether it is a member of the wallet relation and whether the clauses hold on what the decoders return; it exits 0 whatever the results. -/
open CompiledCircuits LedgerRules.ChainCircuits Advice.WalletParts Kit TowerField Leaf RowChecker

instance (z : Nat → K) : Decidable (Block.SelRel z) := by unfold Block.SelRel; infer_instance
def blockOk (z : Nat → K) : Bool :=
  (!(z 167).getLsbD 56 || let y := realC (z 166) (z 167 &&& 0xff000000ff) (d4 z 176) (d4 z 168) (d4 z 172); y.1 = d4 z 184 && (!(z 167).getLsbD 63 || y.2 = d4 z 180)) &&
  decide (Block.SelRel z) && z 188 ^^^ z 189 ^^^ z 190 = z 188 + z 189 + (BitVec.ofBool (Block.cin z)).setWidth 64 &&
  (z 191).getLsbD 0 = decide ((z 188).toNat + (z 189).toNat + (Block.cin z).toNat ≥ 2 ^ 64) && z 191 >>> 2 = 0 && z 192 = z 188 &&& z 189
/-- a test of OnTab, for the item in the table -/
def member (R : Array RowChecker.Row) (cap id : Nat) (w : Nat → K) : Bool :=
  w 168 = 1 && w 173 = .ofNat 64 id && (List.range cap).all (fun b => blockOk (blk w b)) && R.all fun r => dotv w r.ps = lcv w r.c

theorem blockOk_sound {z} (h : blockOk z = true) : BK RealLg z := by
  simp only [blockOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨g, s⟩, a⟩, b⟩, c⟩, d⟩ := h
  refine ⟨fun on => ?_, s, a, b, fun i k => ?_, d⟩
  · obtain g | ⟨x, y⟩ := g
    · simp_all
    · exact ⟨_, ⟨x.symm, rfl⟩, fun t => by obtain y | y := y; simp_all; exact y.symm⟩
  · have := congrArg (·.getLsbD (i - 2)) c
    simpa [show 2 + (i - 2) = i by omega] using this
theorem member_sound {R cap id w} (h : member R cap id w = true) : OnTab R cap id (d4 w 169) w := by
  simp only [member, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Array.all_eq_true_iff_forall_mem, List.mem_range] at h
  exact ⟨h.1.1.1, fun b k => blockOk_sound (h.1.2 b k), h.2, rfl, h.1.1.2⟩

/-! The clauses are decidable as they stand, apart from their existential quantifiers. -/
instance (sg k m) : Decidable (Sgn sg k m) := by unfold Sgn; infer_instance
def s3 (x : SPub W4 U) (w : SWit W4 U Bool) (sg : List (ChainSigSet.Sig K)) : Bool := match w.auth with
  | [⟨[rt, hv], [t], [], []⟩, ⟨[k, uw], [], [], p⟩, ⟨[k', uw'], [], [], p'⟩] => decide (p.length = 4 ∧ p'.length = 4 ∧
    w.au = H 192 [⟨t, 1, 4, 0⟩, rt, hv] ∧ climb 193 (H 194 [k, uw]) p = rt ∧ climb 193 (H 194 [k', uw']) p' = rt ∧
    t ≤ 2 ∧ (1 < t → bits (p.map (·.1)) < bits (p'.map (·.1))) ∧ Sgn sg k (H 20 [x.m, ⟨w.lo, w.hi, 0, 0⟩]) ∧ Sgn sg k' (H 20 [x.m, ⟨w.lo, w.hi, 0, 0⟩]))
  | _ => false
def sOk (y : W4) (x : SPub W4 U) (w : SWit W4 U Bool) (sg : List (ChainSigSet.Sig K)) : Bool :=
  decide (y = H 26 [x.A, x.m, num x.k, x.Ap] ∧ (w.blinds.length = 4 ∧ x.A = H 16 [H 13 (w.al :: w.blinds.map fun b => H 1 [w.au, b]), w.rest]) ∧ (w.lo ≤ x.k ∧ x.k < w.hi)) && s3 x w sg
theorem sOk_sound {y x w sg} (h : sOk y x w sg = true) : SOk y x w (Sgn sg) := by
  simp only [sOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2.1, h.1.2.2, ?_⟩
  have k := h.2
  unfold s3 at k
  split at k
  · next e => exact ⟨_, _, _, _, _, _, _, _, _, e, of_decide_eq_true k⟩
  · cases k
instance (w : VWit W4 U Bool) (j b k) : Decidable (∃ lo ≤ b, port w j = (true, k, lo)) :=
  decidable_of_iff ((port w j).2.2 ≤ b ∧ port w j = (true, k, (port w j).2.2)) ⟨fun h => ⟨_, h⟩, fun ⟨_, a, e⟩ => by rw [e]; exact ⟨a, rfl⟩⟩
instance (x w y) : Decidable (VOut x w y) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

def main (args : List String) : IO UInt32 := do
  let [name, xf, af, tf] := args | throw (.userError "members S|V EXPANDED ADVICE TABLES")
  let x := parse (← IO.FS.readBinFile xf); let R := table x 8192; let t ← IO.FS.readBinFile tf
  let (p, L) :: g :: gs := (if name = "S" then circuitS c4 else circuitV c4).advice (← IO.FS.readBinFile af) | throw (.userError "advice")
  let a := advOf []
  let d : Cfg.AdTop := ⟨p, p, L, L, g, g :: gs, a, a⟩
  for i in [0:t.size / (8 * x.NB * x.nwd)] do
    let words ← (Array.range (x.NB * x.nwd)).mapM fun j => pure (Advice.CircuitText.word t (i * x.NB * x.nwd + j)).toBitVec
    let w := fun c => if 166 ≤ c % 256 ∧ c % 256 < 166 + x.nwd then words.getD (c / 256 * x.nwd + c % 256 - 166) 0 else 0
    let y := decW (d4 w 169)
    let clauses := if name = "S" then sOk y (decS d w).1 (decS d w).2 (decG d w) else decide (VOut (decV d w).1 (decV d w).2 y)
    IO.println s!"table {i}: member {member R x.NB (if name = "S" then 10 else 8) w}, clauses {clauses}"
  pure 0
