import RecursiveGate.RootStepWorld
import RecursiveGate.FirstUnderGate
/-! Vacuity checks on the main theorems, the gate theorems and First. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate.VacuityChecks
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits RecursiveGate.RootCheck LedgerRules.RecursiveRows
open ChildLayoutSteps (Cell)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqOut
def Real (B : Finset (Wi × Cell)) : Prop := ∃ e ∈ B, dg e = (xo realC e.1 0).lo
-- In this upper bound, 2^-152 per query is the probability that a backward query returns a well-formed input, which has 152 fixed bits (wf_density). The proof counts that as a failure.
theorem real_rare (Q : ℕ) : CipherLift.bun.ideal.Rare (fun D => Real (CipherLift.W D)) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 256 + 1 / 2 ^ 152) + (0 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) :=
  CipherLift.lift (by positivity) le_rfl (by simp [Real]) (fun D x n => by
    refine le_trans (Nat.cast_le.2 (card_le_card fun c m => ?_)) ((wt.hp x (xo realC x 0).lo).trans (le_of_eq (by ring)))
    simp only [mf, mem_univ, true_and] at m ⊢; obtain ⟨e, a, b⟩ := m
    rcases mem_insert.1 a with rfl | a; exacts [b, (n ⟨e, a, b⟩).elim]) Q
/-- The hypothesis of the gate and node theorems asks for real BLAKE3 answers, so the ideal cipher of Gt.good rarely meets it, and the two do not compose. This holds for any registry, with no test, and even without Good and Unf. -/
theorem holds_rare (Q : ℕ) : CipherLift.bun.ideal.Rare (fun D => CipherLift.Shows D realC ∧ ∃ x, WB realC (CipherLift.Has D) (wi x, xo realC (wi x))) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 256 + 1 / 2 ^ 152) + (0 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) :=
  CipherLift.Rare.imp (fun _ ⟨s, _, h⟩ => ⟨_, CipherLift.holds s h, rfl⟩) (real_rare Q)
theorem holds_rare' (Q : ℕ) : CipherLift.bun.ideal.Rare (fun D => ∃ (g : Gt) (Ex h R V e o r one many blk a ws n : _), g.Holds Ex D (calls h R V e o r one many blk a ws) n) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 256 + 1 / 2 ^ 152) + (0 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) :=
  CipherLift.Rare.imp (fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ => ⟨h.1.1, _, h.2.1 _ (.head _)⟩) (holds_rare Q)
/-- The same for the local form (bytesL, nodeL, joinL at g.rd), whatever oracle Check used -/
theorem gd_rare {g : Gt} (t : g.ok = true) (Q : ℕ) : CipherLift.bun.ideal.Rare (fun D => ∃ Ex X n v, ¬ sig.Col (· ∈ CipherLift.W D) ∧ g.R.Acc (· ∈ CipherLift.W D) n ∧ g.R.Named (· ∈ CipherLift.W D) n v ∧ g.R.Gd (g.rd Ex) (· ∈ CipherLift.W D) X n.id ((g.rd Ex).nar n.id v)) ∅ Q
    (BlakeCipher.ρ * (Q * (1 / 2 ^ 256 + 1 / 2 ^ 152) + (0 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) :=
  CipherLift.Rare.imp (fun _ ⟨_, _, _, _, l, a, x, y⟩ => have ⟨e, p, q, _⟩ := (Gt.own t l a x y).2; ⟨e, p, by rw [WholeMessageStep.dg, q]⟩) (real_rare Q)
/-- bytesL's free oracle is real BLAKE3 on the header -/
theorem h_real {g : Gt} (t : g.ok = true) {Ex B X n v h z} (l : ¬ sig.Col B) (a : g.R.Acc B n) (x : g.R.Named B n v) (y : g.R.Gd (g.rd Ex) B X n.id ((g.rd Ex).nar n.id v)) (b : Has h B z) (d : (xh h (wi z) 0).lo = n.d) : xh h (wi z) = xo realC (wi z) := by
  obtain ⟨e, p, q, -, s⟩ := (Gt.own t l a x y).2; cases Sig.uniq l p b rfl (s.trans d.symm); exact q
theorem W0 : CipherLift.W ∅ = ∅ := eq_empty_of_forall_notMem fun _ m => by obtain ⟨_, m, -⟩ := CipherLift.mW.1 m; cases m
theorem no_acc (R : Rg) {B} (e : ∀ y, ¬ B y) {i tr a} : ¬ R.lay.fmt.Acc B i (ver (R.VN i)) [] tr a := fun t => by
  by_cases m : i ∈ R.ids; obtain ⟨_, _, _, _, _, _, -, -, -, _, -, b⟩ := (Rg.VN_first m).order t; exact e _ b
  rw [Rg.VN, if_neg m] at t; cases t with | send t => cases t
/-- Holds can be met and Gives can fail: the end needs Check -/
theorem needs_check (g : Gt) (Ex n) : g.Holds Ex ∅ [] n ∧ ¬ g.Gives Ex ∅ n := by
  have e : ∀ y, ¬ y ∈ CipherLift.W ∅ := by simp [W0]
  have c : ¬ sig.Col (· ∈ CipherLift.W ∅) := fun ⟨y, _, a, _⟩ => e y a
  have k : ∀ v, ¬ g.R.Named (· ∈ CipherLift.W ∅) n v := fun _ ⟨_, _, a, _⟩ => no_acc _ e a.1
  exact ⟨⟨⟨nofun, ⟨c, fun y m => (e y m).elim, fun _ _ _ a => (no_acc _ e a).elim⟩, c, fun _ _ _ _ f _ _ y m => by
    obtain ⟨_, -, -, p, -⟩ := Rg.all_kid f y m; generalize y.m = a, y.d = b at p; cases p with | nil p => exact (e _ p).elim⟩, nofun, fun v x => (k v x).elim⟩, fun ⟨v, x, _⟩ => k v x.1⟩
/-- Controls for First: a verifier that reads the cell of step 1, or draws a coin before it commits, fails -/
theorem ctl1 (a b : Cell) (h : a ≠ b) (n) : ¬ First id n (.send 8 fun x => .coin 0 fun c => if c = a then .rej else .commit 0 (.coin 0 fun _ => .ret (x, []))) := fun ⟨_, e, _⟩ => by
  simp only [ver, WholeMessageStep.norm, IOP.send.injEq, true_and] at e; have := congrFun e []; simp only [IOP.coin.injEq, true_and] at this; have := congrFun this a
  simp only [IOP.send.injEq, true_and, if_true, WholeMessageStep.norm] at this; cases congrFun this []
theorem ctl2 (n) : ¬ First id n (.send 8 fun x => .coin 0 fun _ => .coin 0 fun _ => .commit 0 (.coin 0 fun _ => .ret (x, []))) := fun ⟨_, e, _⟩ => by
  simp only [ver, WholeMessageStep.norm, IOP.send.injEq, true_and] at e; have := congrFun e []; simp only [IOP.coin.injEq, true_and] at this; have := congrFun this default
  simp only [IOP.send.injEq, true_and] at this; cases congrFun this []
/-- Wired is no tautology: a block and its copy with one stored word changed are not both wired -/
theorem ctl3 (w z) (a : FirstWires.Wired w z) : ¬ FirstWires.Wired w (Function.update z 77 (z 77 + 1)) := fun b => by
  have := FirstWires.fixed a b (fun j _ _ => (Function.update_of_ne (by omega) ..).symm) 77 (by omega); simp at this
/-- The ideal cipher rarely meets the local hypothesis Loc either. Given Check, Loc already amounts to the gate theorem's conclusion. -/
theorem loc_rare (Q : ℕ) : CipherLift.bun.ideal.Rare (fun D => ∃ (g : Gt) (Ex h R V e o r one many blk a ws n : _), g.Loc Ex (· ∈ CipherLift.W D) (calls h R V e o r one many blk a ws) n) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 256 + 1 / 2 ^ 152) + (0 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) :=
  CipherLift.Rare.imp (fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ => ⟨_, h.2.1 _ (.head _), rfl⟩) (real_rare Q)
theorem lists_loc {g : Gt} {Ex B C n l} (c : ¬ sig.Col B) (b : ∀ x ∈ C, B (wi x, xo realC (wi x))) (h : g.Lists Ex B n l) : g.Loc Ex B C n :=
  have ⟨v, X, _, e, x, _, y⟩ := h; ⟨c, b, fun _ => ⟨v, X, (x.1 v).2 rfl, (y (n.id, v) (by rw [e]; exact .head _)).1.2.2.2.2⟩⟩
theorem has_ans (ω u) : CipherLift.Has (insert (CipherLift.bun.ideal.ans ω (.inl (CipherLift.own (CipherLift.zi u)).1)) ∅) u := ⟨_, mem_insert_self _ _⟩
/-- Rare is no tautology: one call puts a message into the log -/
theorem not_rare : ¬ CipherLift.bun.ideal.Rare (fun D => CipherLift.W D ≠ ∅) ∅ 1 (1 / 2) := fun h => by
  have e : ∀ c k, top c k [] = (bk [] 0 k, []) := fun _ _ => by simp [top, tr, chn]
  let u := bk [] 0 (uD default); have := h _ (.ask (.inl (CipherLift.own (CipherLift.zi u)).1) fun _ => .ret ()) fun _ => le_rfl
  obtain ⟨ω, -⟩ := CipherLift.real; have p : (0 : ℝ) < #(CipherLift.bun.ideal.con ∅) := Nat.cast_pos.2 (card_pos.2 ⟨ω, (Ideal.mem_con _).2 nofun⟩)
  rw [Ideal.PrC, filter_true_of_mem, div_self p.ne'] at this; norm_num at this
  exact fun ω _ => .inr (ne_empty_of_mem (CipherLift.holds (CipherLift.shows (ω := ω) fun e m => by rw [mem_insert.1 m |>.resolve_right nofun]) (e := (default, xo (CipherLift.cf ω) default)) ⟨rfl, fun v m => by erw [e] at m; cases List.mem_singleton.1 m; exact has_ans ω u⟩))
#print axioms loc_rare
#print axioms lists_loc
#print axioms not_rare
#print axioms holds_rare'
#print axioms gd_rare
#print axioms h_real
#print axioms needs_check
#print axioms ctl3
end RecursiveGate.VacuityChecks
