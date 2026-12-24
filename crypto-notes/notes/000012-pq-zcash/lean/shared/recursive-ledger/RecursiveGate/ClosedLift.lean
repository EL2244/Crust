import RecursiveGate.CipherLift
import TowerBytes.RealInIdeal
import TowerProofs.RealCipherCalls
/-! The lift, closed: both good events in the one cipher; real BLAKE3 is a point of the model; logs of real calls exist. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut
set_option autoImplicit false
namespace RecursiveGate.CipherLift
open TowerProofs TowerField Rows
open TowerProofs.BlakeCipher (ρ outp)
open ChildLayoutSteps (Cell)
variable {D : Finset (In × Cell)} {c : CompiledCircuits.Cf} {B : Cu → Prop}
theorem Rare.or {Qy Ent} {I : Ideal Qy Ent} {P R : Finset Ent → Prop} {Q a b} (p : I.Rare P ∅ Q a) (r : I.Rare R ∅ Q b) : I.Rare (fun D => P D ∨ R D) ∅ Q (a + b) := fun β A q => (I.PrC_mono fun ω _ => by
  generalize (∅ : Finset Ent) = D; clear q; induction A generalizing D with | ret => exact id | ask q k j => exact fun e => or_or_or_comm.1 (e.imp_right (j _ _))).trans ((I.PrC_or ..).trans (add_le_add (p β A q) (r β A q)))
/-- the step event, one cipher both ways, any Q, any registry that passes the tests: at every moment the message log is good for proofs and folds -/
theorem good_rare {R : Rg} (h : R.Ok) (Q : ℕ) : bun.ideal.Rare (fun D => ¬ (R.Step (W D) ∧ R.Last (· ∈ W D))) ∅ Q (ρ * (Q / 2 ^ 131 + (2053 + 33 * #R.ids.toFinset) * Q ^ 2 / 2 ^ 256)) := fun β A q => by
  have n : (#R.ids.toFinset : ℝ) ≤ 256 := by exact_mod_cast (card_le_card fun i m => mem_range.2 (h.2.2 i (List.mem_toFinset.1 m)).1.2.1).trans_eq (card_range 256)
  refine (Rare.imp (fun _ => not_and_or.1) (Rare.or (step_rare h Q) (last_rare h Q)) β A q).trans ?_
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left n (Nat.cast_nonneg Q), Nat.cast_nonneg (α := ℝ) Q]) (zero_le_one.trans BlakeCipher.rho1)
/-- the join's premise from calls: a log that shows c and holds the calls B holds their messages -/
theorem holdsB (s : Shows D c) (b : ∀ u, B u → Has D u) (e) (w : WB c B e) : e ∈ W D := holds s ⟨w.1, fun u m => b u (w.2 u m)⟩
theorem W_col (hc : ¬ sig.Col (· ∈ D)) : ¬ RecursiveVerifier.WholeMessageStep.sig.Col (· ∈ W D) := fun ⟨e, f, a, b, x, _, d⟩ => by
  obtain ⟨u, m, p, q⟩ := mW.1 a; obtain ⟨v, o, r, s⟩ := mW.1 b
  cases Sig.uniq hc m o ((if_pos p.2.wf).trans (if_pos r.2.wf).symm) (show (ou u 0).lo = (ou v 0).lo from q ▸ s ▸ d); exact x (Prod.ext (p.uniq hc r) (q.trans s.symm))
theorem real : ∃ ω, cf ω = CompiledCircuits.realC := have ⟨C, e, _⟩ := ByteImages.realC; ⟨Sum.elim C fun _ => 1, by
  funext t l k p q; have := BlakeCipher.real_E (t := t) (lf := l) (k := k) (p := p) (q := q) ⟨rfl, rfl⟩ (Equiv.apply_symm_apply ..)
  exact congrArg (fun y : Out => (uD y.lo, uD y.hi)) ((congrArg (outp (cD k)) ((congrFun e (zi (t, l, k, p, q))).trans this.symm)).trans (Equiv.apply_symm_apply ..))⟩
/-- any list of real calls is held by a log of one point of the model, no longer than the list -/
theorem real_log (l : List Cu) : ∃ ω D, (∀ e ∈ D, bun.ideal.Gr ω e) ∧ #D ≤ l.length ∧ Shows D CompiledCircuits.realC ∧ ∀ u ∈ l, Has D u := have ⟨ω, e⟩ := real
  have g : ∀ e ∈ (l.map fun u => bun.ideal.ans ω (.inl (own (zi u)).1)).toFinset, bun.ideal.Gr ω e := fun _ m => have ⟨_, _, y⟩ := List.mem_map.1 (List.mem_toFinset.1 m); y ▸ bun.ideal.gr_ans ..
  ⟨ω, _, g, (List.toFinset_card_le _).trans_eq (List.length_map _), e ▸ shows g, fun _ m => ⟨_, List.mem_toFinset.2 (List.mem_map_of_mem m)⟩⟩
#print axioms good_rare
#print axioms holdsB
#print axioms W_col
#print axioms real_log
end RecursiveGate.CipherLift
