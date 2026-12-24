import LedgerRules.PayHiddenChildCheck
import LedgerRules.JoinedDerivation
import LedgerRules.HiddenChildStep
/-! The recursive back end: the step below pay, from HiddenChild.child_step on the compiled circuit's own table (the model of the child circuit: the child's slice of BLAKE3 is an ideal cipher with log D). -/
theorem CompiledCircuits.FrameRows.cut_app {Lg I P Hs H Au} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true) {u : Cut P H} (hu : u.R.Natural)
    {Gs j p L gs w} (c : u.R.checkCL I.cv Gs x.1.b x.1.cap j false p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) (t : LedgerRules.ChainCircuits.R I.o P Hs Au (.v (u.inp (wit L LedgerRules.ChainCircuits.decW x.2)).1) (.v [] w) = some [])
    (r : x.1.read x.2 = [.v (u.inp (wit L LedgerRules.ChainCircuits.decW x.2)).1 w]) : x.App I P Hs Au := fun _ v _ => r ▸ ⟨Bool.and_eq_true_iff.2 ⟨Option.isSome_of_eq_some t, v⟩, (leaf hL s k hu c f).2.1 ▸ .head _⟩
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
variable {c : Cfg} {b : ByteArray} {cap j : ℕ} {p : Prog} {L : Lay} {gh g : Prog × Lay} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
variable (c L gh) in
def vR (T : ℕ → ℕ → UInt64) (w : Asg) : VIn W4 UInt64 Bool := let i := c.cut.inp (wit L decW w); (i.1, fill i.2 (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows)
variable (b cap L gh D) in
open RowChecker Leaf in
/-- every assignment that fills the compiled circuit on logged calls has a decoded table, and with its rows it is a true V fact -/
def DownR : Prop := ∀ w, w 168 = 1#64 → (∀ i < cap, BK (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (blk w i)) → (glueC b).Sat w → ∃ T, c.DecC D (ev w (gh.2.var 247)) T ∧
  LedgerRules.ChainCircuits.R (c.instQ h c.chid QuadByteHash.p12).o c.P c.Hs c.Au (.v (c.vR L gh T w).1) (.v [] (c.vR L gh T w).2) = some []
variable (b cap L gh D) in
open RowChecker Leaf in
/-- the same for any relation R over the child: its checks hold, and the decoded rows meet the child's relation on R's ports -/
def DownQ (R : Rel Ck) : Prop := ∀ w, w 168 = 1#64 → (∀ i < cap, BK (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (blk w i)) → (glueC b).Sat w → let o := (c.instQ h c.chid QuadByteHash.p12).o; ∃ T, c.DecC D (ev w (gh.2.var 247)) T ∧
  (∀ z ∈ R.cks (val o) (wit L decW w), z.2.ok = true) ∧ c.cut.inn o (R.port (val o) (wit L decW w)) (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL
theorem stepQ {R : Rel Ck} (hN : R.Natural) (k : c.checkQ R b cap j p L gh m g = true) (mca : Mca) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ)
    (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ DownQ b cap L gh (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) h R) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.cons.injEq, and_true] at k
  obtain ⟨⟨⟨⟨⟨⟨o, n⟩, k⟩, k3⟩, sv⟩, o1⟩, om⟩ := k
  refine (Ideal.Pr_mono _ fun ω => mt fun d w z1 z2 z3 => ?_).trans (HiddenChild.child_step (pk := c.chid) o1 ((CompiledPolyTest.omOk_eq _).symm.trans om) mca k3 q A hQ)
  obtain ⟨-, tr, a, x, f, ac, -, ab, ca, H⟩ := d.2 w ⟨z1, z2, tableC_holds z3⟩
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  obtain ⟨_, _, ⟨b1, -, rfl⟩, -, b3, b4⟩ := leaf_rows r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ z1 z2 z3 hN k
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildWeights.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  replace H := fun b : ∀ j < 8, ev w (gh.2.var (204 + 6 * j)) = 0 ∨ ev w (gh.2.var (204 + 6 * j)) = 1 => holds_congr (fun i l => px i (by omega)) (H fun j l => by
    rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  exact ⟨_, ⟨tr, a, f, ac, by rwa [MaskedVerifierText.L0, UInt64.ofBitVec.inj (px 54 (by omega))] at ca, rfl⟩, b1, inn_of h n o b3 H⟩
theorem stepR (k : c.checkR b cap j p L gh m g = true) (mca : Mca) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ)
    (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ DownR b cap L gh (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) h) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω => mt fun d w z1 z2 z3 => (d w z1 z2 z3).imp fun T t => ⟨t.1, ?_⟩).trans (stepQ h (R := c.cut.R) (cutQuad_ok (o := (c.instQ h c.chid QuadByteHash.p12).o) c.vt_nat).natural k mca q A hQ)
  simp only [checkR, checkQ, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at k
  rw [show c.Hs = _ from ite_eq_right (by omega)]
  dsimp only [vR]
  exact (cutQuad_ok c.vt_nat).join _ (c.cut.inp (wit L decW w)) _ ((VIn.shape_iff c.P _ _).2 (Tr.vin.unit_ofVars _ _)) ((live_ok c.P).1 t.2.1) t.2.2
/-- pay under 'joined', given DownR on the log D (which stepR bounds) and no other premise on the child: tables tb decoded from the log serve every object of this compiled circuit that also passes on logged calls (the hand-off) -/
theorem pay_app {Lg} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (k : c.checkR b cap j p L gh m g = true) (d : DownR b cap L gh D h) :
    ∃ tb : Asg → ℕ → ℕ → UInt64, ∀ x : FrameRows.Ob, x.1.b = b → x.1.cap = cap → x.Sat Lg → x.Sat (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) → FrameRows.check x.1.g b cap x.1.p x.1.L = true → (p.port.map (·.2)).take 4 = x.1.F.take 4 →
      x.1.read x.2 = [.v (c.vR L gh (tb x.2) x.2).1 (c.vR L gh (tb x.2) x.2).2] → c.DecC D (ev x.2 (gh.2.var 247)) (tb x.2) ∧ x.App (c.instQ h c.chid QuadByteHash.p12) c.P c.Hs c.Au := by
  choose! tb t using d
  refine ⟨tb, ?_⟩
  rintro x rfl rfl s z f e r
  simp only [checkR, checkQ, Bool.and_eq_true] at k
  have t := t _ z.1 z.2.1 z.2.2
  exact ⟨t.1, FrameRows.cut_app (I := c.instQ h c.chid QuadByteHash.p12) (u := c.cut) hL s f (cutQuad_ok (o := (c.instQ h c.chid QuadByteHash.p12).o) c.vt_nat).natural k.1.1.1.1.2 e t.2 r⟩
#print axioms stepQ
#print axioms stepR
#print axioms pay_app
end CompiledCircuits.Cfg
