import LedgerRules.HiddenChildStep
import LedgerRules.EightWordSound
import LedgerRules.ByteEndStatements
import LedgerRules.TowerNode
import LedgerRules.BuiltLaneNode
import TowerProofs.ChildMcaCertificate
import TowerProofs.RunBounds
/-! From assignments of the two cell circuits (V in the eight-word form, and S) through V's hidden child to the ledger on words. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum CompiledCircuits.MaskedVerifierText
open Leaf (Dg d4)
variable {I : Inst}
variable (I) in
/-- each cell has evidence s for its S item and v for (D, A); A is an anchor of the table, or H_it(D, A) is the cell's V item -/
def HasQ (v : Dg → Dg → Prop) (s : Dg → Prop) (q : StmTop W4) : Prop := ∀ c ∈ q.cells, s (encW c.2.2) ∧ ∃ A, (A ∈ q.table ∨ I.o.H DomainTagNumber.it [c.1, A] = c.2.1) ∧ v (encW c.1) (encW A)
theorem HasQ.mono {v v' s s' q} (a : ∀ y A, v y A → v' y A) (b : ∀ y, s y → s' y) (h : HasQ I v s q) : HasQ I v' s' q := fun c m => (h c m).imp (b _) (.imp fun _ => .imp_right (a _ _))
theorem HasQ.hasTop {v s q} {e : Bool → Dg → Prop} (a : ∀ y A, v (encW y) (encW A) → e true (encW (I.o.H DomainTagNumber.it [y, A]))) (b : ∀ y, s y → e false y) (h : HasQ I v s q) : HasTop I e q :=
  fun c m => (h c m).imp (b _) fun ⟨A, x, y⟩ => x.elim (fun x => .inr ⟨A, x, a _ _ y⟩) fun x => .inl (x ▸ a _ _ y)
/-- w meets all rows of the circuit ex on real BLAKE3 blocks and shows y -/
def OnFile (ex : ByteArray) (y : Dg) (w : ℕ → TowerField.K) : Prop := ∃ id, OnTab (table (parse ex) 8192) (parse ex).NB id y w
namespace Cfg
variable {c : Cfg} {c0 ex c1 ex' : ByteArray} {p p' : Prog} {L L' : Lay} {gh g : Prog × Lay} {gs : List (Prog × Lay)} {x x' : Adv} {m : HiddenVerifierText.Map} (n : c.ts = 1)
/-- what 'the table T is decoded from the log D for the assignment w' means; dcC = DecC -/
abbrev Dcd := Lg → Asg → (ℕ → ℕ → UInt64) → Prop
def dcC (c : Cfg) (gh : Prog × Lay) : Dcd := fun D w => c.DecC D (ev w (gh.2.var 247))
variable (ex L gh) in
/-- every assignment that fills V's circuit, calls on the child's slice read in D, has a decoded table, and with its rows it is a true V fact on its eight public words -/
def DownCChild (Dc : Dcd) (D : Lg) : Prop := ∀ w, Tb (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (table (parse ex) 8192) (parse ex).NB w → ∃ T, Dc D w T ∧
  VOkQ (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs c.Au (decW (d4 w 169)) (decW (d4 w 176)) (unitP c.cut L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows) w)
section
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk checkPWide
variable (k : c.checkCWide c0 ex p L gh x m g = true)
include k
omit n in
theorem kidWide : c.checkPWide c0 ex p L gh x = true ∧ HiddenChild.okAll (HiddenChild.chid c.chid) = true ∧ OmPolyForm.omOk (HiddenChild.SP c.chid) = true ∧ ∃ f pv, HiddenChild.checkAsk (HiddenChild.SP c.chid) (table (parse ex) 8192) (parse ex).NB f pv m g.1 g.2 = true := by
  simp only [checkCWide, Bool.and_eq_true] at k; exact ⟨k.1.1.1.1, k.1.2, (CompiledPolyTest.omOk_eq _).symm.trans k.2, _, _, k.1.1.1.2⟩
/-- a table that holds on the child's statement words y completes the rows to a true V fact -/
theorem unit_q {B w y T} (d : ∀ z a b, B (z, a) → B (z, b) → a = b) (z : Tb (Hy B) (table (parse ex) 8192) (parse ex).NB w) (ab : ∀ j < 55, w (m.c (193 + j)) = y.getD j 0)
    (H : (∀ j < 8, ChildWeights.port y (11 + 6 * j) = 0 ∨ ChildWeights.port y (11 + 6 * j) = 1) → ChildWeights.Tab.Holds ⟨16384, T, ChildWeights.port y, c.chid, QuadByteHash.p12⟩) : y.getD 54 0 = ev w (gh.2.var 247) ∧
    VOkQ (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs c.Au (decW (d4 w 169)) (decW (d4 w 176)) (unitP c.cut L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows) w) := by
  simp only [checkCWide, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, -⟩, sv⟩, -⟩, -⟩ := k
  obtain ⟨f', r1, r2⟩ := hy_fun d
  obtain ⟨o, u⟩ := okQ k
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ n c.chid QuadByteHash.p12).real
  obtain ⟨b0, b1, b2, b3⟩ := q_sound (cutQuad_ok (o := (c.instQ n c.chid QuadByteHash.p12).o) c.vt_nat) r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ (partsQ (fitInst n o c.chid QuadByteHash.p12) k).1 z.1 z.2.1 z.2.2
  have px : ∀ i < 55, ChildWeights.port y i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  replace H := fun b : ∀ j < 8, ev w (gh.2.var (204 + 6 * j)) = 0 ∨ ev w (gh.2.var (204 + 6 * j)) = 1 => holds_congr (fun i l => px i (by omega)) (H fun j l => by
    rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  refine ⟨UInt64.ofBitVec.inj (px 54 (by omega)), _, _, rfl, b0, b1, ?_⟩
  rw [show c.Hs = _ from if_neg (by omega)]
  exact (cutQuad_ok c.vt_nat).join _ _ _ ((VIn.shape_iff c.P _ _).2 (Tr.vin.unit_ofVars _ _)) b2 (inn_of n u o b3 H)
/-- no probability: the child's event on this circuit gives DownCChild -/
theorem downCFile {D pv} (d : HiddenChild.DownC c.chid (table (parse ex) 8192) (parse ex).NB m pv D) : DownCChild ex L gh n (c.dcC gh) D := fun w z =>
  have ⟨_, tr, a, _, f, ac, _, ab, ca, H⟩ := d.2 w z; have u := unit_q n k d.1 z ab H; ⟨_, ⟨tr, a, f, ac, by rwa [MaskedVerifierText.L0, u.1] at ca, rfl⟩, u.2⟩
/-- The child's step: BLAKE3's cipher ideal on the child's slice, real beside it -/
theorem stepKidQ {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ)
    (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ DownCChild ex L gh n (c.dcC gh) (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  have ⟨_, a, b, _, _, u⟩ := kidWide k; (Ideal.Pr_mono _ fun _ => mt (downCFile n k)).trans (HiddenChild.child_step a b HiddenFolds.mca_hcChild u q A hQ)
end
variable (ex ex' L L' gh gs) (h : c.ok = true) (Ln : Lane W4) (Dc : Dcd)
/-- EndD at Dc = dcC: some of W, the V ones with tables decoded from D, witness the chain (EndB); with policy rows none of the events on words holds (EndW) -/
def EndQ (D : Lg) (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; let F := fitInst n h c.chid QuadByteHash.p12
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → Dc D w (tb w)) ∧ ∃ B ⊆ liftB I c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧
    let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
    EndB F h ch true un (sigs gs ·.2) B X QuadByteHash.p12 (lanes c.chid) ∧ (c.r ≠ 0 → EndW F h ch true un (sigs gs ·.2) B X QuadByteHash.p12 (lanes c.chid))
/-- the chain passes the native rules; each cell has in W an assignment with e (D, w) and the anchor on words 176..179, and one of the S circuit -/
def PlayQ (e : Dg → Asg → Prop) (W : List (Bool × Asg)) := let I := c.instQ n c.chid QuadByteHash.p12
  NodeTop I c.P c.Hs Ln (HasQ I (fun y A => ∃ w, (true, w) ∈ W ∧ e y w ∧ d4 w 176 = A) fun y => ∃ w, (false, w) ∈ W ∧ OnFile ex' y w)
/-- assignments of the V circuit that pass on the log D of the child's slice -/
def StepCQ (D : Lg) : Prop := ∀ ch st W, PlayQ ex' n Ln (Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) ex) W ch st → EndQ L L' gh gs n h Dc D ch W
/-- the last link of the chain: D holds the true calls of W on the slice -/
def LastQ (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := ∀ D, (∀ w, (true, w) ∈ W → ∀ b < (parse ex).NB,
  Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → StepCQ ex ex' L L' gh gs n h Ln Dc D → EndQ L L' gh gs n h Dc D ch W
variable {ex ex' L L' gh gs n h Dc}
attribute [local irreducible] check checkPWide EndB EndW
theorem stepCQ (ks : c.check .s c1 ex' p' L' gs x' = true) {D} (k : DownCChild ex L gh n Dc D) : StepCQ ex ex' L L' gh gs n h Ln Dc D := fun ch st W y => by
  classical
  choose! T t using k
  have e : ∀ w, w ∈ W.filter (fun w => w.1 = true → Tb (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (table (parse ex) 8192) (parse ex).NB w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  let I := c.instQ n c.chid QuadByteHash.p12; have F : c.Fit I := fitInst n h c.chid QuadByteHash.p12
  let E := fun (w : Bool × Asg) y => if w.1 then y = encW (I.o.H LedgerRules.ChainCircuits.DomainTagNumber.it [decW (d4 w.2 169), decW (d4 w.2 176)]) else OnFile ex' y w.2
  obtain ⟨B, b1, b2, b3⟩ := (y.mono fun _ => HasQ.hasTop (e := fun _ y => ∃ w ∈ X, E w y) (fun y A ⟨w, u, v, a⟩ => ⟨_, (e _).2 ⟨u, fun _ => v.1⟩, by simp only [E, v.2, a]; rfl⟩) fun y ⟨w, u, v⟩ => ⟨_, (e _).2 ⟨u, nofun⟩, v⟩).led (c.ok_P h) (slot F h)
  have z := b3 B (List.Subset.refl _)
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => (t w (((e _).1 u).2 rfl)).1, B, b1, b2, (fun a => ⟨a, fun r => EndB.words _ r a⟩) (End.kp (CompiledCircuits.floorT (E := E) _ _ (gives h) ?_ z) z.1)⟩
  rintro ⟨_ | _, w⟩ u y v
  · obtain ⟨_, v⟩ : OnFile ex' (encW y) w := v
    have ⟨a, _, b, d⟩ := s_ok (Hs := c.Hs) c.au_nat (parts F ks).2.2.1 v; exact ⟨rfl, a, true_s ((c.ok_P h).on _) b d, nofun⟩
  · obtain ⟨_, _, b, i, f⟩ := (t w (((e _).1 u).2 rfl)).2.item
    show UOk _ _ _ _ _ _ _ (.inr (unitP c.cut L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (T w)).rows) w)) _
    rw [b]; exact ⟨rfl, i.trans (congrArg decW v).symm, ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
theorem lastQ {ch st W} (y : PlayQ ex' n Ln (OnFile ex) W ch st) : LastQ ex ex' L L' gh gs n h Ln Dc ch W := fun _ r s => s ch st W (y.mono fun _ => .mono
  (fun _ _ ⟨w, e, ⟨_, t⟩, a⟩ => ⟨w, e, ⟨⟨t.one, fun b l => ⟨r w e b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩, a⟩) fun _ => id)
omit n h
/-- End on the two circuits -/
theorem cells_end (kv : c.checkCWide c0 ex p L gh x m g = true) (ks : c.check .s c1 ex' p' L' gs x' = true) : ∃ (n : c.ts = 1) (h : c.ok = true),
    (∀ ch st W, PlayQ ex' n Ln (OnFile ex) W ch st → LastQ ex ex' L L' gh gs n h Ln (c.dcC gh) ch W) ∧
    ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ StepCQ ex ex' L L' gh gs n h Ln (c.dcC gh) ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  have o := okQ (kidWide kv).1
  ⟨o.2.1, o.1, fun _ _ _ => lastQ Ln, fun _ l => Ideal.rare _ (fun _ => mt (stepCQ Ln ks)) fun A b => (Ideal.PrC_empty ..).trans_le (stepKidQ _ kv l A b)⟩
#print axioms downCFile
#print axioms stepKidQ
#print axioms cells_end
end Cfg
end CompiledCircuits
