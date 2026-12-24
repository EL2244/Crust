import LedgerRules.GradedTowerSteps
import TowerBytes.GappedCapClass
import LedgerRules.SpreadFill
import LedgerRules.SpreadFloor
/-! imageGraded_know with the S file of the spread quorum: bytes > top or seal > batch > leaves > V's child > ledger on words, policies of any t. -/
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText List
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (d : AdTop) (μ : HiddenVerifierText.Map) (g : Prog × Lay) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : TowerProofs.Rows.D)
def baseS : Bool := (c.headTop m && c.checkS (sec m 17) (sec m 18) d.p' d.L' d.gs d.x') && okBase (opn m) a f aL row pin
def imageS : Bool := c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g && (c.baseS m d a f aL row pin && c.r < 2 ^ 32)
def imageSpread : Bool := (cids (opn m) && (tie m && setB (opn m))) && c.imageS m d μ g a f aL row pin
variable {c} (Ln : Lane W4) (n : c.ts = 1) (h : c.ok = true)
/-- true units X of W, the V ones with the erasure decode of their own runs in D: for all honest holdings and runs no event on words, or a break of TurboSHAKE128 or BLAKE3 -/
def EndT (D : Lg) (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; let N := slot (fitInst n h c.chid QuadByteHash.p12) h
  let M := Fam.const box N (c.ok_P h); let J := c.P.x ch.length + 2
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → c.DecK D (w ∘ μ.c) (tb w)) ∧
    let rd := unit2 c.P (spreadAu c.P.C c.r c.d) d.L' (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (tb w)).rows)
    ∃ B ⊆ liftB I c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → (NC I.o.H (zero I.o) B' → Fresh ch) → hon.Ok c.d M →
      OrBreak QuadByteHash.p12 (lanes c.chid) I.o.H (zero I.o) (hisC ch N) X (fun w => Un.slotC N.sc (.inr (rd w)))
        (OrBreak ByteBridge.hash (b3in c.nt c.chid) I.o.H (zero I.o) (pubC I c.P c.Hs ch true (B' ++ hon.calls c.d M J)) X (fun w => Un.calls N.sc.core (.inr (rd w)) ++ spU I.o c.P c.r c.d (rd w))
          (hon.Safe I.o c.P c.Hs c.d (fun y => ∃ w ∈ X, ∃ σ ∈ sigs d.gs w.2, c.Ver σ y) J ch))
def StepT (D : Lg) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧
  if b then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w else (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st → EndT d μ n h D ch W
def LastT (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := ∀ D, (∀ w, (true, w) ∈ W → ∀ b < (parse (sec m 7)).NB,
  Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → StepT m d μ Ln n h D → EndT d μ n h D ch W
variable {m d μ g a f aL row pin n}
theorem spU_tg {o P r d} (e) : Tg (spU o P r d e) := by
  unfold spU; split; swap; exact Tg_nil
  unfold spC; split; swap; exact Tg_nil
  unfold gamC LedgerRules.Safe.rowC; tg
theorem partS (o : c.baseS m d a f aL row pin = true) : c.ok = true ∧ (sRS c.P c.r c.d).checkG c.cv c.G (aB m false).ex 8192 d.p' d.L' d.gs = true := by
  have := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2; simp only [checkS, Bool.and_eq_true] at this; exact ⟨this.1.1.1.1.1, this.1.2⟩
attribute [local irreducible] tagLift in
theorem tagS {x : Bool} (g : (x && c.cv DomainTagNumber.it != Leaf.Z) = true ∧ decide (tagLift m = pq (c.cv DomainTagNumber.it)) = true) : c.cv DomainTagNumber.it ≠ Leaf.Z ∧ (opn m).h = pq (c.cv DomainTagNumber.it) :=
  ⟨bne_iff_ne.1 (Bool.and_eq_true_iff.1 g.1).2, of_decide_eq_true g.2⟩
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase TowerProofs.ByteImages.FTwoLanes.Cel StepG StepHN StepKN ChainN DownI DownKU Im.DownU tagLift cids setB tie mG mH mK in
theorem steps0 (o : c.baseS m d a f aL row pin = true) {I : Inst} (F : c.Fit I) {Φ} (x : exact (aB m true).ex = true)
    (k : ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st → Φ ch W) {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (famA τ ρ adv).ι) (z : i.1 = m) :
    (∀ D, DownI i D → StepG I c.P c.Hs Ln i D) ∧ ∀ D, DownKU i D → StepKN I c.P c.Hs Ln i Φ D := by
  have g := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).1
  have g : I.cv DomainTagNumber.it ≠ Leaf.Z ∧ (opn m).h = pq (I.cv DomainTagNumber.it) := F.cv ▸ tagS g
  have e := fun b => cel_leaf m b ((Bool.forall_bool (p := fun b => exact (aB m b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (partS o).2).1, x⟩ b)
  subst z; exact ⟨fun _ => stepGSlice g.1 g.2, fun _ => stepKN fun _ ch st y => k ch st _ (NodeTop.mono (fun _ => HasTop.mono fun b y ⟨w, u, v⟩ => ⟨w, List.mem_map.2 ⟨_, u, by cases b <;> rfl⟩, by rw [← e b]; exact v⟩) y)⟩
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase TowerProofs.ByteImages.FTwoLanes.Cel StepG StepHN StepKN ChainN DownI DownKU Im.DownU tagLift cids setB tie mG mH mK in
theorem stepsS (w : (cids (opn m) && (tie m && setB (opn m))) = true) (o : c.baseS m d a f aL row pin = true) {I : Inst} (F : c.Fit I) {Φ} (x : exact (aB m true).ex = true)
    (k : ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st → Φ ch W) :
    (TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ okGraded (opn m) a f aL row pin = true) ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.StepsX I Ln i Φ := by
  have g := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).1
  have g : I.cv DomainTagNumber.it ≠ Leaf.Z ∧ (opn m).h = pq (I.cv DomainTagNumber.it) := F.cv ▸ tagS g
  have e := fun b => cel_leaf m b ((Bool.forall_bool (p := fun b => exact (aB m b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (partS o).2).1, x⟩ b)
  obtain ⟨w, w'⟩ := Bool.and_eq_true_iff.1 w; have z := okGraded_of w w' (Bool.and_eq_true_iff.1 o).2
  obtain ⟨u, y, -⟩ := FinGraded (τ := τ) (ρ := ρ) (adv := fun _ => (a, f)); obtain ⟨p, ⟨i, rfl⟩, -⟩ := u _ _ _ _ z; have s := FinGradedN i w
  have k : ∀ D, DownKU i D → StepKN I c.P c.Hs Ln i Φ D := fun _ => stepKN fun _ ch st y => k ch st _ (NodeTop.mono (fun _ => HasTop.mono fun b y ⟨w, u, v⟩ => ⟨w, List.mem_map.2 ⟨_, u, by cases b <;> rfl⟩, by rw [← e b]; exact v⟩) y)
  have j := fun D (z : DownM τ ρ _ (mG (opn i.1)) D) => stepGSlice (P := c.P) (Hs := c.Hs) (Ln := Ln) g.1 g.2 (z i le_rfl)
  exact ⟨⟨p, z⟩, i, rfl, fun Q => (y _ Q).imp fun D => mt (j D), s.1.imp fun _ => stepHN, fun _ _ ω a b => (s.2.1 _ _ ω a b).imp fun D => mt (k D), fun T => (s.2.2.1 T).imp j (fun _ => stepHN) k, chainN⟩
attribute [local irreducible] check checkP baseS sec StepsX okGraded leafOf DecK
theorem stepS (o : c.baseS m d a f aL row pin = true) (rl : c.r < 2 ^ 32) (u : c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g = true) {D} (k : AllK c.chid D) : StepT m d μ Ln n (partS o).1 D := fun ch st W y => by
  classical
  have h := (partS o).1; have F := fitInst n h c.chid QuadByteHash.p12
  choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => kid_know n u k (decW (Leaf.d4 w 169)) w z
  have e : ∀ w, w ∈ W.filter (fun w => w.1 = true → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) (Leaf.d4 w.2 169) w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  obtain ⟨B, b1, b2, b3⟩ := (y.mono fun _ => .mono (b := fun b y => ∃ w, (b, w) ∈ X ∧ if b then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w else (leafOf (pB m b) (cB m b) (aB m b)).Cell y w)
    fun b y ⟨w, u, v⟩ => ⟨w, (e _).2 ⟨u, by rintro rfl; exact ⟨v.1, rfl⟩⟩, v⟩).led (c.ok_P h) (slot F h)
  have z := b3 B (List.Subset.refl _)
  obtain ⟨Y, s, ok, q⟩ := floorS (G := c.G) (d := c.d) (W := X) (sg := (sigs d.gs ·.2)) (Vr := fun w y => ∃ σ ∈ sigs d.gs w.2, c.Ver σ y)
    (rd := unit2 c.P (spreadAu c.P.C c.r c.d) d.L' (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows))
    (E := fun w y => if w.1 then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w.2 else (leafOf (pB m w.1) (cB m w.1) (aB m w.1)).Cell y w.2)
    (c.ok_P h) (slot F h) rl (fun _ _ => ver) (by
      rintro ⟨_ | _, w⟩ - y u
      · have k := F.cv ▸ (partS o).2
        unfold leafOf at u
        have ⟨e, r⟩ := sS_ok (Hs := c.Hs) k ((cell_bytes (Rel.exact (Bool.and_eq_true_iff.1 k).1)).1 u); exact ⟨e, nofun, r⟩
      · obtain ⟨_, u', b, i, f⟩ := (t w ⟨u.1, rfl⟩).2
        show UOkS _ _ _ _ _ _ _ (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows) w) _
        rw [b]; exact ⟨i.trans (congrArg decW u.2), nofun, [], by cases u' <;> exact f, nofun⟩) (z.mono fun b y ⟨w, u⟩ => ⟨(b, w), u⟩)
  refine ⟨T, Y, fun w u => ((e w).1 (s u)).1, fun w u => (t w (((e _).1 (s u)).2 rfl)).1, B, b1, b2, fun B' hon sb tg fr ho => ?_⟩
  have o := h; simp only [Cfg.ok, Bool.and_eq_true, decide_eq_true_eq] at o; replace o := o.1.2.2.1.1.2.2 n
  refine ((q _ (fun _ q => mem_append_left _ (sb q)) fun n => fr (n.mono (subset_append_left ..))).imp fun r => (r.imp fun w =>
    Hon.safe ho (Hon.words ho (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega) w)).b3
      (fun _ _ u => opsQuad_other _ _ _ _ (by unfold ledgerTag at u; omega) _)
      (Tg_app.2 ⟨Tg_app.2 ⟨clear_tg (fun _ _ => Tg_nil) _, stmtC_tg _ _ _⟩, Tg_app.2 ⟨tg, Hon.tg (fun _ => slot_tg F h) _ hon⟩⟩)
      fun _ _ => Tg_app.2 ⟨Un.tg (slot_tg F h) _, spU_tg _⟩).enc (fun a => WfQuad a.1 a.2) (fun ⟨_, _⟩ w => ?_) (fun _ _ x y q => ?_) ?_ fun w u => ?_
  · rw [lanes_eq w]; cases w <;> simp [instQ, opsQuadK]
  · rw [lanes_eq x, lanes_eq y] at q; exact have := lanesQuad_inj _ x y q; Prod.ext this.1 this.2
  · rw [show (slot (fitInst n h c.chid QuadByteHash.p12) h).fileC = _ from (hist_eq F h).2.2]; simp only [o.1, ite_false]
    have p := (NodeO.split (F := .const box (slot F h) (c.ok_P h)) z.1).1.spec (Fam.sch_ok _) c.P c.Hs
    refine fun a m => calls_wf _ _ c.chid QuadByteHash.p12 (cv := true) (d := 0) (hr := .z) (ports := []) (rs := []) (c.ok_P h) ?_ rfl a (mem_append_left _ m)
    refine Nat.div_le_of_le_mul (le_trans ?_ ((Nat.pow_le_pow_right (by omega) o.2).trans_eq (Nat.pow_add ..)))
    have a : _ < 2 ^ c.P.dH := p.n ▸ p.room; exact (Nat.sub_le ..).trans ((Nat.sub_le ..).trans a.le)
  · obtain ⟨_, -, -, _, r, -⟩ := ok w u
    generalize unit2 _ _ _ _ w = e at r
    obtain ⟨_ | _ | _, _ | _ | _⟩ := e
    rotate_left; iterate 8 exact fun _ m => absurd m not_mem_nil
    refine slot_dom (F := F) (h := h) (dom := fun a => WfQuad a.1 a.2) (fun _ _ _ r => ?_) (.v _, .v _ _) (Option.isSome_of_eq_some r)
    rw [if_neg o.1]; rw [show c.Hs = _ from if_neg o.1] at r
    obtain ⟨_, -, r⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 r).choose_spec
    simp only [Option.ite_none_right_eq_some, V, hQuad, chkQuad, ok_app, Bool.and_eq_true] at r
    exact fun a m => calls_wf _ _ c.chid QuadByteHash.p12 (two := false) (files := fun _ => []) (c.ok_P h) (Nat.zero_le _) r.1.2.2.2 a m
attribute [local irreducible] EndT
attribute [local irreducible] HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk HiddenChild.checkAsk cids tie setB in
theorem imageSpread_end (o : c.imageSpread m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), let I := c.instQ n c.chid QuadByteHash.p12; let Φ := LastT m d μ Ln n h; let E := (¬ StepT m d μ Ln n h ·)
    ((TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ okGraded (opn m) a f aL row pin = true) ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.StepsX I Ln i Φ) ∧
    (∀ Q : ℕ, TowerProofs.ChildLayoutSteps.bun.ideal.Rare E ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ eC) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ T, QC T E (1 / 2 ^ eC) := by
  obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o
  have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have ⟨v, rl⟩ := Bool.and_eq_true_iff.1 v
  have k : c.checkP (cB m true) (aB m true).ex d.p d.L d.gh d.x = true := by simp only [checkC, Bool.and_eq_true, and_assoc] at u; exact u.1
  have n : c.ts = 1 := by unfold checkP at k; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at k; exact k.1.1.2.1
  have x := Rel.exact (Bool.and_eq_true_iff.1 (partsP (fitInst n (okP k) c.chid QuadByteHash.p12) k).2.1).1
  have j := u; unfold checkC at j; simp only [Bool.and_eq_true] at j; have y := (CompiledPolyTest.omOk_eq _).symm.trans j.2; have t := fun D => stepS (n := n) (D := D) Ln v (of_decide_eq_true rl) u
  exact ⟨n, (partS v).1, stepsS Ln w v (fitInst n (partS v).1 _ _) x fun ch st W y D r s => s ch st W (y.mono fun _ => .mono (by
      rintro (_ | _) y ⟨w, e, z⟩; exact ⟨w, e, z⟩
      unfold leafOf at z; have t := (cell_bytes x).1 z
      exact ⟨w, e, ⟨t.one, fun b l => ⟨r w e b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩)),
    capC fun _ l => TowerProofs.Ideal.rare _ (fun D => mt (t D)) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) j.1.2 y l A b), fun T => (HiddenChild.know_q (pk := c.chid) j.1.2 y T).imp fun D => mt (t D)⟩
attribute [local irreducible] HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk HiddenChild.checkAsk cids tie setB opn Im.gs Im.tLanes pinF TowerProofs.ByteImages.FTwoLanes.Cel StepG StepHN StepKN DownI DownKU Im.DownU tagLift in
theorem imageSpread_down (o : c.imageSpread m d μ g a f aL row pin = true) (n : c.ts = 1) (h : c.ok = true) {adv} (i : (famA τ ρ adv).ι) (z : i.1 = m) : c.Downs (σ := σ) (c.instQ n c.chid QuadByteHash.p12) Ln i (LastT m d μ Ln n h) (StepT m d μ Ln n h) := by
  obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have ⟨v, rl⟩ := Bool.and_eq_true_iff.1 v
  have k : c.checkP (cB m true) (aB m true).ex d.p d.L d.gh d.x = true := by simp only [checkC, Bool.and_eq_true, and_assoc] at u; exact u.1
  have _ : c.ts = 1 := by unfold checkP at k; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at k; exact k.1.1.2.1
  have x := Rel.exact (Bool.and_eq_true_iff.1 (partsP (fitInst n (okP k) c.chid QuadByteHash.p12) k).2.1).1
  have j := u; unfold checkC at j; simp only [Bool.and_eq_true] at j; have y := (CompiledPolyTest.omOk_eq _).symm.trans j.2; have t := fun D => stepS (n := n) (D := D) Ln v (of_decide_eq_true rl) u
  have s := steps0 Ln v (fitInst n h c.chid QuadByteHash.p12) x (Φ := LastT m d μ Ln n h) (fun ch st W y D r s => s ch st W (y.mono fun _ => .mono (by
      rintro (_ | _) y ⟨w, e, z⟩; exact ⟨w, e, z⟩
      unfold leafOf at z; have t := (cell_bytes x).1 z
      exact ⟨w, e, ⟨t.one, fun b l => ⟨r w e b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩))) i z
  exact ⟨z ▸ (Bool.and_eq_true_iff.1 w).1, s.1, fun _ => stepHN, s.2, t, j.1.2, y⟩
variable (c m d μ g a f aL row pin) in
def relSpread : Bool := (margins (opn m) && gapped (opn m)) && c.imageSpread m d μ g a f aL row pin
#print axioms imageSpread_end
#print axioms imageSpread_down
end CompiledCircuits.Cfg
