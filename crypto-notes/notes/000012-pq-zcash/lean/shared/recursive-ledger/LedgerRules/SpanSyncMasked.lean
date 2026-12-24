import LedgerRules.SpanMaskedSealSpread
import LedgerRules.SpanSyncSchedule
/-! span_mixS for the syncing node: same test, same named logs (GivesKS), same end. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
open Leaf (Dg d4)
variable {σ τ ρ : Type}
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj TowerProofs.ByteImages.FTwoLanes.Cel Im.chk Im.pre chkAt in
theorem downStampA {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {i : (famA τ ρ adv).ι} {ptr pa cut A Φ} {I : Inst} (tp : Tops (opn i.1) cut) (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (e : (opn i.1).h = pq (I.cv DomainTagNumber.it)) (k : ∀ q ∈ A, stamp (opn i.1) cut ((opn i.1).pre ptr pa) q = true)
    (f : ∀ W : List (ℕ × (ℕ → TowerField.K)), (∀ q, SubA A q → HasTop I (ln fun y => ∃ w, (y.1, w) ∈ W ∧ TowerProofs.ByteImages.FTwoLanes.Cel (opn i.1) y.1 y.2 w) q) → Φ (W.map fun w => (w.1 == 0, w.2))) : Down3 i ptr pa cut A Φ := fun DG r d => by
  have k := fun q m => Bool.and_eq_true_iff.1 (k q m)
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × TLanes.Lv × Bs => GotA i DG z.1 z.2.1 z.2.2 ∧ (opn i.1).claim (fun y => ((famA τ ρ adv).t i).EvBase Bt.RealK z.2.1 y ∨ (opn i.1).EvC Nt.RealB z.2.2 y) z.1)
    (A.flatMap (obs (opn i.1) cut)) fun o m0 => have ⟨q, m, v⟩ := mem_flatMap.1 m0
      have ⟨L, V, z⟩ := d ptr pa o ((chkAt_eq i.2.el.1).trans (all_eq_true.1 (k q m).2 o v) ▸ OP.runs_of_calls _ _ (r o m0)); ⟨(L, V), z⟩
  refine ⟨X, u, fun z m => (g z m).1, fun DH r1 d1 => (d1 _).imp fun L' z => ⟨⟨z.1, z.2.1⟩, fun DK r0 r0' d0 => (d0 _ _).imp fun W s => ⟨s.1, s.2.1, f W (subA_has n e tp fun q v o w => ?_)⟩⟩⟩
  have lo : ∀ y, ((famA τ ρ adv).t i).EvBase Bt.RealK (X.flatMap (·.2.1) ++ L') y → ∃ w, (y.1, w) ∈ W ∧ TowerProofs.ByteImages.FTwoLanes.Cel (opn i.1) y.1 y.2 w := fun y ⟨u, _, m, v⟩ =>
    s.2.2 y (.inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩)
  · obtain ⟨x, t, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w⟩ : o ∈ X.map (·.1))
    refine (g x t).2.mono fun y => Or.rec (fun ⟨l, _, p, r⟩ => lo y ⟨l, _, mem_append_left _ (mem_flatMap.2 ⟨x, t, p⟩), r⟩) fun ⟨l, p, r, j⟩ => ?_
    have m : l ∈ X.flatMap (·.2.2) := mem_flatMap.2 ⟨x, t, p⟩
    obtain ⟨a, _, p, r⟩ := z.2.2 y ⟨l, m, Im.run_of r ▸ OP.runs_of_calls _ _ (r1 l m), j⟩
    exact lo y ⟨a, _, mem_append_right _ p, r⟩
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.chkSeal Im.preX chkX in
theorem downInjA {adv : ByteArray → (ℕ → AdF) × Crt} {i : (famX τ ρ adv).ι} {ptr pa cut A Φ} {I : Inst} (k : ∀ q ∈ A, stampQ (opn i.1) cut ((opn i.1).preX ptr pa) q = true)
    (f : ∀ W : List (Bool × (ℕ → TowerField.K)), (∀ q, SubA A q → HasQ I (fun y A => ∃ w, (true, w) ∈ W ∧ (opn i.1).CelX 0 y w ∧ d4 w 176 = A) (fun y => ∃ w, (false, w) ∈ W ∧ (opn i.1).CelX 1 y w) q) → Φ W) :
    Down2 i ptr pa cut A Φ := fun D r0 d => by
  classical
  obtain ⟨_, _, o⟩ := i.2
  have k0 := k
  replace k : ∀ q ∈ A, (q.1.list true).length ≤ (opn i.1).big * (cut q).length ∧ ∀ e ∈ obsQ (opn i.1) cut q, (chkX i.1 ptr pa e).Runs (TowerProofs.GSeal.prim (· ∈ D)) true := fun q m => by
    obtain ⟨l, u⟩ := TowerProofs.GSeal.ImagePinning.gd_ok ((show OP.run _ _ = true from k q m) ▸ TowerProofs.GSeal.ImagePinning.run_runs TowerProofs.GSeal.ImagePinning.gB _)
    exact ⟨length_map encW ▸ l.1, fun e v => by
      have z := OP.runs_of_calls _ _ (r0 e (mem_flatMap.2 ⟨q, m, v⟩)); rwa [show (chkX i.1 ptr pa e).run TowerProofs.GSeal.ImagePinning.gB = true from (chkX_eq (okX_all o).1.2).trans (Im.run_of (chksSeal_run _ u e v))] at z⟩
  let t := (famX τ ρ adv).t i
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × _ => GotQ i D z ∧ Im.claimX (fun y A => ∃ ln, ((0, y), ln) ∈ tabs z ∧ (t.lf 0).Row Bt.RealK y ln ∧ anc ln = A) (fun y => ∃ ln, ((1, y), ln) ∈ tabs z ∧ (t.lf 1).Row Bt.RealK y ln) z.1)
    (A.flatMap (obsQ (opn i.1) cut)) (forall_mem_flatMap.2 fun q m ⟨_, _, _, _⟩ o => by
      obtain ⟨s, g, W, a, b, z⟩ := d ptr pa _ ((k q m).2 _ o)
      refine ⟨g, ⟨s, W, a, b⟩, ?_⟩
      simp only [Prod.mk.injEq] at a; obtain ⟨rfl, rfl, rfl, -⟩ := a
      have n : s.L.length - s.nt = 2 * s.n := by have := s.len.1; rw [tSeal_k.2] at this; omega
      intro j l y m; dsimp only [tabs] at l m ⊢; rw [n] at l ⊢
      obtain ⟨p, r⟩ := z j l y m
      have v := mem_map_of_mem (f := fun y : Dg × ℕ => ((y.2 % 2, y.1), g y.2)) (mem_zipIdx_iff_getElem?.2 (show (s.L.take (2 * s.n))[(y, j).2]? = some (y, j).1 from (getElem?_take_of_lt l).trans m))
      split
      · next e => rw [e] at p; simp only [e] at v; exact ⟨_, r e, _, v, p, rfl⟩
      · have e : j % 2 = 1 := by omega
        rw [e] at p; simp only [e] at v; exact ⟨_, v, p⟩)
  refine ⟨X, u, fun z m => (g z m).1, fun DK r1 d1 => ?_⟩
  obtain ⟨W, a, b, c⟩ := pick (Q := fun (z : Ty × _) (w : ℕ × _) => w.1 = z.1.1 ∧ DecK (hkX i) DK w.1 w.2 ∧ (opn i.1).CelX w.1 z.1.2 w.2 ∧ (w.1 = 0 → d4 w.2 176 = anc z.2))
    ((X.flatMap tabs).filter fun z => z.1.1 < 2 ∧ (t.lf z.1.1).Row Bt.RealK z.1.2 z.2) fun z m => have ⟨m, u⟩ := mem_filter.1 m; have u := of_decide_eq_true u
      have ⟨w, v⟩ := d1 _ u.1 _ _ ⟨u.2.1, fun j l => r1 _ m j l (u.2.2 j l)⟩; ⟨(_, w), rfl, v⟩
  refine ⟨W, a.trans (length_filter_le ..), fun w m => have ⟨_, v⟩ := b w m; v.2.1, f _ fun q v => (subA_hasQ (I := I) (v := fun y A => ∃ ln, ((0, y), ln) ∈ X.flatMap tabs ∧ (t.lf 0).Row Bt.RealK y ln ∧ anc ln = A)
    (s := fun y => ∃ ln, ((1, y), ln) ∈ X.flatMap tabs ∧ (t.lf 1).Row Bt.RealK y ln) k0 (fun q v => (k q v).1) (fun q v o w0 j l y e => ?_) q v).mono (fun y A ⟨ln, m, r, e⟩ => ?_) fun y ⟨ln, m, r⟩ => ?_⟩
  · obtain ⟨z, w, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w0⟩ : o ∈ X.map (·.1))
    have := (g z w).2 j l y e; split at this <;> simp only [*, ite_true, ite_false]
    exacts [this.imp fun _ => .imp_right (.imp fun _ => .imp_left fun p => mem_flatMap.2 ⟨z, w, p⟩), this.imp fun _ => .imp_left fun p => mem_flatMap.2 ⟨z, w, p⟩]
  · obtain ⟨⟨_, w⟩, u, rfl, -, v, z⟩ := c _ (mem_filter.2 ⟨m, decide_eq_true ⟨two_pos, r⟩⟩); exact ⟨w, mem_map.2 ⟨_, u, rfl⟩, v, (z rfl).trans e⟩
  · obtain ⟨⟨_, w⟩, u, rfl, -, v, -⟩ := c _ (mem_filter.2 ⟨m, decide_eq_true ⟨one_lt_two, r⟩⟩); exact ⟨w, mem_map.2 ⟨_, u, rfl⟩, v⟩
namespace Cfg
open CompiledCircuits.MaskedVerifierText
/-- UnitsS for every statement that a checked stamp covers, whole or within its bounds -/
def UnitsA (c : Cfg) (n : c.ts = 1) (A : List Ask) (Z : Ut) : Prop := let I := c.instQ n c.chid QuadByteHash.p12
  (∀ z ∈ Z, ∃ y, UOkS I c.P c.Hs c.G c.r c.d y z.1 z.2) ∧ ∀ q, SubA A q → HasTop I (fun _ y => ∃ z ∈ Z, UOkS I c.P c.Hs c.G c.r c.d (decW y) z.1 z.2) q
attribute [local irreducible] check checkP baseS0 TowerProofs.ByteImages.sec leafOf DecK checkC in
theorem downTopA {c : Cfg} {n m d} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin A μ g} (kc : c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g = true) (o : c.baseS0 m d a f aL row pin = true) (x : exact (aB m true).ex = true) {W : List (Bool × Asg)}
    (y : ∀ q, SubA A q → HasTop (c.instQ n c.chid QuadByteHash.p12) (fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) q) : c.Down4S m d μ (c.UnitsA n A) W := fun D r k => by
  classical
  choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => kid_know n kc k (decW (Leaf.d4 w 169)) w z
  have e : ∀ w, w ∈ W.filter (fun w => ∃ y, (leafOf (pB m w.1) (cB m w.1) (aB m w.1)).Cell y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  have fl : ∀ w y, (true, w) ∈ W → (leafOf (pB m true) (cB m true) (aB m true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w := fun w y u z => by
    unfold leafOf at z; have t := (cell_bytes x).1 z
    exact ⟨⟨t.one, fun b l => ⟨r w u b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩
  have ok : ∀ w ∈ W, ∀ y, (leafOf (pB m w.1) (cB m w.1) (aB m w.1)).Cell y w.2 → UOkS (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs c.G c.r c.d (decW y) (c.rdS d T w).1 (c.rdS d T w).2 := by
    rintro ⟨_ | _, w⟩ u y z
    · have k := (fitInst n (partS0 o).1 c.chid QuadByteHash.p12).cv ▸ (partS0 o).2
      unfold leafOf at z; have ⟨e, r⟩ := sS_ok (Hs := c.Hs) k ((cell_bytes (Rel.exact (Bool.and_eq_true_iff.1 k).1)).1 z); exact ⟨e, nofun, r⟩
    have z := fl w y u z; obtain ⟨_, u', b, i, f⟩ := (t w ⟨z.1, rfl⟩).2
    show UOkS _ _ _ _ _ _ _ (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows) w) _
    rw [b]; exact ⟨i.trans (congrArg decW z.2), nofun, [], by cases u' <;> exact f, nofun⟩
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => have ⟨u, _, z⟩ := (e _).1 u; (t w ⟨(fl w _ u z).1, rfl⟩).1, forall_mem_map.2 fun w u => have ⟨u, y, z⟩ := (e _).1 u; ⟨_, ok w u y z⟩,
    fun q v => (y q v).mono fun b y ⟨w, u, z⟩ => ⟨_, mem_map_of_mem ((e (b, w)).2 ⟨u, y, z⟩), ok _ u y z⟩⟩
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase TowerProofs.ByteImages.FTwoLanes.Cel DownI DownKU Im.DownU cids setB tie mG mH mK RareX DownC Down3 Down4S UnitsA tagLift HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk HiddenChild.checkAsk check checkP TowerProofs.ByteImages.sec leafOf stamp in
theorem asksA {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {c : Cfg} {m d μ g} {aL : ℕ → AdL τ ρ} {row pin} (o : c.imgSpread m d μ g (adv m).1 (adv m).2 aL row pin = true) : TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ n, ∃ i : (famA τ ρ adv).ι, i.1 = m ∧ c.RareStepsK i ∧
    ∀ ptr pa cut A, Tops (opn m) cut → (∀ q ∈ A, stamp (opn m) cut ((opn m).pre ptr pa) q = true) → Down3 i ptr pa cut A (c.Down4S m d μ (c.UnitsA n A)) := by
  obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨w, w'⟩ := Bool.and_eq_true_iff.1 w
  have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; replace v := (Bool.and_eq_true_iff.1 v).1
  have k : c.checkP (cB m true) (aB m true).ex d.p d.L d.gh d.x = true := by simp only [checkC, Bool.and_eq_true, and_assoc] at u; exact u.1
  have n : c.ts = 1 := by unfold checkP at k; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at k; exact k.1.1.2.1
  have F := fitInst n (okP k) c.chid QuadByteHash.p12; have x := Rel.exact (Bool.and_eq_true_iff.1 (partsP F k).2.1).1
  have g : (c.instQ n c.chid QuadByteHash.p12).cv DomainTagNumber.it ≠ Leaf.Z ∧ (opn m).h = pq ((c.instQ n c.chid QuadByteHash.p12).cv DomainTagNumber.it) := F.cv ▸ tagS0 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 v).1).1)
  obtain ⟨p, y, -⟩ := FinGraded (τ := τ) (ρ := ρ) (adv := adv); obtain ⟨p, ⟨i, rfl⟩, -⟩ := p _ _ _ _ (okGraded_of w w' (Bool.and_eq_true_iff.1 v).2); have z := FinGradedN i w
  have j := u; unfold checkC at j; simp only [Bool.and_eq_true] at j
  have e := fun b => cel_leaf i.1 b ((Bool.forall_bool (p := fun b => exact (aB i.1 b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (partS0 v).2).1, x⟩ b)
  exact ⟨p, n, i, rfl, ⟨fun Q => (y _ Q).imp fun _ => mt fun z => z i le_rfl, z.1, z.2.1, capC fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) j.1.2 ((CompiledPolyTest.omOk_eq _).symm.trans j.2) l A b)⟩,
    fun _ _ _ _ t k => downStampA t g.1 g.2 k fun _ y => downTopA u v x fun q m => (y q m).mono fun b y ⟨w, u, v⟩ => ⟨w, List.mem_map.2 ⟨_, u, by cases b <;> rfl⟩, by rw [← e b]; exact v⟩⟩
attribute [local irreducible] check TowerProofs.ByteImages.sec DecK checkCWide in
theorem downTopQA {c : Cfg} {n : c.ts = 1} {m} {d : AdTop} {A W μ g} {Ψ : Ut → Prop} (kv : c.checkCWide (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g = true) (h : c.ok = true) (ks : (sRS c.P c.r c.d).checkG c.cv c.G (sec m 18) 8192 d.p' d.L' d.gs = true) (f : ∀ Z, c.UnitsA n A Z → Ψ Z)
    (y : ∀ q, SubA A q → HasQ (c.instQ n c.chid QuadByteHash.p12) (fun y A => ∃ w, (true, w) ∈ W ∧ OnFile (sec m 7) y w ∧ d4 w 176 = A) (fun y => ∃ w, (false, w) ∈ W ∧ OnFile (sec m 18) y w) q) : c.Down4S m d μ Ψ W := fun D r k => by
  classical
  choose! T t using downKAll n kv k
  have e : ∀ w, w ∈ W.filter (fun w => ∃ y, OnFile (sec m (if w.1 then 7 else 18)) y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  let I := c.instQ n c.chid QuadByteHash.p12; have F : c.Fit I := fitInst n h c.chid QuadByteHash.p12
  have tv := fun w y (u : (true, w) ∈ W) (z : OnFile (sec m 7) y w) => have ⟨_, z⟩ := z; t w ⟨z.one, fun b l => ⟨r w u b l (z.bk b l).1, (z.bk b l).2⟩, z.rows⟩
  have ov : ∀ w y, (true, w) ∈ W → OnFile (sec m 7) y w → UOkS I c.P c.Hs c.G c.r c.d (I.o.H LedgerRules.ChainCircuits.DomainTagNumber.it [decW (d4 w 169), decW (d4 w 176)]) (c.rdS d T (true, w)).1 (c.rdS d T (true, w)).2 := fun w y u z => by
    obtain ⟨_, u', b, i, f⟩ := (tv w y u z).2.item
    show UOkS _ _ _ _ _ _ _ (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows) w) _
    rw [b]; exact ⟨i, nofun, [], by cases u' <;> exact f, nofun⟩
  have os : ∀ w y, OnFile (sec m 18) y w → UOkS I c.P c.Hs c.G c.r c.d (decW y) (c.rdS d T (false, w)).1 (c.rdS d T (false, w)).2 := fun w y ⟨_, v⟩ =>
    have ⟨e, r⟩ := sS_ok (Hs := c.Hs) (F.cv ▸ ks) v; ⟨e, nofun, r⟩
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => have ⟨u, _, z⟩ := (e _).1 u; (tv w _ u z).1, f _ ⟨forall_mem_map.2 ?_, fun q v => (y q v).hasTop
    (fun y A ⟨w, u, z, a⟩ => ⟨_, mem_map_of_mem ((e (true, w)).2 ⟨u, _, z⟩), ?_⟩) fun y ⟨w, u, z⟩ => ⟨_, mem_map_of_mem ((e (false, w)).2 ⟨u, _, z⟩), os w y z⟩⟩⟩
  · rintro ⟨_ | _, w⟩ u <;> obtain ⟨u, y, z⟩ := (e _).1 u
    exacts [⟨_, os w y z⟩, ⟨_, ov w y u z⟩]
  · have := ov w _ u z; obtain ⟨_, z⟩ := z; rw [z.pub, a] at this; exact this
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.mX mK Down1 LeafDown DownCChild check checkCWide TowerProofs.ByteImages.sec Down2 Down3 Down4S UnitsA RareStepsK HiddenChild.checkAsk imgSpread margins gapped marginsX cellsX Im.disjSeal cids tie setB Im.pre Im.preX topClosed in
theorem gives_A {x : Ln3 σ τ ρ} : ∀ {g}, okKS x g = true → TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB x.2.1.m = x.2.1.pin ∧ ∃ n Dn, GivesKS x n Dn g ∧
    ∀ ptr pa bl A Φ, (∀ q ∈ A, ∃ cp, ckK ptr pa bl cp x.2.1.m g.isSome q = true) → (∀ Z, x.2.1.c.UnitsA n A Z → Φ Z) → Dn ptr pa bl A Φ
  | none, o => have ⟨p, n, i, e, q, k⟩ := asksA (adv := fun _ => x.2.2) (Bool.and_eq_true_iff.1 o).2
    ⟨p, n, _, ⟨i, e, q, rfl⟩, fun _ _ bl _ _ a f => monoS f (k _ _ _ _ (tops_cutT _ bl) fun y m => closed_stamp _ (y.1, bl y.2) (a y m).choose_spec)⟩
  | some ct, o => by
    obtain ⟨_, ⟨c, pin, cap, m, d, μ, g, aL, row⟩, a, f⟩ := x
    obtain ⟨k, o⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).2).2; obtain ⟨kv, -, -, k, -⟩ := partX k
    obtain ⟨u, i, e⟩ := (TowerProofs.ByteImages.FTwoLanes.FinSeal τ ρ fun _ => (f, ct)).1 _ _ _ o; dsimp only at e; subst e; have z := (okX_all o).2.1.2.2
    obtain ⟨h, n, -⟩ := okQ (kidWide kv).1
    have xv := (file_q (kidWide kv).1).2.1
    have xs := exactG k
    refine ⟨u, n, _, ⟨i, rfl, fun Q => rare_mono (fun _ => mt fun k => k i le_rfl) ((FinGSeal (τ := τ) (ρ := ρ) (adv := fun _ => (f, ct)) (opn i.1).mX).1 Q),
      fun _ _ _ r s => TowerProofs.Ideal.cap TowerProofs.BlakeCipher.rho1 (by positivity) fun l => rare_mono (fun _ => mt leafDown) (stepKU (hkX i) tSeal_k.1 z mK_seal r s l),
      capC fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A e => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) (kidWide kv).2.1 (kidWide kv).2.2.1 l A e), rfl⟩,
      fun ptr pa bl A Φ a f => downInjA (I := c.instQ n c.chid QuadByteHash.p12) (fun q v => ?_) fun W p => downTopQA kv h k f fun q v =>
        (p q v).mono (fun _ _ => .imp fun _ e => ⟨e.1, celX_tab 0 two_pos xv e.2.1, e.2.2⟩) fun _ => .imp fun _ e => ⟨e.1, celX_tab 1 one_lt_two xs e.2⟩⟩
    obtain ⟨b, e, k⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 (a q v).choose_spec).2
    rw [stampQ, cutQ, show openTop (bl q.2) = some b from e]; exact k
attribute [local irreducible] UOkS HasTop Hon.Safe OrBreak Cover2 Own WitClean RS Ver in
theorem floorA {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) {ch s} {Z : ℕ → Ut} {As : ℕ → List Ask} (a : NodeS (I := I0 h) (fam h QuadByteHash.p12) (fun t => SubA (As t)) ch s)
    (u : ∀ t < ch.length, (cs t).UnitsA (next_el h t).2.1 (As t) (Z t)) {Fr} (fr : Fr → Fresh ch) : SafeT h Fr ch Z := by
  have a2 := a.lt
  have tr : ∀ x ∈ (range ch.length).flatMap fun t => (Z t).map (t, ·.1), (∀ i l, x.2.1 ≠ .d i l) ∧ ∃ l, RS (I0 h).o ((fam h QuadByteHash.p12).at' x.1) (upH (H0 cs) ((fam h QuadByteHash.p12).h x.1)) (cs x.1).r (cs 0).d 1 x.2.1 x.2.2 = some l ∧
      ∀ y ∈ l, ∃ z ∈ Z x.1, ∃ σ ∈ z.2, (cs x.1).Ver σ y := forall_mem_flatMap.2 fun t m => forall_mem_map.2 fun z v =>
    have ⟨_, k⟩ := (u t (mem_range.1 m)).1 z v; have ⟨_, p, l, q, w⟩ := unitS h k; ⟨p, l, q, fun y n => ⟨z, v, w y n⟩⟩
  have a3 := a2.mono (d := fun t => HasTop (I0 h) fun _ y => ∃ v, (t, v) ∈ ((range ch.length).flatMap fun t => (Z t).map (t, ·.1)) ∧ v.1.item (I0 h).o = decW y) fun t q ⟨e, m⟩ =>
    (((u t e).2 _ m).mono fun _ _ ⟨z, v, k⟩ => ⟨z.1, mem_flatMap.2 ⟨t, mem_range.2 e, mem_map_of_mem v⟩, (unitS h k).1⟩).ops (by
      have e := (next_el h t).2.2.2.2.2; show opsQuadK _ _ _ _ = opsQuadK _ _ _ _; rw [e.2.1, e.1])
  obtain ⟨B, b1, b2, b3⟩ := a3.coverS (r := fun t => (cs t).r) (V := fun t y => ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y) (fun t => (next_el h t).2.2.2.2.2.2.2.1.trans (by decide)) tr
  have w6 : ∀ x ∈ (range ch.length).flatMap fun t => (Z t).map (t, ·.1), ∀ c ∈ cs2 (I := I0 h) (fam h QuadByteHash.p12) x, WfQuad c.1 c.2 := fun x m c q => by
    obtain ⟨-, _, g, -⟩ := tr x m; obtain ⟨_, g⟩ := rs_bare g
    obtain ⟨hr, e, ps, rs, ok, q⟩ := slot_ok ((fam h QuadByteHash.p12).ok x.1) g q
    exact rows_wf (P := upP _ (cs x.1).dial.par) (d := (cs x.1).dial.d) (m := (cs x.1).dial.m) (hr := hr) (x := e) (ps := ps) (rs := rs) ((dials h).each x.1).1 ok c q
  exact ⟨⟨a3.branch, filesQuad (dials h) a3.toO, w6⟩, B, b1, b2, fun B' hon x y z f => (node_break (F := (fam h QuadByteHash.p12).boxed) (dials h).base.1 (LedgerRules.Safe.readsQuad ..)
    (Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, y⟩, Hon.tg (scQuad (dials h)) _ _⟩) (fun x _ => Tg_app.2 ⟨Tg_app.2 ⟨factC_tg _, witC_tg (scQuad (dials h) x.1) _⟩, spTg _⟩) (filesQuad (dials h) a3.toO) w6 a3.toO fun nc =>
    ⟨fr (f (nc.mono fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ q))))), b3 _ _ (fun _ q => mem_append_right _ (mem_append_left _ (mem_append_right _ (x q))))
      (fun _ q => mem_append_right _ (mem_append_left _ (mem_append_left _ q))) nc⟩).imp (·.imp (safe_own (F := (fam h QuadByteHash.p12).boxed) z (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega)))⟩
variable {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {g : TowerProofs.Rows.D → Option Crt}
attribute [local irreducible] NestKS SafeT GivesKS okKS ckK tabOk UnitsA in
/-- End for the node that syncs from compact files, towers and seals, with the spread S file; Ck = any check at least as strict as ckK at some cap -/
theorem span_sync (o : mixOkS b l g = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let R := rw b l; let I := I0 h; let P := (cs 0).P
    ∃ (n : ∀ r, (R r).c.ts = 1) (Dn : ℕ → _), (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (R r).pin)) ∧
    ∀ ptr pa bl L (Ck : ℕ → Ask → Bool), (∀ t q, let r := R (idx l t); Ck t q = true → ∃ cp, ckK ptr pa bl cp r.m (g r.pin).isSome q = true) →
      let End := fun Fr ch (A : List (ℕ × Ask)) => let As := fun r => (A.filter (idx l ·.1 = r)).map (·.2)
        NestKS (fun r => Dn r ptr pa bl (As r)) (fun r => (R r).c.UnitsA (n r) (As r)) (fun Y => SafeT h Fr ch (Y ∘ idx l)) (range (l.length + 1)) fun _ => []
      (∀ Lb ls ch s A, SynS I P (H0 cs) (schC cs) (idx l) L Lb Ck ls ch s A → End (Fresh ch) ch A) ∧
      ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
        ∀ ls ch s A, SynS I P (H0 cs) (schC cs) (idx l) L (laneNet (primL ln v0) I.o q) Ck ls ch s A → ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o P lz ch)
          OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o P q (q.lim BL) Sh lz ch s.2.1 ∧ End True ch A) := by
  obtain ⟨k, a⟩ := Bool.and_eq_true_iff.1 o
  replace a := forall_mem_map.1 (all_eq_true.1 a)
  choose p n Dn q z using fun r => gives_A (a _ (row_mem b l r))
  refine ⟨k, n, Dn, fun r => ⟨p r, q r⟩, fun ptr pa bl L Ck ck => ?_⟩
  intro End
  have e : ∀ Lb ls ch s (A : List (ℕ × Ask)), SynS (I0 (tab_el k)) (cfg b l 0).P (H0 (cfg b l)) (schC (cfg b l)) (idx l) L Lb Ck ls ch s A → LaneRun (I0 (tab_el k)).o (cfg b l 0).P Lb ls ch s.2 ∧ ∀ Fr : Prop, (Fr → Fresh ch) → End Fr ch A := fun Lb ls ch s A u => by
    have y := SynS.node (I := I0 (tab_el k)) (F := fam (tab_el k) QuadByteHash.p12) (fun t t' e => by show schC _ t = schC _ t'; simp only [schC, cfg, e]) u
    refine ⟨y.2.2, fun Fr fr => nestKS (U := fun r => (rw b l r).c.UnitsA (n r) ((A.filter (idx l ·.1 = r)).map (·.2))) (S := (· ∈ range (l.length + 1))) (fun r Φ => z r _ _ _ _ Φ (forall_mem_map.2 fun x m => ?_)) (fun Y v => floorA (Z := Y ∘ idx l) (tab_el k)
      (As := fun t => (A.filter fun x : ℕ × Ask => idx l x.1 = idx l t).map fun x : ℕ × Ask => x.2) y.2.1 (fun t _ => v (idx l t) (mem_range.2 (Nat.lt_succ_of_le countP_le_length))) fr) _ _ fun _ => .inl⟩
    obtain ⟨w, v⟩ := mem_filter.1 m; obtain rfl := of_decide_eq_true v; exact ck _ _ (y.1 x w)
  exact ⟨fun _ _ _ _ _ u => (e _ _ _ _ _ u).2 _ id, fun _ _ _ _ _ _ _ _ u Sh Bx s => have z := e _ _ _ _ _ u
    (span_lane (tab_el k) br_ok (net_run _ _ _ z.1) Sh Bx s).imp fun v => ⟨v.2, z.2 _ fun _ => v.1⟩⟩
#print axioms gives_A
#print axioms span_sync
end Cfg
end CompiledCircuits
