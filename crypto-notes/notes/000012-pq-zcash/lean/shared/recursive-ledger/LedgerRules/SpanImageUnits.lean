import LedgerRules.GradedTowerEnd
/-! One image, no chain: stamps that pass on the image => true units, decoded from four logs, behind every cell. The good events are the image's own (DownI, DownU, DownKU) and the child's. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (famA τ ρ adv).ι) (ptr : TowerProofs.ReferenceVerifier.Tm → ℕ) (pa : Array TowerProofs.Q → ℕ) (cut : CutTop) (A : List Ask) (Φ : List (Bool × (ℕ → TowerField.K)) → Prop)
/-- ChainTop for a list A of stamps: each log holds the calls that check what was accepted or decoded, and is good; then assignments decoded from the last log give Φ -/
def Down3 : Prop := let J := opn i.1; let t := (famA τ ρ adv).t i; let lf := A.flatMap (lfs cut)
  ∀ DG, (∀ e ∈ A.flatMap (obs J cut), ∀ c ∈ (chkAt i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → DownI i DG →
  ∃ X : List (Ob × TLanes.Lv × Bs), X.map (·.1) = A.flatMap (obs J cut) ∧ (∀ x ∈ X, GotA i DG x.1 x.2.1 x.2.2) ∧ let V := X.flatMap (·.2.2)
  ∀ DH, (∀ v ∈ V, ∀ c ∈ (J.cli v.1 v.2).calls TowerProofs.Rows.E, nH (TowerProofs.BlakeCipher.prim t.π (· ∈ DH)) c) → J.DownU t DH → ∃ L', GotH i DH V L' ∧ let L := X.flatMap (·.2.1) ++ L'
  ∀ DK, (∀ b ∈ lf, ∀ c ∈ (J.leaf b).calls TowerProofs.KeccakPerm.kL, TowerProofs.KeccakPrograms.ByteWires.onL (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK))) c) →
    (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 c)) → DownKU i DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) DK w.1 w.2) ∧ Φ (W.map fun w => (w.1 == 0, w.2))
variable {i ptr pa cut A Φ} {I : Inst}
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj Cel Im.chk Im.pre chkAt in
theorem downStamp (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (e : (opn i.1).h = pq (I.cv DomainTagNumber.it)) (k : ∀ q ∈ A, stamp (opn i.1) cut ((opn i.1).pre ptr pa) q = true)
    (f : ∀ W : List (ℕ × (ℕ → TowerField.K)), (∀ q ∈ A, HasTop I (ln fun y => ∃ w, (y.1, w) ∈ W ∧ Cel (opn i.1) y.1 y.2 w) q.1) → Φ (W.map fun w => (w.1 == 0, w.2))) : Down3 i ptr pa cut A Φ := fun DG r d => by
  have k := fun q m => Bool.and_eq_true_iff.1 (k q m)
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × TLanes.Lv × Bs => GotA i DG z.1 z.2.1 z.2.2 ∧ (opn i.1).claim (fun y => ((famA τ ρ adv).t i).EvBase Bt.RealK z.2.1 y ∨ (opn i.1).EvC Nt.RealB z.2.2 y) z.1)
    (A.flatMap (obs (opn i.1) cut)) fun o m0 => have ⟨q, m, v⟩ := mem_flatMap.1 m0
      have ⟨L, V, z⟩ := d ptr pa o ((chkAt_eq i.2.el.1).trans (all_eq_true.1 (k q m).2 o v) ▸ OP.runs_of_calls _ _ (r o m0)); ⟨(L, V), z⟩
  refine ⟨X, u, fun z m => (g z m).1, fun DH r1 d1 => (d1 _).imp fun L' z => ⟨⟨z.1, z.2.1⟩, fun DK r0 r0' d0 => (d0 _ _).imp fun W s => ⟨s.1, s.2.1, f W fun q v => ?_⟩⟩⟩
  have b := Bool.and_eq_true_iff.1 (k q v).1
  have lo : ∀ y, ((famA τ ρ adv).t i).EvBase Bt.RealK (X.flatMap (·.2.1) ++ L') y → ∃ w, (y.1, w) ∈ W ∧ Cel (opn i.1) y.1 y.2 w := fun y ⟨u, _, m, v⟩ =>
    s.2.2 y (.inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩)
  refine hasTop n e (of_decide_eq_true b.1) (fun x w => have m := mem_flatMap.2 ⟨q, v, w⟩; s.2.2 _ (.inl ⟨x, m, ?_, all_eq_true.1 b.2 x w ▸ OP.runs_of_calls _ _ (r0 x m), rfl⟩)) fun o w => ?_
  · unfold lfs at w; generalize cut q = z at w; cases z; swap; cases w
    obtain ⟨_, -, rfl⟩ := mem_map.1 w; exact Nat.mod_lt _ (by decide)
  · obtain ⟨x, t, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w⟩ : o ∈ X.map (·.1))
    refine (g x t).2.mono fun y => Or.rec (fun ⟨l, _, p, r⟩ => lo y ⟨l, _, mem_append_left _ (mem_flatMap.2 ⟨x, t, p⟩), r⟩) fun ⟨l, p, r, j⟩ => ?_
    have m : l ∈ X.flatMap (·.2.2) := mem_flatMap.2 ⟨x, t, p⟩
    obtain ⟨a, _, p, r⟩ := z.2.2 y ⟨l, m, Im.run_of r ▸ OP.runs_of_calls _ _ (r1 l m), j⟩
    exact lo y ⟨a, _, mem_append_right _ p, r⟩
namespace Cfg
open CompiledCircuits.MaskedVerifierText
variable (c : Cfg) (n : c.ts = 1)
/-- a unit and the signatures beside it -/
abbrev Us := List (Un W4 × List Asg)
/-- the units Z are true under c, and each cell of each stamp has its S item, and its V item at the stamp's anchor or at one of the table, among them -/
def Units (A : List Ask) (Z : Us) : Prop := let I := c.instQ n c.chid QuadByteHash.p12
  (∀ z ∈ Z, ∃ y, UOk I c.P c.Hs c.Au c.G true y z.1 z.2) ∧ ∀ q ∈ A, HasTop I (fun _ y => ∃ z ∈ Z, UOk I c.P c.Hs c.Au c.G true (decW y) z.1 z.2) q.1
/-- how assignments are read, given the child's tables -/
def rd (d : AdTop) (tb : Asg → ℕ → ℕ → UInt64) (w : Bool × Asg) : Un W4 × List Asg :=
  (.inr (unit2 c.P c.Au d.L' (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (tb w)).rows) w), sigs d.gs w.2)
/-- the fourth link: D holds the true calls of W on the child's slice and is good; then some of W, with tables decoded from D, give Ψ -/
def Down4 (m : ByteArray) (d : AdTop) (Ψ : Us → Prop) (W : List (Bool × Asg)) : Prop := ∀ D, (∀ w, (true, w) ∈ W → ∀ b < (parse (sec m 7)).NB,
  Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → DownC (sec m 7) d.L d.gh D n →
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → c.DecC D (ev w (d.gh.2.var 247)) (tb w)) ∧ Ψ (X.map (c.rd d tb))
variable {c n} {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin}
attribute [local irreducible] check checkP baseTop sec leafOf DecC in
theorem downTop (o : c.baseTop m d a f aL row pin = true) (x : exact (aB m true).ex = true) {W : List (Bool × Asg)}
    (y : ∀ q ∈ A, HasTop (c.instQ n c.chid QuadByteHash.p12) (fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) q.1) : c.Down4 n m d (c.Units n A) W := fun D r k => by
  classical
  choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => k (decW (Leaf.d4 w 169)) w z
  have e : ∀ w, w ∈ W.filter (fun w => ∃ y, (leafOf (pB m w.1) (cB m w.1) (aB m w.1)).Cell y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  have fl : ∀ w y, (true, w) ∈ W → (leafOf (pB m true) (cB m true) (aB m true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w := fun w y u z => by
    unfold leafOf at z; have t := (cell_bytes x).1 z
    exact ⟨⟨t.one, fun b l => ⟨r w u b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩
  have ok : ∀ w ∈ W, ∀ y, (leafOf (pB m w.1) (cB m w.1) (aB m w.1)).Cell y w.2 → UOk (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs c.Au c.G true (decW y) (c.rd d T w).1 (c.rd d T w).2 := fun w u y z =>
    unit2_ok (v := pB m) (c := cB m) (a := aB m) (c.ok_P (okTop o)) c.au_nat (parts (fitInst n (okTop o) _ _) (laneS o)).2.2.1 z fun b => by
      obtain ⟨_, w⟩ := w; cases b; have z := fl w y u z; exact z.2 ▸ (t w ⟨z.1, rfl⟩).2.2
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => have ⟨u, _, z⟩ := (e _).1 u; (t w ⟨(fl w _ u z).1, rfl⟩).1, forall_mem_map.2 fun w u => have ⟨u, y, z⟩ := (e _).1 u; ⟨_, ok w u y z⟩,
    fun q v => (y q v).mono fun b y ⟨w, u, z⟩ => ⟨_, mem_map_of_mem ((e (b, w)).2 ⟨u, y, z⟩), ok _ u y z⟩⟩
variable (c n) in
/-- the four steps of one image, each rare with its one primitive ideal, at the image's margins -/
def RareSteps (i : (famA τ ρ adv).ι) (d : AdTop) : Prop := let t := (famA τ ρ adv).t i
  (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ DownI i ·) ∅ Q (Q * (1 / 2 ^ (128 + mG (opn i.1))) + Q ^ 2 / 2 ^ 257)) ∧ RareX (hkA i) (mH (opn i.1)) ((opn i.1).DownU t) ∧
  (∀ D0 Q, ∀ ω ∈ (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ TowerProofs.FamilyFormats.Wf t.κ2 e.1) →
    (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).Rare (¬ DownKU i ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK (opn i.1))) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
  ∀ Q : ℕ, TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ DownC (sec i.1 7) d.L d.gh · n) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ eC) + 1 / 2 * Q ^ 2 / 2 ^ 256))
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase Cel DownI DownKU Im.DownU cids setB tie mG mH mK RareX DownC Down3 Down4 Units check checkP checkC sec leafOf stamp in
theorem image_asks (o : c.imageGraded m d μ g (adv m).1 (adv m).2 aL row pin = true) : TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ adv).ι, i.1 = m ∧ c.RareSteps n i d ∧
    ∀ ptr pa cut A, (∀ q ∈ A, stamp (opn m) cut ((opn m).pre ptr pa) q = true) → Down3 i ptr pa cut A (c.Down4 n m d (c.Units n A)) := by
  obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨w, w'⟩ := Bool.and_eq_true_iff.1 w
  have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have ⟨_, x⟩ := partsCheck o; have F := fitInst n (okTop v) c.chid QuadByteHash.p12
  have g := tagLift_it F v; obtain ⟨p, y, -⟩ := FinGraded (τ := τ) (ρ := ρ) (adv := adv); obtain ⟨p, ⟨i, rfl⟩, -⟩ := p _ _ _ _ (okGraded_of w w' (Bool.and_eq_true_iff.1 v).2); have z := FinGradedN i w
  have e := fun b => cel_leaf i.1 b ((Bool.forall_bool (p := fun b => exact (aB i.1 b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (parts F (laneS v)).2.2.1).1, x⟩ b)
  exact ⟨p, i, rfl, ⟨fun Q => (y _ Q).imp fun _ => mt fun z => z i le_rfl, z.1, z.2.1, capC fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (stepKid n u mca l A b)⟩,
    fun _ _ _ _ k => downStamp g.1 g.2 k fun _ y => downTop v x fun q m => (y q m).mono fun b y ⟨w, u, v⟩ => ⟨w, List.mem_map.2 ⟨_, u, by cases b <;> rfl⟩, by rw [← e b]; exact v⟩⟩
#print axioms image_asks
end Cfg
end CompiledCircuits
