import LedgerRules.ByteEndStatements
import LedgerRules.TwoLaneStamp
/-! One image, two lanes, lifting top: one digest binds both circuits, their expanded forms and leaf programs, batch, seals and tops. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
/-- Untrusted: op lists and layouts of the V circuit file (gh: its child's verifier) and of the S circuit file -/
structure AdTop where
  (p p' : Prog)
  (L L' : Lay)
  gh : Prog × Lay
  gs : List (Prog × Lay)
  (x x' : Adv)
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (d : AdTop)
/-- net, branch (also in both circuit ids), ids, the tag of the lift; a top holds a full table (if lgE < 15) -/
def headTop : Bool := [8, 9, 23, 87, 56, 120].map (hw m) = [c.net, c.branch, 8, 10, 1, 1] && c.lgE < hw m 14 && c.cv DomainTagNumber.it != Leaf.Z && tagLift m = pq (c.cv DomainTagNumber.it)
variable (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : TowerProofs.Rows.D)
/-- all of the test but the V circuit file -/
def baseTop : Bool := (c.headTop m && c.check .s (sec m 17) (sec m 18) d.p' d.L' d.gs d.x') && okBase (opn m) a f aL row pin
/-- The test of the image m; c and the digest are its parameters, all else is advice -/
def imageTop : Bool := (if c.ts = 1 then c.checkP (sec m 6) (sec m 7) d.p d.L d.gh d.x else c.check .v (sec m 6) (sec m 7) d.p d.L [] d.x) && c.baseTop m d a f aL row pin
/-- leaf program, circuit file, shape and expanded circuit of a lane (true = V) -/
def pB (b : Bool) : ByteArray := sec m (if b then 16 else 15)
def cB (b : Bool) : ByteArray := sec m (if b then 6 else 17)
def aB (b : Bool) : AdF := ⟨shpLane m (if b then 0 else 1), sec m (if b then 7 else 18), 0, 0, 0, [], fun _ _ => 0, id, id, 0, 0⟩
attribute [local irreducible] nlOf TowerProofs.KeccakPrograms.ByteWires.cid TowerProofs.KeccakPrograms.ByteWires.parse shpLane sec parse in
theorem cel_leaf : ∀ b, exact (aB m b).ex = true → Cel (opn m) (if b then 0 else 1) = (leafOf (pB m b) (cB m b) (aB m b)).Cell
  | true, h | false, h => cell_eq rfl rfl rfl rfl (nlOf_fits h _).2.1
variable (I : Inst) (Ln : Lane W4) {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (famA τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × Asg) → Prop)
/-- three steps, each with its one primitive ideal (Rare: at every moment of any run of Q calls, set-up calls D0 given for H and K), and the chain of them -/
def Steps : Prop := let t := (famA τ ρ adv).t i
  (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ StepG I c.P c.Hs Ln i ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧
  (∀ D0 Q, (∀ e ∈ D0, ¬ TowerProofs.BlakeCipher.IsG e.1.ct ∧ ¬ TowerProofs.BlakeCipher.Zero t.π e) → ¬ (TowerProofs.BlakeCipher.sig t.π).Col (· ∈ D0) → D0.card + Q ≤ 2 ^ 130 →
    (TowerProofs.BlakeCipher.ideal t.π (TL.hJ (hkA i))).Rare (¬ StepH I c.P c.Hs Ln i ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
  (∀ D0 Q, ∀ ω ∈ (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ TowerProofs.FamilyFormats.Wf t.κ2 e.1) → D0.card + Q ≤ 2 ^ 130 →
    (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).Rare (¬ StepK I c.P c.Hs Ln i Φ ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
  ChainTop I c.P c.Hs Ln i Φ
variable {c m I Φ i} (F : c.Fit I) {β : Type} (G2 : β → W4) (enc : Call W4 → β)
/-- units of W, read by uv and L', witness the chain (EndB); with policy rows, none of the events on words holds (EndW). Both ask Fresh of the lane.
    B = native calls of the lifts; a collision may lie anywhere in liftB -/
def EndTop (h : c.ok = true) (uv : Asg → Fact W4 × Wit W4) (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop :=
  ∃ B ⊆ liftB I c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ let un := .inr ∘ unit2 c.P c.Au d.L' uv
    EndB F h ch true un (sigs d.gs ·.2) B W G2 enc ∧ (c.r ≠ 0 → EndW F h ch true un (sigs d.gs ·.2) B W G2 enc)
variable {d G2 enc a f aL row pin}
section
variable (o : c.baseTop m d a f aL row pin = true)
include o
theorem laneS : c.check .s (cB m false) (aB m false).ex d.p' d.L' d.gs d.x' = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2
theorem okTop : c.ok = true := by have := laneS o; simp only [check, Bool.and_eq_true] at this; exact this.1.1.1.1
include F
attribute [local irreducible] tagLift in
theorem tagLift_it : I.cv DomainTagNumber.it ≠ Leaf.Z ∧ (opn m).h = pq (I.cv DomainTagNumber.it) :=
  have g := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).1
  F.cv ▸ ⟨bne_iff_ne.1 (Bool.and_eq_true_iff.1 g.1).2, of_decide_eq_true g.2⟩
section
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase Cel StepG StepH StepK ChainTop DownAA DownKA Im.DownC
variable (x : exact (aB m true).ex = true) (k : ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st → Φ ch W)
include x k
/-- k = the floor: assignments in clear -/
theorem downKFloor (z : i.1 = m) {D} : DownKA i D → StepK I c.P c.Hs Ln i Φ D := by
  have e := fun b => cel_leaf m b ((Bool.forall_bool (p := fun b => exact (aB m b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (parts F (laneS o)).2.2.1).1, x⟩ b)
  subst z; exact stepK fun _ ch st y => k ch st _ (NodeTop.mono (fun _ => HasTop.mono fun b y ⟨w, u, v⟩ => ⟨w, List.mem_map.2 ⟨_, u, by cases b <;> rfl⟩, by rw [← e b]; exact v⟩) y)
theorem steps : TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.Steps I Ln i Φ := by
  have g := tagLift_it F o; obtain ⟨u, v, -, z⟩ := FinA (τ := τ) (ρ := ρ) (adv := fun _ => (a, f)); obtain ⟨u, i, rfl⟩ := u _ _ _ _ (Bool.and_eq_true_iff.1 o).2
  exact ⟨u, i, rfl, fun Q => rare_mono (fun _ => mt (stepG g.1 g.2)) (v Q), fun _ _ a b q => rare_mono (fun _ => mt stepH) ((z i).1 _ _ a b q),
    fun _ _ ω a b q => rare_mono (fun _ => mt (downKFloor Ln F o x k rfl)) ((z i).2.1 _ _ ω a b q), chainTop⟩
end
/-- the floor with lifts, for any evidence E that makes true units -/
theorem floorLift {W : List (Bool × Asg)} {ch st uv} {E : Bool → Leaf.Dg → Asg → Prop} (y : NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧ E b y w) ch st)
    (k : ∀ w ∈ W, ∀ y, E w.1 (encW y) w.2 → UOk I c.P c.Hs c.Au c.G true y (.inr (unit2 c.P c.Au d.L' uv w)) (sigs d.gs w.2))
    (t : ∀ {un sg B}, End F ch (okTop o) true un sg B W → NodeO I.o c.P c.Hs (fun _ => (c.P, c.Hs)) Ln ch st → EndB F (okTop o) ch true un sg B W G2 enc) : EndTop d F G2 enc (okTop o) uv ch W := by
  obtain ⟨B, b1, b2, b3⟩ := y.led (c.ok_P (okTop o)) (slot F (okTop o)); have z := b3 B (List.Subset.refl _)
  have := t (CompiledCircuits.floorT (E := fun w y => E w.1 y w.2) _ _ (gives (okTop o)) k (z.mono fun b y ⟨w, u⟩ => ⟨(b, w), u⟩)) z.1
  exact ⟨B, b1, b2, this, fun n => EndB.words F n this⟩
theorem Reads.ok {W uv} (r : c.Reads I (pB m) (cB m) (aB m) W uv) : ∀ w ∈ W, ∀ y, (leafOf (pB m w.1) (cB m w.1) (aB m w.1)).Cell (encW y) w.2 →
    UOk I c.P c.Hs c.Au c.G true y (.inr (unit2 c.P c.Au d.L' uv w)) (sigs d.gs w.2) := fun w u y t =>
  unit2_ok (c.ok_P (okTop o)) c.au_nat (parts F (laneS o)).2.2.1 t fun b => by obtain ⟨_, w⟩ := w; cases b; exact r w u y t
end
variable (o : c.imageTop m d a f aL row pin = true)
include o
attribute [local irreducible] check checkP baseTop sec Steps EndTop leafOf
/-- End, history inside V; every tag is BLAKE3 -/
theorem imageTop_v (n : c.ts ≠ 1) : ∃ h : c.ok = true, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧
    c.Steps (instB c.nt c.chid) Ln i (EndTop d (fitPlain n) ByteBridge.hash (b3in c.nt c.chid) h (unitV c.P c.Hs d.L)) :=
  have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have u : c.check .v (cB m true) (aB m true).ex _ _ _ _ = true := (if_neg n).symm.trans u; have F := fitPlain n
  ⟨okTop v, steps Ln F v (Rel.exact (Bool.and_eq_true_iff.1 (parts F u).2.2.1).1) fun _ _ _ y => floorLift Ln F v (E := fun b => (leafOf (pB m b) (cB m b) (aB m b)).Cell) y ((reads_v F u).ok F v) fun z _ => z.b3 (t := n)⟩
/-- CONDITIONAL (tb is tied to no log; the end is imageBase_end): hidden child, files under TurboSHAKE128, given Kids -/
theorem imageTop_end (n : c.ts = 1) : ∃ h : c.ok = true, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧
    c.Steps (c.instQ n c.chid QuadByteHash.p12) Ln i fun ch W => ∀ tb, c.Kids d.gh (pB m) (cB m) (aB m) W QuadByteHash.p12 tb →
      EndTop d (fitInst n h c.chid QuadByteHash.p12) QuadByteHash.p12 (lanes c.chid) h (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (tb w)).rows) ch W :=
  have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have u : c.checkP (cB m true) (aB m true).ex _ _ _ _ = true := (if_pos n).symm.trans u; have F := fitInst n (okTop v) c.chid QuadByteHash.p12
  ⟨okTop v, steps Ln F v (Rel.exact (Bool.and_eq_true_iff.1 (partsP F u).2.1).1) fun _ _ _ y _ t => floorLift Ln F v (E := fun b => (leafOf (pB m b) (cB m b) (aB m b)).Cell) y ((reads_p u (okTop v) t).ok F v) End.kp⟩
#print axioms imageTop_v
#print axioms imageTop_end
end CompiledCircuits.Cfg
