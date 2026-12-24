import LedgerRules.TowerEndToEnd
import LedgerRules.ChildStepExtractor
/-! End to end on the tower back end: bytes > top or seal > batch > leaves (V, S) > V's hidden child > ledger on words. The child's table is decoded from its own run. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (d : AdTop) (μ : HiddenVerifierText.Map) (g : Prog × Lay) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : TowerProofs.Rows.D)
variable {c} (Ln : Lane W4) (n : c.ts = 1) (h : c.ok = true)
/-- some of W, each V assignment with the decode of its run in D, witness the chain -/
def EndDK (D : Lg) (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → c.DecK D (w ∘ μ.c) (tb w)) ∧
  EndTop d (fitInst n h c.chid QuadByteHash.p12) QuadByteHash.p12 (lanes c.chid) h (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (tb w)).rows) ch X
/-- assignments of V that pass on the log D of the child's slice of BLAKE3 -/
def StepCTopK (D : Lg) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧
  if b then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w else (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st → EndDK d μ n h D ch W
/-- the last link of the chain: D holds the true calls of W on the slice -/
def LastD (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := ∀ D, (∀ w, (true, w) ∈ W → ∀ b < (parse (sec m 7)).NB,
  Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → StepCTopK m d μ Ln n h D → EndDK d μ n h D ch W
variable {m d μ g a f aL row pin n}
attribute [local irreducible] check checkP baseTop sec Steps EndTop leafOf DecK
theorem stepCTopK (o : c.baseTop m d a f aL row pin = true) (u : c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g = true) {D} (k : AllK c.chid D) : StepCTopK m d μ Ln n (okTop o) D := fun ch st W y => by
  classical
  choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => kid_know n u k (decW (Leaf.d4 w 169)) w z
  have e : ∀ w, w ∈ W.filter (fun w => w.1 = true → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) (Leaf.d4 w.2 169) w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => (t w (((e _).1 u).2 rfl)).1, floorLift Ln _ o (E := fun b y w => if b then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w else (leafOf (pB m b) (cB m b) (aB m b)).Cell y w)
    (y.mono fun _ => .mono fun b y ⟨w, u, v⟩ => ⟨w, (e _).2 ⟨u, by rintro rfl; exact ⟨v.1, rfl⟩⟩, v⟩) ?_ End.kp⟩
  rintro ⟨_ | _, w⟩ - y u
  · exact unit2_ok (v := pB m) (c := cB m) (a := aB m) (c.ok_P (okTop o)) c.au_nat (parts (fitInst n (okTop o) _ _) (laneS o)).2.2.1 u nofun
  · obtain ⟨_, _, b, i, f⟩ := (t w ⟨u.1, rfl⟩).2
    show UOk _ _ _ _ _ _ _ (.inr (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows) w)) _
    rw [b]; exact ⟨rfl, i.trans (congrArg decW u.2), ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
theorem lastSealK {h} (x : exact (aB m true).ex = true) (ch st W) (y : NodeTop (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs Ln (HasTop (c.instQ n c.chid QuadByteHash.p12) fun b y => ∃ w, (b, w) ∈ W ∧
    (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st) : LastD m d μ Ln n h ch W := fun D r s => s ch st W (y.mono fun _ => .mono (by
  rintro (_ | _) y ⟨w, e, z⟩; exact ⟨w, e, z⟩
  unfold leafOf at z; have t := (cell_bytes x).1 z
  exact ⟨w, e, ⟨t.one, fun b l => ⟨r w e b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩))
variable (o : c.imageBase m d μ g a f aL row pin = true)
include o
/-- End. -/
theorem imageBase_endK : ∃ (n : c.ts = 1) (h : c.ok = true),
    (TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.Steps (c.instQ n c.chid QuadByteHash.p12) Ln i (LastD m d μ Ln n h)) ∧ (∀ Q : ℕ, Q ≤ 2 ^ 131 →
      TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ StepCTopK m d μ Ln n h ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) :=
  have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have ⟨n, x⟩ := partsCheck o
  ⟨n, okTop v, steps Ln (fitInst n (okTop v) _ _) v x (lastSealK Ln x), fun _ l => TowerProofs.Ideal.rare _ (fun _ => mt (stepCTopK Ln v u)) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 u).1).2 ((CompiledPolyTest.omOk_eq _).symm.trans (Bool.and_eq_true_iff.1 u).2) l A b)⟩
#print axioms imageBase_endK
end CompiledCircuits.Cfg
