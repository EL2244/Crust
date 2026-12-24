import LedgerRules.OneImageTwoLanes
import LedgerRules.HiddenChildStep
/-! End to end on the tower back end: bytes > top or seal > batch > leaves (V, S) > V's hidden child > ledger on words. The child's table is decoded from some accepted transcript. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (d : AdTop) (μ : HiddenVerifierText.Map) (g : Prog × Lay) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : TowerProofs.Rows.D)
/-- The test; c and the pin are its parameters, all else is advice -/
def imageBase : Bool := c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g && c.baseTop m d a f aL row pin
variable {c} (Ln : Lane W4) (n : c.ts = 1) (h : c.ok = true)
/-- some of W, each V assignment with a table decoded from some accepted transcript in D, witness the chain -/
def EndD (D : Lg) (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → c.DecC D (ev w (d.gh.2.var 247)) (tb w)) ∧
  EndTop d (fitInst n h c.chid QuadByteHash.p12) QuadByteHash.p12 (lanes c.chid) h (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (tb w)).rows) ch X
/-- assignments of V that pass on the log D of the child's slice of BLAKE3 -/
def StepCTop (D : Lg) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧
  if b then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w else (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st → EndD d n h D ch W
/-- the last link of the chain: D holds the true calls of W on the slice -/
def Last (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := ∀ D, (∀ w, (true, w) ∈ W → ∀ b < (parse (sec m 7)).NB,
  Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → StepCTop m d Ln n h D → EndD d n h D ch W
variable {m d μ g a f aL row pin n}
attribute [local irreducible] check checkP baseTop sec Steps EndTop leafOf DecC
theorem stepCTop (o : c.baseTop m d a f aL row pin = true) {D} (k : DownC (sec m 7) d.L d.gh D n) : StepCTop m d Ln n (okTop o) D := fun ch st W y => by
  classical
  choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => k (decW (Leaf.d4 w 169)) w z
  have e : ∀ w, w ∈ W.filter (fun w => w.1 = true → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) (Leaf.d4 w.2 169) w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => (t w (((e _).1 u).2 rfl)).1, floorLift Ln _ o (E := fun b y w => if b then Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w else (leafOf (pB m b) (cB m b) (aB m b)).Cell y w)
    (y.mono fun _ => .mono fun b y ⟨w, u, v⟩ => ⟨w, (e _).2 ⟨u, by rintro rfl; exact ⟨v.1, rfl⟩⟩, v⟩) ?_ End.kp⟩
  rintro ⟨_ | _, w⟩ - y u
  · exact unit2_ok (v := pB m) (c := cB m) (a := aB m) (c.ok_P (okTop o)) c.au_nat (parts (fitInst n (okTop o) _ _) (laneS o)).2.2.1 u nofun
  · obtain ⟨_, _, b, i, f⟩ := (t w ⟨u.1, rfl⟩).2.2
    show UOk _ _ _ _ _ _ _ (.inr (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows) w)) _
    rw [b]; exact ⟨rfl, i.trans (congrArg decW u.2), ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
theorem lastTop {h} (x : exact (aB m true).ex = true) (ch st W) (y : NodeTop (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs Ln (HasTop (c.instQ n c.chid QuadByteHash.p12) fun b y => ∃ w, (b, w) ∈ W ∧
    (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st) : Last m d Ln n h ch W := fun D r s => s ch st W (y.mono fun _ => .mono (by
  rintro (_ | _) y ⟨w, e, z⟩; exact ⟨w, e, z⟩
  unfold leafOf at z; have t := (cell_bytes x).1 z
  exact ⟨w, e, ⟨t.one, fun b l => ⟨r w e b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩))
variable (o : c.imageBase m d μ g a f aL row pin = true)
include o
theorem partsCheck : c.ts = 1 ∧ exact (aB m true).ex = true := by
  have k : c.checkP (cB m true) (aB m true).ex d.p d.L d.gh d.x = true := by simp only [imageBase, checkC, Bool.and_eq_true, and_assoc] at o; exact o.1
  have n : c.ts = 1 := by unfold checkP at k; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at k; exact k.1.1.2.1
  exact ⟨n, Rel.exact (Bool.and_eq_true_iff.1 (partsP (fitInst n (okP k) c.chid QuadByteHash.p12) k).2.1).1⟩
/-- The tower's final theorem. Its fourth step takes mutual correlated agreement (Mca) as a hypothesis, which stepC_free removes. -/
theorem imageBase_end : ∃ (n : c.ts = 1) (h : c.ok = true),
    (TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.Steps (c.instQ n c.chid QuadByteHash.p12) Ln i (Last m d Ln n h)) ∧ (Mca → ∀ Q : ℕ, Q ≤ 2 ^ 131 →
      TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ StepCTop m d Ln n h ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) :=
  have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have ⟨n, x⟩ := partsCheck o
  ⟨n, okTop v, steps Ln (fitInst n (okTop v) _ _) v x (lastTop Ln x), fun p _ l => TowerProofs.Ideal.rare _ (fun _ => mt (stepCTop Ln v)) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (stepKid n u p l A b)⟩
#print axioms imageBase_end
end CompiledCircuits.Cfg
