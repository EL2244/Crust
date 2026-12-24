import LedgerRules.CellFilling
import LedgerRules.ToyLaneNet
/-! The lane's duty for either decoder of the child, on the built lane laneNet; a bare leaf of lane V (admission). -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.TransparentLane TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {c : Cfg} (d : AdC) (n : c.ts = 1) (s : c.ok = true) (Dc : Dcd)
/-- FinSeal with Dc for DecC -/
def SafeQ (D : Lg) (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; let N := slot (fitInst n s c.chid QuadByteHash.p12) s
  let M := Fam.const c.Au N (c.ok_P s); let J := c.P.x ch.length + 2
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → Dc D w (tb w)) ∧ let un := .inr ∘ unit2 c.P c.Au d.L' (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.g.2.var i)) (tb w)).rows)
    (∀ w ∈ X, ∃ y, UOk I c.P c.Hs c.Au c.G true y (un w) (sigs d.gs w.2)) ∧ ∃ B ⊆ liftB I c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → hon.Ok c.d M → Brk ch true N un (rowsQ I.o c.d 1) c.nt c.chid QuadByteHash.p12 (lanes c.chid) (B' ++ hon.calls c.d M J) X
      (hon.Safe I.o c.P c.Hs c.d (fun y => ∃ w ∈ X, ∃ σ ∈ sigs d.gs w.2, c.Ver σ y) J ch)
variable {d n s Dc}
theorem safeQ_iff {D ch W} : SafeQ d n s (c.dcC d.g) D ch W ↔ Cfg.FinSeal ⟨d.p, d.p', d.L, d.L', d.g, d.gs, d.a, d.a'⟩ n s D ch W := Iff.rfl
/-- the two conclusions of nodeQ at Lb = laneNet give LaneSafe and SafeQ, or a break of SHA-256 -/
theorem endQ_net {net ln ls ch D W} {q : TransparentLane.Cf W4 LedgerRules.Bytes} {z} (r : c.r ≠ 0) (g : LaneTies q (shaH ln)) : let o := (c.instQ n c.chid QuadByteHash.p12).o; let ls' := ls.map fun b => (cutG b).1
    LaneRun o c.P (laneNet net o q) ls ch z → EndQ d.L d.L' d.g d.gs n s Dc D ch W → ∀ Sh Bx, Sm Bx → let BL := laneB o q Sh Bx (lblks o c.P ls' ch)
      OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe o c.P q (q.lim BL) Sh ls' ch z.1 ∧ SafeQ d n s Dc D ch W) :=
  fun l ⟨tb, _, a, b, B, e, i, _, f⟩ Sh _ x => (lane_break g (c.ok_P s).on Sh x (net_run _ _ _ l)).imp fun k => ⟨k.2,
    have ⟨X, u, o, v⟩ := f r; ⟨tb, X, fun _ m => a (u m), fun w m => b w (u m), o, B, e, i, fun B' hon x y z => v B' hon x y (fun _ => k.1) z⟩⟩
attribute [local irreducible] opn Im.okX Im.CelX Im.kx check checkCWide TowerProofs.ByteImages.sec in
/-- a record D | anchor | proof that passes leafSeal on the log DK decodes to an assignment; with the child's log it is a true V fact on these 64 bytes -/
theorem leafQ {τ ρ : Type} {adv} (i : (famX τ ρ adv).ι) (o : c.cellsQ i.1 d = true) {DK b} (k : LeafDown i DK)
    (r : (Im.leafSeal (opn i.1).kx (0, b)).Runs (TowerProofs.KeccakPrograms.ByteWires.onL (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim ((famX τ ρ adv).t i).κ2 (· ∈ DK)))) true) : ∃ w, TL.DecK (hkX i) DK 0 w ∧ ∀ D,
    (∀ j < (parse (TowerProofs.ByteImages.sec i.1 7)).NB, Leaf.Gate Leaf.RealLg (RowChecker.blk w j) → Leaf.Gate (MaskedVerifierText.Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w j)) → DownCChild (TowerProofs.ByteImages.sec i.1 7) d.L d.g n Dc D → ∃ T, Dc D w T ∧
      VOkQ (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs c.Au (decW (itemB b)) (decW (Im.ancB b)) (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.g.2.var i)) T).rows) w) := by
  simp only [cellsQ, sec_eq, Bool.and_eq_true] at o
  obtain ⟨ln, u, v⟩ := leafSeal_row (f := (adv i.1).1) two_pos r
  obtain ⟨w, a, x, y⟩ := k 0 two_pos _ _ u; obtain ⟨_, t⟩ := celX_tab 0 two_pos (file_q (kidWide o.2).1).2.1 x
  refine ⟨w, a, fun D g e => ?_⟩
  have := e w ⟨t.one, fun j l => ⟨g j l (t.bk j l).1, (t.bk j l).2⟩, t.rows⟩
  rwa [t.pub, (y rfl).trans (v rfl)] at this
#print axioms safeQ_iff
#print axioms endQ_net
#print axioms leafQ
end CompiledCircuits.Cfg
