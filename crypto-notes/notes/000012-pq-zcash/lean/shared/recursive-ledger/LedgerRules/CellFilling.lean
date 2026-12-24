import LedgerRules.MaskedSeal
import LedgerRules.DialInvariance
import LedgerRules.TableFit
/-! Beside the end: true facts fill the cells of the image (CelX); one check serves every row with the same circuit dials; the end with the built lane. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.TransparentLane TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {c b : Cfg} {m : ByteArray} {d : AdC}
attribute [local irreducible] nlOf TowerProofs.KeccakPrograms.ByteWires.cid TowerProofs.KeccakPrograms.ByteWires.parse sec parse Im.kx Im.shpX in
theorem fills_celX {y X w} : ∀ j < 2, exact (sec m (7 + 11 * j)) = true → Fills (sec m (7 + 11 * j)) 8192 (nlOf ((opn m).shpX j) (sec m (7 + 11 * j))).id y X w → (opn m).CelX j y w
  | 0, _, h, z | 1, _, h, z => (cell_iff rfl rfl (nlOf_fits h _).1).2 ⟨z.1.one, fun b l => z.1.bk b (l.trans_eq (nlOf_fits h _).2.1), z.1.rows, z.1.pub, z.1.id⟩
attribute [local irreducible] check checkPWide sec Im.CelX opn in
/-- COMPLETE on the image: a true V fact with a child proof that passes H, and a true S fact with signatures that pass G, have assignments of the two lanes (named: named_q, named_s) -/
theorem cells_fill {I} (F : c.Fit I) (o : c.cellsQ m d = true) :
    (∀ n x w l σ, LedgerRules.ChainCircuits.R I.o c.P (hQuad c.P (c.two == 1) (c.ts == 1) c.dQuad c.m n) c.Au (.v x) (.v [] w) = some l → c.H.Met realC (limbsW (wordsQuad (val I.o) w.hr (w.hist.take c.m))) σ →
      ∃ v, (opn m).CelX 0 (encW (x.D (val I.o))) v ∧ Leaf.d4 v 176 = encW x.anc) ∧
    ∀ x w l, LedgerRules.ChainCircuits.R I.o c.P c.Hs c.Au (.s x) (.s w) = some l → (∀ y ∈ l, ∃ σ, c.G.Met realC ((encW y.1).l ++ (encW y.2).l) σ) → ∃ v, (opn m).CelX 1 (encW (itemS (val I.o) x)) v := by
  simp only [cellsQ, checkCWide, sec_eq, Bool.and_eq_true, and_assoc] at o
  obtain ⟨-, ks, kv, -⟩ := o
  exact ⟨fun _ _ _ _ _ r u => (named_q F kv r u _ 0).imp fun _ z => ⟨fills_celX 0 two_pos (file_q kv).2.1 z.1, z.2.1⟩,
    fun _ _ _ r u => (complete_s F ks r u _ 0).imp fun _ => fills_celX 1 one_lt_two (Rel.exact (Bool.and_eq_true_iff.1 (parts F ks).2.2.1).1)⟩
/-- the table that the node computes (table_full) fits the seal's table -/
theorem table_fits (o : c.cellsQ m d = true) (k : Pack W4) (l) : (k.table c.P l).length ≤ 2 ^ hw m 14 := by
  simp only [cellsQ, headQ, Bool.and_eq_true, decide_eq_true_eq] at o
  exact (table_len k l).trans ((Nat.pow_succ' ..).ge.trans (Nat.pow_le_pow_right two_pos o.1.1.2))
theorem cellsQ_same (e : c.circ = b.circ) (r : c.branch = b.branch) (o : c.ok = true) (k : b.cellsQ m d = true) : c.cellsQ m d = true := by
  obtain ⟨-, e2, e3, e4, e5⟩ := same_parts e
  have e1 : c.cut.RQ = b.cut.RQ := by
    cases c; cases b; simp only [circ, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
  have u : b.ok = true := by simp only [cellsQ, check, Bool.and_eq_true] at k; exact k.1.2.1.1.1.1
  simp only [circ, List.cons.injEq, and_true] at e
  simp only [cellsQ, headQ, checkCWide, checkPWide, check, H, child] at k ⊢
  rw [o, e1, e2, e3, e4, e5, r, e.1, e.2.2.1, e.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rwa [u] at k
/-- the built lane discharges Fresh: LaneSafe and no event on words, or a break of SHA-256, TurboSHAKE128 or BLAKE3 -/
theorem endQ_lane {n : c.ts = 1} {s E ln ls ch D W} {q : TransparentLane.Cf W4 E} {z} (r : c.r ≠ 0) (g : LaneTies q (shaH ln)) : let o := (c.instQ n c.chid QuadByteHash.p12).o; LaneRun o c.P (laneBuilt o q) ls ch z → EndQ d.L d.L' d.g d.gs n s (c.dcC d.g) D ch W →
    ∀ Sh Bx, Sm Bx → let BL := laneB o q Sh Bx (lblks o c.P ls ch)
      OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe o c.P q (q.lim BL) Sh ls ch z ∧ Cfg.FinSeal ⟨d.p, d.p', d.L, d.L', d.g, d.gs, d.a, d.a'⟩ n s D ch W) :=
  fun l e => end_lane _ n s r g l (endQ_iff.1 e)
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX StepGQ StepKQ Down1 LeafDown StepCQ DownCChild EndQ check checkCWide sec in
/-- One statement, no bound in it: the node (native rules, lane, closed stamps, seals under the real G) accepts a chain; three logs hold the calls that check what was accepted or decoded
    and have the events of the tower (Down1, LeafDown) and of the child (DownCChild: downCFile, downKAll). Then the lane ran and decoded units witness the chain. -/
theorem nodeQ {τ ρ : Type} {adv} (Dc) (i : (famX τ ρ adv).ι) (o : c.cellsQ i.1 d = true) : ∃ (n : c.ts = 1) (h : c.ok = true), let I := c.instQ n c.chid QuadByteHash.p12; let J := opn i.1; let t := (famX τ ρ adv).t i; let x := parse (sec i.1 7)
    ∀ ptr pa (bl : LedgerRules.Bytes → LedgerRules.Bytes) M Lb cap ls ch s A, AccN I c.P c.Hs M Lb (fun q => closedTop cap (sealTop J (J.preX ptr pa)) (q.1, bl q.2)) ls ch s A →
    LaneRun I.o c.P Lb ls ch s.2 ∧ let O := A.flatMap (obsQ J (cutQ J bl))
    ∀ DG, (∀ e ∈ O, ∀ y ∈ (chkX i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) y) → Down1 τ ρ adv DG i → ∃ X : List (Ob × _), X.map (·.1) = O ∧ (∀ y ∈ X, GotQ i DG y) ∧ let L := X.flatMap tabs
    ∀ DK, (∀ y ∈ L, ∀ j < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 j) → TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 j)) → LeafDown i DK → ∃ W : List (ℕ × Asg), W.length ≤ L.length ∧ (∀ w ∈ W, TL.DecK (hkX i) DK w.1 w.2) ∧
    ∀ D, (∀ w, (0, w) ∈ W → ∀ b < x.NB, Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (MaskedVerifierText.Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → DownCChild (sec i.1 7) d.L d.g n Dc D →
      EndQ d.L d.L' d.g d.gs n h Dc D ch (W.map fun w => (w.1 == 0, w.2)) := by
  obtain ⟨n, h, a, b, s3, e⟩ := joinQ lane_ Dc i o
  refine ⟨n, h, fun ptr pa bl M Lb cap ls ch s A k => ⟨k.lane (c.ok_P h) (slot (fitInst n h c.chid QuadByteHash.p12) h), fun DG r g => (e ptr pa _ M ch _ A k.sealed DG r (a _ g)).imp fun X y => ⟨y.1, y.2.1, fun DK r g =>
    (y.2.2 DK r (b _ g)).imp fun W u => ⟨u.1, u.2.1, fun D r g => u.2.2 D (fun w m => ?_) (s3 D g)⟩⟩⟩⟩
  obtain ⟨⟨j, _⟩, v, z⟩ := List.mem_map.1 m; obtain ⟨z1, rfl⟩ := Prod.mk.inj z; cases beq_iff_eq.1 z1; exact r _ v
#print axioms nodeQ
#print axioms cells_fill
#print axioms table_fits
#print axioms cellsQ_same
#print axioms endQ_lane
end CompiledCircuits.Cfg
