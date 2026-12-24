import LedgerRules.MergingBytesToEvents
import LedgerRules.BuiltLaneNode
import LedgerRules.LaneScheduleNode
/-! The merging profile on the node: the lane around checkU; Fresh on the lane. -/
set_option maxRecDepth 20000
open Classical
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage CompiledCircuits.MaskedVerifierText
section
variable (o : LedgerRules.Ops W4) (P : Par) (Hs : Hist) (M : Lim) (Lb : LaneB W4) (cap : ℕ) (Wc : List W4 → LedgerRules.Bytes → Bool)
def nodeU (s : LedgerRules.ChainCircuits.St W4 (Hs.S W4) × Lb.S) (hd : (W4 × W4) × W4) (lb x : LedgerRules.Bytes) := withLane P o Lb s.2 s.1.n hd lb x fun _ => checkU o P Hs M lane_ cap Wc (s.1, ()) hd.1 x
/-- AccU for the node; ls = lane bytes -/
inductive AccW : List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → LedgerRules.ChainCircuits.St W4 (Hs.S W4) × Lb.S → List (Pack W4 × LedgerRules.Bytes) → Prop
  | nil : AccW [] [] (genesis o P Hs, Lb.init) []
  | cons {ls ch s A hd lb x b s'} : AccW ls ch s A → nodeU o P Hs M Lb cap Wc s hd lb x = .ok (s', b) → AccW (lb :: ls) (b :: ch) s' (b.1.zip (evs P x) ++ A)
variable {o P Hs M Lb cap Wc}
theorem AccW.acc {ls ch s A} (h : AccW o P Hs M Lb cap Wc ls ch s A) : AccU o P Hs M lane_ cap Wc ch s.1 A := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih ((withLane_ok ..).1 a).1
theorem AccW.lane (hP : P.Ok) (N : LedgerRules.Safe.Slot o P Hs) {ls ch s A} (h : AccW o P Hs M Lb cap Wc ls ch s A) : LaneRun o P Lb ls ch s.2 := by
  induction h with
  | nil => exact .nil
  | @cons _ ch s _ _ _ _ _ _ k a ih =>
    have n : s.1.n = ch.length := by simpa using (NodeO.split (F := .const box N hP) k.acc.node.1).1.n (const_ok hP N.toSound)
    exact .cons ih (n ▸ ((withLane_ok ..).1 a).2.2)
end
namespace Cfg
variable {c : Cfg} (m : ByteArray) (f : ℕ → AdF) (L L' : Lay) (gh : Prog × Lay) (gs : List (Prog × Lay)) (h : c.ts = 1) (k : c.ok = true) {t : TU}
/-- the last hand-off (fill_real is the same under the real function) -/
def HandC (W : List (ℕ × Asg)) (E : Lg) : Prop := ∀ w, (true, w) ∈ CompiledCircuits.lanes W → ∀ y, (leafOf (vM m true) (eM m true) (aM m f true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ E)) (aM m f true).ex y w
/-- the end of imageU_end: X = decoded nodes, W = decoded assignments, E = the child's log. Fresh is a premise inside: the lane owes it on its own run LaneRun (endK). -/
def EndU (ch : List (Blk W4 × List (Mt W4))) (A : List (Pack W4 × LedgerRules.Bytes)) (X : List t.Mu) (W : List (ℕ × Asg)) (E : Lg) : Prop := let I := c.instQ h c.chid QuadByteHash.p12
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ Y ⊆ CompiledCircuits.lanes W, (∀ w, (true, w) ∈ Y → c.DecC E (ev w (gh.2.var 247)) (tb w)) ∧
    let B := A.flatMap (fun q => (cutsM I.o c.P q.1 q.2).runs.calls I.o) ++ kc (calls t X); let F := fitInst h k c.chid QuadByteHash.p12
    let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
    Tg B ∧ EndB F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid) ∧ (c.r ≠ 0 → EndW F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid))
/-- EndU with Fresh discharged: for all honest holdings and runs no event on words, or a break of TurboSHAKE128 or BLAKE3 -/
def FinU (ch : List (Blk W4 × List (Mt W4))) (A : List (Pack W4 × LedgerRules.Bytes)) (X : List t.Mu) (W : List (ℕ × Asg)) (E : Lg) : Prop := let I := c.instQ h c.chid QuadByteHash.p12; let N := slot (fitInst h k c.chid QuadByteHash.p12) k
  let M := LedgerRules.Safe.Fam.const c.Au N (c.ok_P k); let J := c.P.x ch.length + 2
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ Y ⊆ CompiledCircuits.lanes W, (∀ w, (true, w) ∈ Y → c.DecC E (ev w (gh.2.var 247)) (tb w)) ∧
    let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
    (∀ w ∈ Y, ∃ y, UOk I c.P c.Hs c.Au c.G true y (un w) (sigs gs w.2)) ∧ ∀ B (hon : Hon W4), A.flatMap (fun q => (cutsM I.o c.P q.1 q.2).runs.calls I.o) ++ kc (calls t X) ⊆ B → Tg B → hon.Ok c.d M →
    Brk ch true N un (rowsQ I.o c.d 1) c.nt c.chid QuadByteHash.p12 (Cfg.lanes c.chid) (B ++ hon.calls c.d M J) Y
      (hon.Safe I.o c.P c.Hs c.d (fun y => ∃ w ∈ Y, ∃ σ ∈ sigs gs w.2, c.Ver σ y) J ch)
open LedgerRules.ChainCircuits.TransparentLane in
/-- with the lane: LaneRun and EndU give LaneSafe and FinU, for all screens Sh and further lane calls Bx, or a break of SHA-256 -/
theorem endK {E' ln ls ch A W E} {X : List t.Mu} {q : TransparentLane.Cf W4 E'} {s : _root_.Lane.St ℕ} (r : c.r ≠ 0) (g : LaneTies q (shaH ln)) : let I := c.instQ h c.chid QuadByteHash.p12
    LaneRun I.o c.P (laneBuilt I.o q) ls ch s ∧ EndU L L' gh gs h k ch A X W E → ∀ Sh Bx, Sm Bx → let BL := laneB I.o q Sh Bx (lblks I.o c.P ls ch)
      OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh ls ch s ∧ FinU L L' gh gs h k ch A X W E) :=
  fun ⟨l, tb, _, a, b, _, _, z⟩ Sh _ x => (lane_break g (c.ok_P k).on Sh x l).imp fun y => ⟨y.2, have ⟨Y, u, o, v⟩ := z r; ⟨tb, Y, fun _ m => a (u m), fun w m => b w (u m), o, fun B hon i j => v B hon i j fun _ => y.1⟩⟩
variable {m f L L' gh gs} {σ τ ρ : Type} {b : Ad σ} {aL : ℕ → AdL τ ρ} {pin p p' g x x' hm}
attribute [local irreducible] Im.wrap cutsM headM Cuts.runs Runs.stm OP.run instQ sec DownC Fill DecC EndB EndW leafOf calls kc imageU in
/-- imageU_end for the node -/
theorem nodeU_end (o : c.imageU m b f aL pin p p' L L' gh g gs x x' hm = true) : ∃ (h : c.ts = 1) (k : c.ok = true) (t : TU) (z : (MergeTowerImage.opn m).Sound (adM m f) t),
    let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ Lb ls ch s A, AccW I.o c.P c.Hs M Lb (capU m) (fun l ev => (wrapU m l ev).run Rows.E) ls ch s A →
      LaneRun I.o c.P Lb ls ch s.2 ∧ ∀ D, t.DownW D → let l := fun q : Pack W4 × LedgerRules.Bytes => (cutsM I.o c.P q.1 q.2).runs.stm I.o
      (∀ q ∈ A, ∀ y ∈ (wrapU m (l q) (q.2.drop (headM q.1 q.2))).calls Rows.E, BlakeCipher.prim t.π (· ∈ D) y) →
      ∃ V, (V.length ≤ 1024 * A.length ∧ ∀ y ∈ V, t.DecW D y ∧ ∃ q ∈ A, y.2.2 ∈ (l q).map qw) ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok.1 V0 fun W =>
        ∀ E, DownC (aM m f true).ex L gh E h → HandC m f W E → EndU L L' gh gs h k ch A X W E :=
  have ⟨_, _, h, k, t, z, y⟩ := imageU_end o
  ⟨h, k, t, z, fun M two _ _ _ _ _ a => ⟨a.lane (c.ok_P k) (slot (fitInst h k c.chid QuadByteHash.p12) k), fun _ d u => y M two _ _ _ _ a.acc _ d fun q v w => w ▸ OP.runs_of_calls _ _ (u q v)⟩⟩
#print axioms endK
#print axioms nodeU_end
end Cfg
end CompiledCircuits
