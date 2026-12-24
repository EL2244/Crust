import LedgerRules.PlainLedgerEnd
import LedgerRules.LaneDuty
import LedgerRules.SpreadCells
import LedgerRules.SpreadFill
import LedgerRules.SpreadFloor
/-! The seal with the spread quorum: endsE, the form of imageQ_end for any end of the chain, then imageX_end for the S file of the spread quorum, with stepX as its step. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam TowerProofs TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText List
open Leaf (d4)
abbrev Chn := List (Blk W4 × List (Mt W4))
section
variable {c : Cfg} (ex ex' : ByteArray) (n : c.ts = 1) (Ln : Lane W4) (En : Lg → Chn → List (Bool × Asg) → Prop)
/-- StepCQ and LastQ with any end En -/
def StepE (D : Lg) : Prop := ∀ ch st W, PlayQ ex' n Ln (Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) ex) W ch st → En D ch W
def LastE (ch : Chn) (W : List (Bool × Asg)) : Prop := ∀ D, (∀ w, (true, w) ∈ W → ∀ b < (parse ex).NB,
  Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → StepE ex ex' n Ln En D → En D ch W
end
variable (τ ρ : Type) (c : Cfg) (y : ByteArray) (f : ℕ → AdF) (ct : Crt) (pin : Rows.D) (Ln : Lane W4) (En : c.ts = 1 → c.ok = true → Lg → Chn → List (Bool × Asg) → Prop)
/-- EndsQ with any end -/
def EndsE : Prop := ∃ (n : c.ts = 1) (h : c.ok = true), GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB y = pin ∧ ∃ i : (famX τ ρ fun _ => (f, ct)).ι, i.1 = y ∧
  let I := c.instQ n c.chid QuadByteHash.p12; let t := (famX τ ρ fun _ => (f, ct)).t i; let Φ := LastE (sec y 7) (sec y 18) n Ln (En n h); let G := StepGQ I c.P c.Hs Ln i; let K := StepKQ I c.P c.Hs Ln i Φ
  ((∀ Q, GSeal.ideal.Rare (¬ G ·) ∅ Q (Q * (1 / 2 ^ (128 + (FTwoLanes.opn y).mX)) + Q ^ 2 / 2 ^ 257)) ∧ ∀ T, QGB T (¬ G ·) (1 / 2 ^ (128 + (FTwoLanes.opn y).mX))) ∧
  ((∀ D0 Q, ∀ ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) → (FamilyFormats.ideal t.κ2 t.hK).Rare (¬ K ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK (FTwoLanes.opn y))) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
    ∀ T, t.QKB T (¬ K ·) (1 / 2 ^ (128 + mK (FTwoLanes.opn y)))) ∧ RareQ (StepE (sec y 7) (sec y 18) n Ln (En n h)) ∧ ChainQ I c.P c.Hs Ln i Φ
variable {τ ρ c y f ct pin En} {aL : ℕ → AdL τ ρ}
theorem endsQ_iff {d : AdC} {Dc} : EndsQ τ ρ c d y f ct pin Ln Dc ↔ EndsE τ ρ c y f ct pin Ln fun n h => EndQ d.L d.L' d.g d.gs n h Dc := Iff.rfl
attribute [local irreducible] FTwoLanes.opn Im.okX Im.CelX StepKQ LeafDown sec in
theorem stepKE {adv n E} {i : (famX τ ρ adv).ι} (xv : exact (sec i.1 7) = true) (xs : exact (sec i.1 18) = true) (D) : LeafDown i D → StepKQ (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs Ln i (LastE (sec i.1 7) (sec i.1 18) n Ln E) D :=
  stepKQ fun W ch st p _ r s => s ch st W (p.mono fun _ => .mono
    (fun _ _ ⟨w, e, x, a⟩ => have ⟨_, t⟩ := celX_tab 0 two_pos xv x; ⟨w, e, ⟨⟨t.one, fun b l => ⟨r w e b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩, a⟩) fun _ => .imp fun _ e => ⟨e.1, celX_tab 1 one_lt_two xs e.2⟩)
attribute [local irreducible] FTwoLanes.opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.mX mK StepGQ StepKQ ChainQ Down1 LeafDown sec QGB QKB RareQ in
theorem endsE (o : (FTwoLanes.opn y).okX f ct aL pin = true) (xv : exact (sec y 7) = true) (xs : exact (sec y 18) = true) (n h) (w : RareQ (StepE (sec y 7) (sec y 18) n Ln (En n h))) : EndsE τ ρ c y f ct pin Ln En := by
  obtain ⟨u, i, rfl⟩ := (FTwoLanes.FinSeal τ ρ fun _ => (f, ct)).1 _ _ _ o; have z := (okX_all o).2.1.2.2; have v := FinGSeal (τ := τ) (ρ := ρ) (adv := fun _ => (f, ct)) (FTwoLanes.opn i.1).mX
  have b := stepKE (n := n) (E := En n h) Ln xv xs
  exact ⟨n, h, u, i, rfl, ⟨fun Q => rare_mono (fun _ => mt fun k => stepGQ (k i le_rfl)) (v.1 Q), fun T => (v.2 T).imp fun _ => mt fun k => stepGQ (k i le_rfl)⟩,
    ⟨fun _ _ _ r s => Ideal.cap BlakeCipher.rho1 (by positivity) fun l => rare_mono (fun _ => mt fun k => b _ (leafDown k)) (stepKU (hkX i) tSeal_k.1 z mK_seal r s l), fun _ => (stepKUB (hkX i) tSeal_k.1 z mK_seal).imp fun _ => mt fun k => b _ (leafDown k)⟩, w, chainQ⟩
variable (d : AdC) (Dc : Dcd) (n : c.ts = 1) (h : c.ok = true)
/-- True units X of W, the V ones with decoded tables: for all honest holdings and runs no event on words, or a break of TurboSHAKE128 or BLAKE3; Fr = what is asked of the lane (the form of EndSp, with the units' truth) -/
def EndF (Fr : List (Call W4) → Prop) (D : Lg) (ch : Chn) (W : List (Bool × Asg)) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; let N := slot (fitInst n h c.chid QuadByteHash.p12) h
  let M := Fam.const box N (c.ok_P h); let J := c.P.x ch.length + 2
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → Dc D w (tb w)) ∧
    let rd := unit2 c.P (spreadAu c.P.C c.r c.d) d.L' (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.g.2.var i)) (tb w)).rows)
    (∀ w ∈ X, ∃ y, UOkS I c.P c.Hs c.G c.r c.d y (rd w) (sigs d.gs w.2)) ∧
    ∃ B ⊆ liftB I c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → Fr B' → hon.Ok c.d M →
      OrBreak QuadByteHash.p12 (lanes c.chid) I.o.H (zero I.o) (hisC ch N) X (fun w => Un.slotC N.sc (.inr (rd w)))
        (OrBreak LedgerRules.ChainCircuits.ByteBridge.hash (b3in c.nt c.chid) I.o.H (zero I.o) (pubC I c.P c.Hs ch true (B' ++ hon.calls c.d M J)) X (fun w => Un.calls N.sc.core (.inr (rd w)) ++ spU I.o c.P c.r c.d (rd w))
          (hon.Safe I.o c.P c.Hs c.d (fun y => ∃ w ∈ X, ∃ σ ∈ sigs d.gs w.2, c.Ver σ y) J ch))
def EndX (D : Lg) (ch : Chn) := let o := (c.instQ n c.chid QuadByteHash.p12).o; EndF d Dc n h (fun B => NC o.H (zero o) B → Fresh ch) D ch
variable {d Dc n h}
theorem spTg {o P r d} (e) : Tg (spU o P r d e) := by
  unfold spU; split; swap; exact Tg_nil
  unfold spC; split; swap; exact Tg_nil
  unfold gamC LedgerRules.Safe.rowC; tg
theorem stepX {ex ex' D} (ks : (sRS c.P c.r c.d).checkG c.cv c.G ex' 8192 d.p' d.L' d.gs = true) (rl : c.r < 2 ^ 32) (k : DownCChild ex d.L d.g n Dc D) : StepE ex ex' n Ln (EndX d Dc n h) D := fun ch st W y => by
  classical
  have F := fitInst n h c.chid QuadByteHash.p12
  choose! T t using k
  have e : ∀ w, w ∈ W.filter (fun w => w.1 = true → Tb (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (table (parse ex) 8192) (parse ex).NB w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  let E := fun (w : Bool × Asg) y => if w.1 then y = encW ((c.instQ n c.chid QuadByteHash.p12).o.H LedgerRules.ChainCircuits.DomainTagNumber.it [decW (d4 w.2 169), decW (d4 w.2 176)]) else OnFile ex' y w.2
  obtain ⟨B, b1, b2, b3⟩ := (y.mono fun _ => HasQ.hasTop (e := fun _ y => ∃ w ∈ X, E w y) (fun y A ⟨w, u, v, a⟩ => ⟨_, (e _).2 ⟨u, fun _ => v.1⟩, by simp only [E, v.2, a]; rfl⟩) fun y ⟨w, u, v⟩ => ⟨_, (e _).2 ⟨u, nofun⟩, v⟩).led (c.ok_P h) (slot F h)
  have z := b3 B (List.Subset.refl _)
  obtain ⟨Y, s, ok, q⟩ := floorS (G := c.G) (d := c.d) (W := X) (sg := (sigs d.gs ·.2)) (Vr := fun w y => ∃ σ ∈ sigs d.gs w.2, c.Ver σ y)
    (rd := unit2 c.P (spreadAu c.P.C c.r c.d) d.L' (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.g.2.var i)) (T w)).rows)) (E := E) (c.ok_P h) (slot F h) rl (fun _ _ => ver) (by
      rintro ⟨_ | _, w⟩ u y v
      · obtain ⟨_, v⟩ : OnFile ex' (encW y) w := v
        have ⟨e, r⟩ := sS_ok (Hs := c.Hs) (F.cv ▸ ks) v; exact ⟨e, nofun, r⟩
      · obtain ⟨_, u', b, i, f⟩ := (t w (((e _).1 u).2 rfl)).2.item
        show UOkS _ _ _ _ _ _ _ (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.g.2.var i)) (T w)).rows) w) _
        rw [b]; exact ⟨i.trans (congrArg decW v).symm, nofun, [], by cases u' <;> exact f, nofun⟩) z
  refine ⟨T, Y, fun w u => ((e w).1 (s u)).1, fun w u => (t w (((e _).1 (s u)).2 rfl)).1, ok, B, b1, b2, fun B' hon sb tg fr ho => ?_⟩
  have o := h; simp only [Cfg.ok, Bool.and_eq_true, decide_eq_true_eq] at o; replace o := o.1.2.2.1.1.2.2 n
  refine ((q _ (fun _ q => mem_append_left _ (sb q)) fun n => fr (n.mono (subset_append_left ..))).imp fun r => (r.imp fun w =>
    Hon.safe ho (Hon.words ho (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega) w)).b3
      (fun _ _ u => opsQuad_other _ _ _ _ (by unfold ledgerTag at u; omega) _)
      (Tg_app.2 ⟨Tg_app.2 ⟨clear_tg (fun _ _ => Tg_nil) _, stmtC_tg _ _ _⟩, Tg_app.2 ⟨tg, Hon.tg (fun _ => slot_tg F h) _ hon⟩⟩)
      fun _ _ => Tg_app.2 ⟨Un.tg (slot_tg F h) _, spTg _⟩).enc (fun a => WfQuad a.1 a.2) (fun ⟨_, _⟩ w => ?_) (fun _ _ x y q => ?_) ?_ fun w u => ?_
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
open LedgerRules.ChainCircuits.TransparentLane in
/-- the built lane discharges Fresh -/
theorem endX_net {net ln ls ch D W} {q : TransparentLane.Cf W4 LedgerRules.Bytes} {z} (g : LaneTies q (shaH ln)) : let o := (c.instQ n c.chid QuadByteHash.p12).o; let ls' := ls.map fun b => (cutG b).1
    LaneRun o c.P (laneNet net o q) ls ch z → EndX d Dc n h D ch W → ∀ Sh Bx, Sm Bx → let BL := laneB o q Sh Bx (lblks o c.P ls' ch)
      OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe o c.P q (q.lim BL) Sh ls' ch z.1 ∧ EndF d Dc n h (fun _ => True) D ch W) :=
  fun l ⟨tb, X, a, b, u, B, e, i, f⟩ Sh _ x => (lane_break g (c.ok_P h).on Sh x (net_run _ _ _ l)).imp fun k => ⟨k.2, tb, X, a, b, u, B, e, i, fun B' hon x y _ => f B' hon x y fun _ => k.1⟩
/-- The test; c and the pin are its parameters -/
def imageX (c : Cfg) (d : AdC) (y : ByteArray) (f : ℕ → AdF) (ct : Crt) (aL : ℕ → AdL τ ρ) (pin : Rows.D) : Bool := c.cellsX y d && (FTwoLanes.opn y).okX f ct aL pin
attribute [local irreducible] FTwoLanes.opn Im.okX checkCWide sec Rel.checkG Rel.full EndsE StepE EndX DownCChild QC
omit n h
theorem partX (o : c.cellsX y d = true) : c.checkCWide (sec y 6) (sec y 7) d.p d.L d.g d.a d.μ d.e = true ∧ c.r < 2 ^ 32 ∧ d.gs.length = c.r ∧
    (sRS c.P c.r c.d).checkG c.cv c.G (sec y 18) 8192 d.p' d.L' d.gs = true ∧ (sRS c.P c.r c.d).full c.cv c.G (sec y 18) 8192 d.p' (d.gs.map (·.1)) d.a' = true := by
  simp only [cellsX, checkS, sec_eq, Bool.and_eq_true, decide_eq_true_eq] at o; exact ⟨o.2, o.1.2.2, o.1.2.1.1.1.1.2, o.1.2.1.1.2, o.1.2.1.2⟩
theorem exactG {ν} {R : Rel ν} {cv G ex k p L gs} (o : R.checkG cv G ex k p L gs = true) : exact ex = true := by unfold Rel.checkG at o; exact Rel.exact (Bool.and_eq_true_iff.1 o).1
theorem endsX (o : c.imageX d y f ct aL pin = true) (w : ∀ n : c.ts = 1, RareQ (DownCChild (sec y 7) d.L d.g n Dc)) : EndsE τ ρ c y f ct pin Ln (EndX d Dc) :=
  have ⟨k, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨v, r, _, s, _⟩ := partX k; have ⟨h, n, _⟩ := okQ (kidWide v).1
  endsE Ln o (file_q (kidWide v).1).2.1 (exactG s) n h ⟨fun Q => rare_mono (fun _ => mt (stepX Ln s r)) ((w n).1 Q), fun T => ((w n).2 T).imp fun _ => mt (stepX Ln s r)⟩
/-- End, list form of the child -/
theorem imageX_end (o : c.imageX d y f ct aL pin = true) : EndsE τ ρ c y f ct pin Ln (EndX d (c.dcC d.g)) := have k := (partX (Bool.and_eq_true_iff.1 o).1).1; have ⟨_, a, b, _, _, u⟩ := kidWide k
  endsX Ln o fun n => ⟨capC fun _ l => Ideal.rare _ (fun _ => id) fun A e => (Ideal.PrC_empty ..).trans_le (stepKidQ n k l A e), fun T => (HiddenChild.child_q a b u T).imp fun _ => mt (downCFile n k)⟩
attribute [local irreducible] Im.gsX Im.tX Im.gdX StepGQ StepKQ Down1 LeafDown in
/-- nodeQ for the spread quorum -/
theorem nodeX {adv} (Dc) (i : (famX τ ρ adv).ι) (o : c.cellsX i.1 d = true) : ∃ (n : c.ts = 1) (h : c.ok = true), let I := c.instQ n c.chid QuadByteHash.p12; let J := FTwoLanes.opn i.1; let t := (famX τ ρ adv).t i; let x := parse (sec i.1 7)
    ∀ ptr pa (bl : LedgerRules.Bytes → LedgerRules.Bytes) M Lb cap ls ch s A, AccN I c.P c.Hs M Lb (fun q => closedTop cap (sealTop J (J.preX ptr pa)) (q.1, bl q.2)) ls ch s A →
    LaneRun I.o c.P Lb ls ch s.2 ∧ let O := A.flatMap (obsQ J (cutQ J bl))
    ∀ DG, (∀ e ∈ O, ∀ y ∈ (chkX i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) y) → Down1 τ ρ adv DG i → ∃ X : List (Ob × _), X.map (·.1) = O ∧ (∀ y ∈ X, GotQ i DG y) ∧ let L := X.flatMap tabs
    ∀ DK, (∀ y ∈ L, ∀ j < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 j) → TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 j)) → LeafDown i DK → ∃ W : List (ℕ × Asg), W.length ≤ L.length ∧ (∀ w ∈ W, TL.DecK (hkX i) DK w.1 w.2) ∧
    ∀ D, (∀ w, (0, w) ∈ W → ∀ b < x.NB, Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → DownCChild (sec i.1 7) d.L d.g n Dc D →
      EndX d Dc n h D ch (W.map fun w => (w.1 == 0, w.2)) := by
  obtain ⟨v, rl, -, ks, -⟩ := partX o; obtain ⟨h, n, -⟩ := okQ (kidWide v).1
  refine ⟨n, h, fun ptr pa bl M Lb cap ls ch s A k => ⟨k.lane (c.ok_P h) (slot (fitInst n h c.chid QuadByteHash.p12) h), fun DG r g => (chainQ ptr pa _ M ch _ A k.sealed DG r (stepGQ g)).imp fun X y => ⟨y.1, y.2.1, fun DK r g =>
    (y.2.2 DK r (stepKE lane_ (file_q (kidWide v).1).2.1 (exactG ks) _ g)).imp fun W u => ⟨u.1, u.2.1, fun D r g => u.2.2 D (fun w m => ?_) (stepX _ ks rl g)⟩⟩⟩⟩
  obtain ⟨⟨j, _⟩, v, z⟩ := List.mem_map.1 m; obtain ⟨z1, rfl⟩ := Prod.mk.inj z; cases beq_iff_eq.1 z1; exact r _ v
/-- COMPLETE, lane S (lane V: named_q, fills_celX) -/
theorem fillX {I} (F : c.Fit I) (o : c.cellsX y d = true) {x u l} (e : RS I.o c.P c.Hs c.r c.d 1 (.s x) (.s u) = some l) (g : Sigs c.G (d.gs.map (·.1)) l) : ∃ v, (FTwoLanes.opn y).CelX 1 (encW (itemS (val I.o) x)) v :=
  have ⟨v, _, _, s, k⟩ := partX o; (sS_fills (F.cv ▸ k) e ((c.ok_P (okQ (kidWide v).1).1).on _) g _ 0).imp fun _ => fills_celX 1 one_lt_two (exactG s)
#print axioms endsQ_iff
#print axioms endX_net
#print axioms imageX_end
#print axioms nodeX
#print axioms fillX
end CompiledCircuits.Cfg
