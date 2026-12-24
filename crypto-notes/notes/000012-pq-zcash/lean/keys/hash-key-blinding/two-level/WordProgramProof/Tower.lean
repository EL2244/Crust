import TowerBytes.NarrowSliceEnd
import WordProgramProof.GradedMargins
import WordProgramProof.ProfileTest
/-! The tower, with the bounds of the lift: top > batch > (V; S side), logs on the slices only. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ : Type} {I : Im} {a : ListProofImage.Ad σ} {f : ℕ → AdF} (r : Rf ((t1 I a f).vk 0))
def DownU (D : (t1 I a f).toBt.Lg) : Prop := let t := I.tLanes a f; ∀ V : List (List Dg × ByteArray), ∃ L : TLanes.Lv, L.length ≤ V.length * I.nb ∧
  (∀ y ∈ L, ∃ v ∈ V, ∃ g J, r.Dec D g ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) g J)) ∧ ∀ y, I.EvC (nH (prim (t1 I a f).π (· ∈ D))) V y → t.EvBase RealK L y
variable {r} (o : Ok1 I a f)
include o
attribute [local irreducible] opOk okBack sym heads Im.lf FOneLane.Im.fdBatch Im.em Im.h nH fdR in
theorem cli_un {L q B} (r : (I.cli L q).Runs (nH B) true) : (t1 I a f).Pass B 0 (wds L) :=
  have ⟨u, r⟩ := gd_ok r; ⟨decide_eq_true u.1, _, 0, fun _ _ _ _ => rfl, node_un (t1 I a f).toBt (x := 0) o.reg rfl rfl o.op ((wds_len L).trans u.2) r⟩
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h fdR in
theorem downU {D} (k : r.Know D) : DownU r D := fun V => by
  refine (TShort.pool (A := fun v => v ∈ V ∧ (I.cli v.1 v.2).Runs (nH (prim (t1 I a f).π (· ∈ D))) true) (R := fun v l => ∀ J < v.1.length, (I.tLanes a f).EvBase RealK l (J % 2, item (wds v.1) J)) (fun _ => I.nb) (fun v r => ?_) V).imp fun L x => ⟨by simpa using x.1, x.2.1, ?_⟩
  · obtain ⟨-, l, n⟩ := (both o).1 _ _ _ r.2; obtain ⟨g, d, w⟩ := k _ (cli_un o r.2)
    refine ⟨(List.range _).map fun J => ((J % 2, item (wds v.1) J), _), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨v, r.1, g, J, d, rfl⟩, fun _ i J m => ?_⟩
    have := rows_wf (t := (I.tLanes a f).toTL) (x := 0) w J (show _ < I.nb by omega); rw [n] at this
    exact ⟨this.1, _, i (List.mem_map_of_mem (List.mem_range.2 (by omega))), this.2⟩
  · rintro ⟨_, y⟩ ⟨v, m, r, J, e, rfl⟩
    exact (show _ = y from item_get e) ▸ x.2.2 _ (List.Subset.refl _) v m ⟨m, r⟩ J (List.getElem?_eq_some_iff.1 e).1
omit o
attribute [local irreducible] opn gs tLanes pinF okA StepH Im.lf FOneLane.Im.fdBatch Im.em fdR sec r32 in
theorem stepUTheft {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (fam1 adv).ι) (r : Rf ((tH i).vk 0)) {g} (o : okA (opn i.1) (adv i.1).1 (adv i.1).2 g = true) (e : g ((tH i).vk 0) = r.ref) : StepH (tH i) n0 (mH (opn i.1)) (DownU r) :=
  (stepH2 (e ▸ (okA_el o).2.1) (e ▸ (okA_el o).2.2) rfl tb1' i.2.2.un.1 i.2.2.un.2.2 (min_le_left ..) (min_le_right ..)).imp fun _ => downU i.2.2
variable {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (fam1 adv).ι)
/-- StepB: the batch step for the plain batch; its tree and decoder are named -/
def StepB : Prop := let t := tH i; let v := t.vk 0; ∃ u : v.GoodU (q0 v.f) v.f.lv.tail (t.lv 0).1 (t.lv 0).2, StepH t n0 (mH (opn i.1)) (DownU (.plain u))
attribute [local irreducible] opn gs tLanes t1 pinF okA StepH DownU mH in
theorem stepB (o : okR (opn i.1) (adv i.1).1 (adv i.1).2 = true) : StepB i := ⟨(okA_el o).1, stepUTheft i (.plain (okA_el o).1) o rfl⟩
end TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
namespace TowerProofs.SlotPrograms.ThreeLevelTower
open TowerProofs.BlakeCipher SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL ByteImages ByteImages.FTwoLanes ByteImages.FTwoLanes.Im ByteImages.FTwoLanes.OneAttackerJoin
open LedgerRules.ChainCircuits (W4 tagCv decW)
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {i : (fam1 adv).ι} {r : ℕ} {lab : List TowerField.K}
variable (i) in
/-- calls on the slice are in the log D, the others in a plain record H -/
def Rec (D : (OneAttackerJoin.lV i).Lg) (H : List (KeccakPerm.S × KeccakPerm.S)) (g : KeccakPerm.S × KeccakPerm.S) : Prop := FamilyFormats.sl (FamilyFormats.prim (OneAttackerJoin.lV i).κ (· ∈ D)) g ∧ (¬ FamilyFormats.Sl g.1 → g ∈ H)
theorem Rec.sl {l : Lf} {D H y ln} (b : l.Row (Rec i D H) y ln) : l.Row (FamilyFormats.sl (FamilyFormats.prim (OneAttackerJoin.lV i).κ (· ∈ D))) y ln := ⟨b.1, fun j n => (b.2 j n).1⟩
variable (i) in
/-- a block that passes, and logs that hold its calls on the slices and miss the three events, give the evidence E behind every bare leaf and listed word -/
def Chain (Dn : (OneAttackerJoin.lV i).Lg → Prop) (E : (OneAttackerJoin.lV i).Lg → List (KeccakPerm.S × KeccakPerm.S) → SliceQuantum.Ty → Prop) : Prop := let I := FTwoLanes.opn i.1; let t := (fam1 adv).t i; ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).run gB = true →
    (∀ DK H, Dn DK → ∀ b ∈ lf, (∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (Rec i DK H) c) → E DK H (b.1, itemB b.2)) ∧
    ∀ q : Rf ((tH i).vk 0), ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → OneAttackerJoin.DownG adv DG → ∃ L V, OneAttackerJoin.Got i DG e L V ∧
      ∀ DH, (∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, nH (prim (tH i).π (· ∈ DH)) c) → OneAttackerJoin.DownU q DH → ∃ L' : TLanes.Lv, L'.length ≤ V.length * I.nb ∧
        (∀ y ∈ L', ∃ v ∈ V, ∃ f J, q.Dec DH f ∧ y = ((J % 2, item (SliceQuantum.wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧
        ∀ DK H, (∀ y ∈ L ++ L', ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → Rec i DK H (KeccakPrograms.gate y.2 c)) → Dn DK → I.claim (E DK H) e
attribute [local irreducible] FTwoLanes.opn gs tLanes t1 pinF Cel Im.chk Im.pre chkAt OneAttackerJoin.Got Im.claim Rf.Dec in
theorem chainTop {Dn E} (h : ∀ D H, Dn D → ∀ (y : SliceQuantum.Ty) ln, y.1 < 2 → (((fam1 adv).t i).lf y.1).Row RealK y.2 ln → (((fam1 adv).t i).lf y.1).Row (Rec i D H) y.2 ln → E D H y) : Chain i Dn E := by
  intro ptr pa lf ev p
  obtain ⟨x, p⟩ := gd_ok (p ▸ run_runs gB _)
  refine ⟨fun DK H d b m c => ?_, fun q e m DG c z => (z i ptr pa e ((chkAt_eq i.2.1).trans (run_of (chks_run _ _ p e m)) ▸ OP.runs_of_calls _ _ c)).imp fun L => .imp fun V g => ⟨g.1, fun DH u d => (d V).imp fun L' x => ⟨x.1, x.2.1, fun DK H w z => g.2.mono fun y s => ?_⟩⟩⟩
  · have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x _ m); have l := of_decide_eq_true y.1
    obtain ⟨_, u⟩ := row_of (B := fun g => RealK g ∧ Rec i DK H g) (kp_eq (a := (adv i.1).1) (f := pinF (FTwoLanes.opn i.1) (adv i.1).2) _ _ l).2
      ((show ((FTwoLanes.opn i.1).leaf b).run KeccakPerm.kL = true from y.2) ▸ OP.runs_of_calls (B := KeccakPrograms.ByteWires.onL fun g => RealK g ∧ Rec i DK H g) _ _ fun z n => ⟨by rw [OP.calls_fn _ _ z n]; exact KeccakPerm.kL_f _, c z n⟩)
    exact h _ _ d _ _ l ⟨u.1, fun j n => (u.2 j n).1⟩ ⟨u.1, fun j n => (u.2 j n).2⟩
  obtain ⟨l, _, m, u⟩ : ((fam1 adv).t i).EvBase RealK (L ++ L') y := s.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := x.2.2 y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (u a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact h _ _ z _ _ (nl2 _ ▸ l) u ⟨u.1, fun j n => w _ m j n (u.2 j n)⟩
variable (i) in
/-- V's witness behind an even word, E behind an odd one -/
def EvT (E : Dg → Prop) (D : (OneAttackerJoin.lV i).Lg) (y : SliceQuantum.Ty) : Prop := if y.1 = 0 then ∃ w, Lf.Dec i.2.2.lf D w ∧ Cel (FTwoLanes.opn i.1) 0 y.2 w else E y.2
attribute [local irreducible] FTwoLanes.opn tLanes pinF Cel Chain in
theorem chainT {Dn : (OneAttackerJoin.lV i).Lg → Prop} {E : _ → _ → _ → Prop} (h : ∀ D H, Dn D → ∀ y ln, (((fam1 adv).t i).lf 1).Row RealK y ln → (((fam1 adv).t i).lf 1).Row (Rec i D H) y ln → E D H y) :
    Chain i (fun D => KnowBlock i.2.2.lf D ∧ Dn D) fun D H => EvT i (E D H) D := chainTop fun D H d y ln l a b => by
  obtain ⟨_ | _ | _, y⟩ := y; exacts [(d.1 _ _ (Rec.sl b)).imp fun _ x => ⟨x.1, by simpa only [cel] using x.2.1⟩, h _ _ d.2 _ _ a b, by omega]
theorem rowFromGraded {I : Im} {a : ListProofImage.Ad σ} {f g B y ln} (h : ((I.tLanes a f).lf 1).Row B y ln) : (lfBind I g).Row B y ln := by
  have e : ((I.tLanes a f).lf 1).KP = (lfBind I g).KP := (kp_eq _ _ one_lt_two).2.trans (show I.S.P = _ from rfl)
  unfold Lf.Row at *; rwa [← e]
variable (i) in
attribute [local irreducible] FTwoLanes.opn tLanes pinF StepK Chain KnowBlock KeccakPrograms.ByteWires.cid sec hw in
/-- SUPPLY reads V alone -/
theorem aloneV : StepK (OneAttackerJoin.lV i) (mL (FTwoLanes.opn i.1) 0) (fun D => KnowBlock i.2.2.lf D ∧ True) ∧ Chain i (fun D => KnowBlock i.2.2.lf D ∧ True) fun D _ => EvT i (fun _ => True) D :=
  ⟨(stepV i.2.2.lf (by rw [lf_eq]; exact le_rfl)).imp fun _ z => ⟨z, trivial⟩, chainT (E := fun _ _ _ => True) fun _ _ _ _ _ _ _ => trivial⟩
attribute [local irreducible] FTwoLanes.opn tLanes pinF StepK Chain KnowBlock lfBind CelBind mK in
/-- END, the row profile: all three formats at margin x; V and L alone at theirs -/
theorem FinE {k} {R : Rx} (o : OkS (OneAttackerJoin.lV i) (lfBind (FTwoLanes.opn i.1) (adv i.1).2) k R.toRw r lab) : let C := CelBind (FTwoLanes.opn i.1); let Dn := fun (W : _ → _) D => KnowBlock i.2.2.lf D ∧ DownS o C (W D) D
    (∀ x ≤ mK (FTwoLanes.opn i.1), R.Safe x → StepK (OneAttackerJoin.lV i) x (Dn (RowW R))) ∧ StepK (OneAttackerJoin.lV i) (mK (FTwoLanes.opn i.1)) (Dn fun _ _ _ _ _ _ => True) ∧
    ∀ W, Chain i (Dn W) fun D H => EvT i (fun y => ∃ e : Ev, e.call lab ∈ H ∧ Face r lab (CelD o C D (e.c 0)) (W D (e.c (r + 1))) y e) D := by
  have m := And.intro (mK_le (a := (adv i.1).1) (f := pinF (FTwoLanes.opn i.1) (adv i.1).2) (I := FTwoLanes.opn i.1) 0 two_pos) (mx8 (FTwoLanes.opn i.1) (adv i.1).2)
  rw [← celBind _ (adv i.1).2]
  exact ⟨fun x u s => stepE o i.2.2.lf ⟨u.trans m.1, u.trans m.2⟩ s, stepVL o i.2.2.lf m, fun W => chainT fun _ _ d _ _ a b => (d.faceB o (rowFromGraded a) (Rec.sl (rowFromGraded b)) (rowFromGraded b).2).imp fun _ y => ⟨y.1.2 (sha_off _), y.2⟩⟩
attribute [local irreducible] FTwoLanes.opn tLanes pinF StepK Chain KnowBlock KeccakPrograms.ByteWires.cid sec hw in
/-- END, rows without a link -/
theorem FinP {k z x} {R : ℕ → Rx} (o : OkP (OneAttackerJoin.lV i) (((fam1 adv).t i).lf 1) k (fun n => (R n).toRw) r lab z) (s : ∀ n < r, (R n).Safe x) (u : x ≤ mL (FTwoLanes.opn i.1) 0) : let Dn := fun D => KnowBlock i.2.2.lf D ∧ DownP (OneAttackerJoin.lV i) (((fam1 adv).t i).lf 1) r lab z R D
    StepK (OneAttackerJoin.lV i) x Dn ∧ Chain i Dn fun D H => EvT i (fun y => ∃ e : EvP, (∀ n < r, (e.i r lab n, KeccakPerm.f (e.i r lab n)) ∈ H) ∧ FaceP r lab z (fun n => RowW (R n) D) y e) D :=
  ⟨stepP o i.2.2.lf s (by rw [OneAttackerJoin.lV, lf_eq]; exact u), chainT fun _ _ d _ _ a b => (d.faceB a (Rec.sl b) b.2).imp fun _ y => ⟨fun n m => (y.1 n m).2 (shaJ_off _ _ _), y.2⟩⟩
variable (I : Im) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (GC : List ℕ × List ℕ) (k : Lk) (kv : List KeccakPrograms.HI) (R : Rw) (r lab) (pin : Rows.D)
/-- 0 okW, 1 okR, 2 set-up calls and the named digest, 3 disjoint formats, 4-11 partsS, 12-15 no extra row -/
def partsE : List (Unit → Bool) := [fun _ => okW I a f (aL 0) row GC pin, fun _ => okR I a f, fun _ => setB I && fdR I = I.fdBatch, fun _ => I.disj] ++ partsS (I.lf (pinF I f) 0).norm (lfBind I f) k R r lab kv (aL 1) (aL 2) ++
  noIdle k.PR (aL 2) (lfL (lfBind I f) k.PL) (aL 1) 4 R kv
/-- THE TEST on the tower; parameters: r, network, chain id, dl -/
def okE (net : UInt64) (chid : W4) (dl : UInt64) : Bool := let b := file I.m "row"; let lab := labD net chid dl
  ((okP b net chid dl && setR b I (cdP I 0)) && (FTwoLanes.tie I.m && hdLanes I.m I.R I.K I.V I.S I.fdBatch I.f0 && exact I.S.P ((k.PL, k.em 0) :: (shaP lab, k.em (r + 1)) :: (List.range' 1 r).map fun n => (k.PR, k.em n)) 0)) &&
  tasks (partsE r lab I a f aL row GC k kv (rwOf (shOf b) (prOf b) (cidR b)) pin)
variable {aL row GC k kv r pin} {m : ByteArray}
attribute [local irreducible] okW okR setB Im.disj partsS noIdle Im.lf pinF tLanes lfOf setR okJ Prog.full Sh.hz Prog.check Sh.ok Prog.ok ReferenceVerifier.GeneratorTree.Ok file cidR prOf shOf hdLanes exact StepB fdR FOneLane.Im.fdBatch in
theorem okE_ok {net chid dl} (o : okE r (FTwoLanes.opn m) (adv m).1 (adv m).2 aL row GC k kv pin net chid dl = true) : let I := FTwoLanes.opn m; let b := file m "row"; let R := rxOf (shOf b) (prOf b) (cidR b); let n := (wpW b).getD 7 0
    fdOf gB m = pin ∧ ((setB I = true ∧ fdR I = I.fdBatch) ∧ SetK b I (cdP I 0)) ∧ R.Safe (shOf b).x ∧ (okZ (shOf b) (prOf b) net chid n = true ∧ ∀ x c c', R.Rel x (pubR c c') → RowRel (tagCv net chid Ttk) (decW c) (decW c') (lane x 0 n) (lane x 0 (n + 8)) (lane x 32 n)) ∧
    ∃ i : (fam1 adv).ι, i.1 = m ∧ StepB i ∧ OkS (OneAttackerJoin.lV i) (lfBind (FTwoLanes.opn i.1) (adv i.1).2) k R.toRw r (labD net chid dl) := by
  simp only [okE, okP, partsE, Bool.and_eq_true, tasks_iff, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at o
  obtain ⟨⟨⟨⟨y, -⟩, s⟩, -⟩, ⟨⟨u, v, w, -⟩, z⟩, -⟩ := o
  obtain ⟨p, i, rfl⟩ := OneFin.1 _ _ _ _ _ u; have x := y; simp only [okZ, Bool.and_eq_true] at x
  exact ⟨p, ⟨w, setR_ok s⟩, row_safeX rfl x.1.1.1.1 x.1.1.1.2 x.1.1.2, ⟨y, fun _ _ _ => Prog.check_sound x.1.2⟩, i, rfl, stepB i v, by simp only [OneAttackerJoin.lV, lf_eq]; exact okS_of rfl z⟩
theorem okE_side {I : Im} {a : ListProofImage.Ad σ} {f net chid dl} (o : okE r I a f aL row GC k kv pin net chid dl = true) : let b := file I.m "row"; setR b I (cdP I 0) = true ∧ (shOf b).m < 62 + 2 * (shOf b).LR := by
  simp only [okE, okP, Bool.and_eq_true, decide_eq_true_eq] at o; exact ⟨o.1.1.2, o.1.1.1.2.2⟩
#print axioms aloneV
#print axioms FinE
#print axioms FinP
#print axioms okE_ok
end TowerProofs.SlotPrograms.ThreeLevelTower
