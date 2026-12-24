import FreeLane.ValueLaneTest
import ValueLanes.DecodingSteps
/-! THE END THEOREM FOR LANE V: images that pass okW; the odd lane's program is arbitrary, the batch's text is any that implements a reference with a sound tree. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ τ ρ : Type} (I : Im) (a : ListProofImage.Ad σ) (f : ℕ → AdF)
structure Ok1 : Prop where
  top : I.ns = 0 ∧ 0 < I.nf
  op : okN I.R a.VT (a.μ 0) (a.inv 0) (a.ix 0) (a.A 0) I.nb (last ((t1 I a f).kid 0) ((t1 I a f).fd 0)) = true
  bk : okBack I.R (a.μ 0) ((I.t0 a f).T 15).tb (a.AD ((I.t0 a f).T 15).tb).1.find a.ad = true
  ren : renOk a.VT (a.μ 0) I.R.P = true
  txt : ∃ (A : Adv σ) (s : σ), checkL ((I.t0 a f).T 15) A s ((t1 I a f).kid 0) ((t1 I a f).fd 0) I.h (min (hw I.m 14) 15) I.sf = true
  reg : Regd (t1 I a f).NN (t1 I a f).VT ((t1 I a f).kid 0)
  un : let t := t1 I a f; let k := t.vk 0; t.Un k (t.la 0) (t.em 0) ∧ k.ni = 2 ∧ k.f.ns = k.ni * 2 ^ (k.f.gg + 4)
  lf : ((I.tLanes a f).lf 0).Ok
  fm : ∀ i < I.nf, let u := I.tl ((I.t0 a f).T 15) (a.lv (1 + i)) i; 4 ≤ u.f.X ∧ u.Ok ∧ I.fp i = true ∧ u.OkS
variable {I a f}
attribute [local irreducible] okN okBack renOk checkL okH Tag.tagK TL.Un Lf.parts okF Im.lf FOneLane.Im.fdBatch Im.em Im.h Im.sf fmtT fmtK hw fdR after in
theorem ok_of {aL : AdL τ ρ} {row GC} (n : I.ns = 0 ∧ 0 < I.nf) (o : tasks (parts I a aL row GC (t1 I a f)) = true) : Ok1 I a f := by
  simp only [parts, partsB, lay, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, List.not_mem_nil, false_implies, implies_true, and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at o
  obtain ⟨⟨⟨⟨o0, o1⟩, o2, o3, ⟨⟨l1, l2⟩, l3⟩, l4⟩, o5⟩, o6⟩ := o
  exact ⟨n, o0.resolve_left (by omega), o1.resolve_left (by omega), o2, ⟨_, _, o3⟩, ModelParams.regd (t1 I a f).fd (t1 I a f).inj id Function.injective_id (t1 I a f).ro (t1 I a f).tbl (l := [0]) ⟨l4.2.2.2.1, l4.2.2.2.2.1, l4.2.2.2.2.2, by simp⟩ l1 (List.forall_mem_singleton.2 l2) ⟨_, _, l3⟩,
    ⟨l4.1, l4.2.1, l4.2.2.1⟩, Lf.ok_of rfl o5, fun i l => have y := okF_of rfl rfl rfl (o6 i l).2; have z := okF_fp (o6 i l).2; ⟨(o6 i l).1, y.1, z, y.2 z⟩⟩
theorem rows_wf {t : TL} {d h S g} {x : _root_.Fin (t.n + 1)} (r : let u := wf t d h; u.Rows (u.vk x) (u.la x) S (u.lz (u.vk x) (u.la x) (u.em x) g)) : t.Rows (t.vk x) (t.la x) S (t.lz (t.vk x) (t.la x) (t.em x) g) := r
theorem liftTop {t : TL} {d i} (fd id skip) {u : TopL} {x : _root_.Fin (t.n + 1)} {h sf s} {A : Adv σ} (top : u.Ok) (n0 : 4 ≤ u.f.X) (n1 : 11 ≤ u.f.tab) (n3 : let k := (wf t d i).vk x; k.ni = 2 ∧ k.f.ns = k.ni * 2 ^ (k.f.gg + 4))
    (n4 : t.la x 1 ≠ t.la x 0) (n5 : t.ns x = 2 * 2 ^ u.lb) (e1 : u.P = t.T u.f.tab) (e2 : u.P.view = t.VT) (R : Regd (wf t d i).NN (wf t d i).VT ((wf t d i).kid x)) (ck : checkL u.P A s ((wf t d i).kid x) ((wf t d i).fd x) h u.la sf = true)
    {fp : Bool} (hf : fp = true) (os : u.OkS) : LawNoDown t (liftD fd id skip u (t.la x) t.tv x fp) (t.liftS u x h sf fp) :=
  lift2 (t := t) (N := (wf t d i).NN) _ _ _ top n0 n1 n3.1 n4 n5 rfl ⟨2 ^ ((t.vk x).f.gg + 3), by have : t.ns x = (t.vk x).ni * 2 ^ ((t.vk x).f.gg + 4) := n3.2; rw [show (t.vk x).ni = 2 from n3.1, pow_succ] at this; omega⟩ e1 (e2 ▸ R) rfl ck hf os
/-- the first index of wf t, read as the first index of t -/
theorem zero_wf {t : TL} {d i} (P : ∀ t : TL, _root_.Fin (t.n + 1) → Prop) (h : P (wf t d i) 0) : P (wf t d i) (0 : _root_.Fin (t.n + 1)) := h
theorem n0 : (t1 I a f).n < 2 ^ 16 := show 0 < _ by norm_num
section
variable (o : Ok1 I a f)
include o
attribute [local irreducible] fmtT fmtK liftD liftS hw FOneLane.Im.fdBatch Im.em Im.h Im.sf checkL Fmt.refMS fp Im.lf TL.Un Fmt.refML fdR in
theorem lawGap (i : _root_.Fin I.nf) : LawNoDown (I.t0 a f) (I.gd (I.t0 a f).tv i) (I.gs a f i) := by
  have t : I.top i = true := decide_eq_true (o.top.1 ▸ Nat.zero_le _)
  unfold Im.gd gs; dsimp only; rw [if_pos t, if_pos t]
  refine (congrArg (LawNoDown (I.t0 a f) · _) (tl_eq (P := I.R.P) (P' := (I.t0 a f).T 15) rfl _ (a.lv (1 + i)) _ _ _)).mpr ?_
  obtain ⟨_, _, c⟩ := o.txt; have y := o.fm i i.2; have u := o.un.2
  exact liftTop (x := 0) _ _ _ y.2.1 y.1 (show 11 ≤ 15 by omega) (zero_wf (fun t x => let k := t.vk x; k.ni = 2 ∧ k.f.ns = k.ni * 2 ^ (k.f.gg + 4)) u) one_ne_zero rfl rfl rfl
    (zero_wf (fun t x => Regd t.NN t.VT (t.kid x)) o.reg) (zero_wf (fun t x => checkL _ _ _ (t.kid x) (t.fd x) _ _ _ = true) c) y.2.2.1 y.2.2.2
attribute [local irreducible] opOk okBack sym heads Im.lf FOneLane.Im.fdBatch Im.em Im.h fdR in
theorem both : let t := I.tLanes a f; (∀ L q B, (I.cli L q).Runs B true → (t1 I a f).Pass B 0 (wds L) ∧ 2 * L.length = I.nb ∧ (t.vk 0).ni = 2) ∧
    ∀ i B m, (I.gs a f i).Mid B m → ∃ L, wds L = m.2 ∧ (I.cli L (I.cutc m.1)).Runs B true := by
  refine ⟨fun L q B r => ?_, fun i B m r => ?_⟩
  · obtain ⟨u, r⟩ := gd_ok r; have b : (t1 I a f).bat 0 = true := decide_eq_true u.1
    obtain ⟨_, _, _, a1, a2, a3⟩ := node_acc (x := 0) o.reg rfl o.op ((wds_len L).trans u.2) ((sl_iff _).1 r)
    exact ⟨⟨b, _, 0, fun _ _ _ _ => rfl, _, _, _, a1, a2, a3.slice fun g e => by rw [if_pos e]⟩, u.2, o.un.2.1⟩
  · have u : I.ns < I.nf := o.top.1 ▸ o.top.2
    unfold gs at r; dsimp only at r; rw [if_pos (show I.top i = true from decide_eq_true (o.top.1 ▸ Nat.zero_le _))] at r
    have k1 := o.op; have k2 := o.bk; obtain ⟨_, _, k3⟩ := o.txt
    simp only [okN, checkL, Bool.and_eq_true, Option.any_eq_true, List.isEmpty_iff] at k1 k3
    obtain ⟨k0, X, e, -⟩ := k1
    have O : Ok (fun g => if g.1.ct.d = LF then B g else RealB g) ((I.t0 a f).T 15).tb (fun _ _ => 0) _ _ := tb_ok k3.1.1.1.1 m.1 0 r.1 (by simp [Prog.Tru, k3.1.1.1.2]) r.2.1
    obtain ⟨l, q⟩ := node_back (tv' := fun _ _ => 0) O (fun n e => by simp [wd, e]) k0 k2 e
    obtain ⟨L, j⟩ := FOneLane.Im.wds_ex _ _ ((List.length_map ..).trans l)
    exact ⟨L, by rw [j, r.2.2, sf, e]; rfl, by rw [cli, GSeal.ImagePinning.gd, if_pos ⟨u, by rw [← wds_len, j, List.length_map, l]⟩, j]; exact (sl_iff _).2 q⟩
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h gs fdR in
theorem met {x : (I.tLanes a f).St} {g W} (k : FitLanes _ ((I.tLanes a f).gd x.i) (I.gs a f x.i) x.n x.L g W) (b) : ∃ (L : TLanes.Lv) (V : List _),
    ((L.length ≤ x.L.length ∧ ∀ y ∈ L, (∃ z ∈ (I.tLanes a f).its x, (I.gs a f x.i).R x.n x.L z y.1) ∧ ∃ J, y.2 = g J) ∧ V.length ≤ x.L.length ∧ ∀ v ∈ V, ∃ J, (wds v.1, v.2) = ((W J).2, I.cutc (W J).1)) ∧
    I.claim (fun y => (I.tLanes a f).EvBase RealK L y ∨ I.EvC RealB V y) (x.i, x.nt, x.L, b) := by
  have n : (((I.tLanes a f).its x).map fun _ => 1).sum ≤ x.L.length := by rw [List.map_const', List.sum_replicate]; simp [TLanes.its, GD.its]
  choose u r k using k
  obtain ⟨L, a1, a2, a3⟩ := TShort.pool (A := fun y => ∃ m J, (u y m).1 < (I.tLanes a f).nL ∧ ((I.tLanes a f).lf (u y m).1).Row RealK (u y m).2 (g J)) (P := fun y : SliceQuantum.Ty × _ => (∃ z ∈ (I.tLanes a f).its x, (I.gs a f x.i).R x.n x.L z y.1) ∧ ∃ J, y.2 = g J)
    (R := fun y l => ∀ m, (I.tLanes a f).EvBase RealK l (u y m)) (fun _ => 1) (fun y ⟨m, J, v, w⟩ => ⟨[(_, _)], le_rfl, List.forall_mem_singleton.2 ⟨⟨_, m, r _ m⟩, J, rfl⟩, fun _ s _ => ⟨v, _, s (.head _), w⟩⟩) ((I.tLanes a f).its x)
  obtain ⟨V, b1, b2, b3⟩ := TShort.pool (A := fun y => ∃ m J, (I.gs a f x.i).Mid RealB (W J) ∧ (I.tLanes a f).Cov ((I.tLanes a f).gd x.i).ch (W J).2 (u y m)) (P := fun v : List Dg × ByteArray => ∃ J, (wds v.1, v.2) = ((W J).2, I.cutc (W J).1))
    (R := fun y l => ∀ m, I.EvC RealB l (u y m)) (fun _ => 1) (fun y ⟨m, J, v, j, c, e⟩ => by
      obtain ⟨L, q, r⟩ := (both o).2 _ _ _ v; have w := ((both o).1 _ _ _ r).2
      have : j < L.length := by change _ < I.nb at c; omega
      exact ⟨[(L, _)], le_rfl, List.forall_mem_singleton.2 ⟨J, Prod.ext q rfl⟩, fun l s _ => e ▸ ⟨_, s (.head _), r, j, by rw [← q, item_get (List.getElem?_eq_getElem this), List.getElem?_eq_getElem], w.2 ▸ rfl⟩⟩) ((I.tLanes a f).its x)
  exact ⟨L, V, ⟨⟨a1.trans n, a2⟩, b1.trans n, b2⟩, cl_claim fun y m => ⟨_, r y m, (k y m).imp (fun ⟨v, J, w⟩ => a3 _ (List.Subset.refl _) y m ⟨m, J, v, w⟩ m) fun ⟨J, _, w⟩ => b3 _ (List.Subset.refl _) y m ⟨m, J, w⟩ m⟩⟩
variable (r : Rf ((t1 I a f).vk 0)) in
/-- batches that pass on logged calls of BLAKE3's cipher decode to lanes that meet the rows of both programs on true calls of Keccak-f -/
def DownH (D : (t1 I a f).toBt.Lg) : Prop := let t := I.tLanes a f; ∀ V : List (List Dg × ByteArray), ∃ L : TLanes.Lv, L.length ≤ V.length * I.nb ∧
  (∀ y ∈ L, ∃ v ∈ V, ∃ g J, r.Dec D g ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) g J)) ∧ ∀ y, I.EvC (prim (t1 I a f).π (· ∈ D)) V y → t.EvBase RealK L y
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h fdR in
theorem downH {r : Rf ((t1 I a f).vk 0)} {D} (k : r.Know D) : DownH r D := fun V => by
  refine (TShort.pool (A := fun v => v ∈ V ∧ (I.cli v.1 v.2).Runs (prim (t1 I a f).π (· ∈ D)) true) (R := fun v l => ∀ J < v.1.length, (I.tLanes a f).EvBase RealK l (J % 2, item (wds v.1) J)) (fun _ => I.nb) (fun v r => ?_) V).imp fun L x => ⟨by simpa using x.1, x.2.1, ?_⟩
  · obtain ⟨p, l, n⟩ := (both o).1 _ _ _ r.2; obtain ⟨g, d, w⟩ := k _ p
    refine ⟨(List.range _).map fun J => ((J % 2, item (wds v.1) J), _), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨v, r.1, g, J, d, rfl⟩, fun _ i J m => ?_⟩
    have := rows_wf (t := (I.tLanes a f).toTL) (x := 0) w J (show _ < I.nb by omega); rw [n] at this
    exact ⟨this.1, _, i (List.mem_map_of_mem (List.mem_range.2 (by omega))), this.2⟩
  · rintro ⟨_, y⟩ ⟨v, m, r, J, e, rfl⟩
    exact (show _ = y from item_get e) ▸ x.2.2 _ (List.Subset.refl _) v m ⟨m, r⟩ J (List.getElem?_eq_some_iff.1 e).1
end
variable (adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF))
/-- the images that pass -/
@[reducible] noncomputable def fam1 : Fam2 where
  ι := {m : ByteArray // m.size < 2 ^ 37 ∧ Ok1 (opn m) (adv m).1 (pinF (opn m) (adv m).2)}
  m := (·.1)
  inj := Subtype.val_injective
  sz i := i.2.1.trans (by norm_num)
  t i := (opn i.1).tLanes (adv i.1).1 (pinF (opn i.1) (adv i.1).2)
  s i := (opn i.1).gs (adv i.1).1 (pinF (opn i.1) (adv i.1).2)
  ok i := lawGap i.2.2
  one _ _ _ := (gd_fd ..).trans (gd_fd ..).symm
variable {adv} (i : (fam1 adv).ι)
def Got (D : TShort.LgShort) (e : Ob) (L : TLanes.Lv) (V : List (List Dg × ByteArray)) : Prop := ∃ (x : ((fam1 adv).t i).St) (f W : _), (x.i.1, x.nt, x.L, x.ep) = (e.1, e.2.1, e.2.2.1, GSeal.ImagePinning.d32 e.2.2.2 0) ∧ (fam1 adv).Dec D ⟨i, x⟩ f W ∧
  (L.length ≤ x.L.length ∧ ∀ y ∈ L, (∃ z ∈ ((fam1 adv).t i).its x, ((fam1 adv).s i x.i).R x.n x.L z y.1) ∧ ∃ J, y.2 = f J) ∧ V.length ≤ x.L.length ∧ ∀ v ∈ V, ∃ J, (wds v.1, v.2) = ((W J).2, (opn i.1).cutc (W J).1)
variable (adv) in
/-- any image, opened by calls in D; a top that passes decodes to batches on bytes that pass the image's OWN batch check under real BLAKE3 -/
def DownG (D : TShort.LgShort) : Prop := ∀ (i : (fam1 adv).ι) ptr pa e, (chkAt i.1 ptr pa e).Runs (GSeal.prim (· ∈ D)) true → ∃ L V, Got i D e L V ∧ (opn i.1).claim (fun y => ((fam1 adv).t i).EvBase RealK L y ∨ (opn i.1).EvC RealB V y) e
abbrev tH : TL := t1 (opn i.1) (adv i.1).1 (pinF (opn i.1) (adv i.1).2)
noncomputable abbrev lV : Lf := ((fam1 adv).t i).lf 0
/-- lanes that meet V's rows on logged calls of Keccak-f decode to a witness of V's cell -/
def DownK (D : (lV i).Lg) : Prop := ∀ y ln, (lV i).Row (FamilyFormats.prim _ (· ∈ D)) y ln → ∃ w, Lf.Dec i.2.2.lf D w ∧ Cel (opn i.1) 0 y w
theorem hJ : (tH i).π.J + 1 ≤ 2 ^ 40 := hJ1 n0
omit i
attribute [local irreducible] opn tLanes gs pinF Im.chk Im.pre in
theorem downG {D} (k : (fam1 adv).Know D) : DownG adv D := fun i _ _ ⟨_, _, _, b⟩ r => by
  obtain ⟨x, e, tr, w, u, v⟩ := k i _ _ (fun _ => chk_ep (c := (fam1 adv).M.cv i) i.2.2.ren) r
  obtain ⟨L, V, p, q⟩ := met i.2.2 v b; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, e⟩ := e
  exact ⟨L, V, ⟨x, _, _, by rw [e], ⟨tr, w, u, rfl, rfl⟩, p⟩, q⟩
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em fdR in
theorem tb1' {I : Im} {a : ListProofImage.Ad σ} {f} : ∀ x l r, (t1 I a f).tbl x l = .inr r → l = 1 := fun _ _ _ => ModelParams.tb1_one (rk := 1) (dp := fun l => (a.tbl 0 l).elim id id)
attribute [local irreducible] TL.gU ReferenceVerifier.agree shp Im.lf FOneLane.Im.fdBatch Im.em fdR in
theorem okA_el {I : Im} {a : ListProofImage.Ad σ} {f r} (o : okA I a f r = true) : let t := t1 I a (pinF I f); let k := t.vk 0
    k.GoodU (q0 k.f) k.f.lv.tail (t.lv 0).1 (t.lv 0).2 ∧ agree t.VT a.vid 1 a.ptr (a.V 0 (r k)) (t.ns 0) 1024 0 (t.body 0) (r k) = true ∧ shp (t.ns 0) (r k) = true := by
  simp only [okA, Bool.and_eq_true] at o; exact ⟨gU_ok rfl o.1.1, o.1.2, o.2⟩
attribute [local irreducible] opn gs tLanes t1 pinF Cel Im.chk Im.pre chkAt parts okA in
theorem OneFin : let F := fam1 adv
    (∀ m (aL : AdL τ ρ) row GC pin, okW (opn m) (adv m).1 (adv m).2 aL row GC pin = true → fdOf gB m = pin ∧ ∃ i : F.ι, i.1 = m) ∧
    (∀ Q, GSeal.ideal.Rare (¬ DownG adv ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧
    (∀ (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] (T : ℕ), QG Hs T (¬ DownG adv ·) (8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256))) ∧
    ∀ i : F.ι, let I := opn i.1; let t := F.t i; let π := (tH i).π
      (∀ D0 Q, ∀ ω ∈ (lV i).I.con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf (lV i).κ e.1) → D0.card + Q ≤ 2 ^ 130 → (lV i).I.Rare (¬ DownK i ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132) + 3 / 4 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      (∀ ptr pa lf ev DK, (I.block (I.pre ptr pa) lf ev).run gB = true → DownK i DK → ∀ b, (0, b) ∈ lf → (∀ c ∈ (I.leaf (0, b)).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim _ (· ∈ DK)) c) → ∃ w, Lf.Dec i.2.2.lf DK w ∧ Cel I 0 (itemB b) w) ∧
      ∀ r : Rf ((tH i).vk 0), (∀ g, okA I (adv i.1).1 (adv i.1).2 g = true → g ((tH i).vk 0) = r.ref → ∀ D0 Q, (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero π e) → ¬ (sig π).Col (· ∈ D0) → D0.card + Q ≤ 2 ^ 130 →
        (ideal π (hJ i)).Rare (¬ DownH r ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).run gB = true → ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → DownG adv DG → ∃ L V, Got i DG e L V ∧
        ∀ DH, (∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, prim π (· ∈ DH) c) → DownH r DH → ∃ L' : TLanes.Lv, L'.length ≤ V.length * I.nb ∧
          (∀ y ∈ L', ∃ v ∈ V, ∃ f J, r.Dec DH f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧
          ∀ DK, (∀ y ∈ L ++ L', y.1.1 = 0 → ∀ c < (lV i).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.prim _ (· ∈ DK) (KeccakPrograms.gate y.2 c)) → DownK i DK →
            I.claim (fun y => t.EvBase RealK (L ++ L') y ∧ (y.1 = 0 → ∃ w, Lf.Dec i.2.2.lf DK w ∧ Cel I 0 y.2 w)) e := by
  refine ⟨fun m aL row GC pin o => ?_, fun Q => Ideal.rare _ (fun _ => mt downG) fun A a => Ideal.PrC_empty .. ▸ Fam2.stepG _ A a, fun _ _ _ _ => Fam2.qg _ fun _ => mt downG, fun i => ?_⟩
  · obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have u := of_decide_eq_true u
    exact ⟨by rw [← u.2.1]; unfold opn; rfl, ⟨m, by have := u.1; unfold opn at this; exact this, ok_of u.2.2 v⟩, rfl⟩
  refine ⟨fun _ _ _ a b c => Ideal.rare _ (fun _ => mt fun k => ?_) (knowSetup Lf.hK rfl rfl (N := (lV i).N) (fun _ => Lf.safe i.2.2.lf) a b c), fun ptr pa lf ev DK r k b m c => ?_,
    fun r => ⟨fun g o e _ _ a b c => Ideal.rare _ (fun _ => mt (downH i.2.2)) (stepH1 (e ▸ (okA_el o).2.1) (e ▸ (okA_el o).2.2) n0 tb1' i.2.2.un.1 i.2.2.un.2.2 a b c), fun ptr pa lf ev r e m DG c k => ?_⟩⟩
  · simpa only [DownK, Lf.Know, cel] using Lf.know i.2.2.lf k
  · obtain ⟨x, -⟩ := gd_ok (r ▸ run_runs gB _)
    have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x _ m)
    obtain ⟨_, u⟩ := row_of (l := lV i) (kp_eq _ 0 two_pos).2 ((show ((opn i.1).leaf (0, b)).run KeccakPerm.kL = true from y.2) ▸ OP.runs_of_calls _ _ c)
    exact k _ _ u
  refine (k i ptr pa e ((chkAt_eq i.2.1).trans (run_of (chks_run _ _ (gd_ok (r ▸ run_runs gB _)).2 e m)) ▸ OP.runs_of_calls _ _ c)).imp fun L => .imp fun V g => ⟨g.1, fun DH u d => (d V).imp fun L' x => ⟨x.1, x.2.1, fun DK w k => g.2.mono fun y q => ?_⟩⟩
  obtain ⟨l, _, p, r⟩ : ((fam1 adv).t i).EvBase RealK (L ++ L') y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := x.2.2 y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (u a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  refine ⟨⟨l, _, p, r⟩, fun z => ?_⟩
  rw [z] at r; exact k _ _ ⟨r.1, fun i n => w _ p z i n (r.2 i n)⟩
/-- the plain text meets the premise -/
theorem plain (i : (fam1 adv).ι) (o : okR (opn i.1) (adv i.1).1 (adv i.1).2 = true) : ∃ r : Rf ((tH i).vk 0), ((tH i).vk 0).ref = r.ref := ⟨.plain (okA_el o).1, rfl⟩
#print axioms OneFin
#print axioms plain
end TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
