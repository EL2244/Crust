import TowerBytes.NoExtraSealRow
import WordProgramProof.FormSealedStep
/-! The end theorem under the seal for ANY program on lane 1 (FamS = Fam less the leaves), and the row profile with and without a link on it: seal > (V; S side). -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.SliceQuantum
open GSeal GSeal.ImagePinning AllImagesLog ReferenceVerifier SlotProgramsModel
structure FamS where
  ι : Type
  m : ι → ByteArray
  inj : Function.Injective m
  sz : ∀ i, (m i).size < 2 ^ 64
  t : ι → TLanes
  s : ∀ i, Fin (t i).m → GS
  run : ∀ i j ρ x, ∃ o, (cx0 1024 ((t i).gd j).tv ρ x).Run (s i j).p (((t i).gd j).ref ()) (x, o)
  one : ∀ i j k, ((t i).gd j).fd = ((t i).gd k).fd
namespace FamS
variable (F : FamS)
@[reducible] def M : FM where
  ι := F.ι
  N i := (F.t i).Nq
  img i := let n := ((F.m i).size + 95) / 96; lz n (F.m i) (lg n) 0
  ih i := lg (((F.m i).size + 95) / 96)
  fi i := fi (F.m i)
  fi0 _ _ := ⟨rfl, rfl⟩
  cv i x y _ := F.one i x.i y.i
  inj i j r e := by
    have z : (F.m i).size = (F.m j).size := by have := congrArg (·.m0.a.toNat) e; have := F.sz i; have := F.sz j; simp only [fi, nd, BitVec.toNat_ofNat] at *; omega
    refine ⟨by rw [z], by rw [z]; exact (lz_len _ _ _).1, fun e => F.inj (ByteArray.ext (Array.ext z fun k u v => ?_))⟩
    have w : k / 96 < ((F.m i).size + 95) / 96 := by have : k < (F.m i).size := u; omega
    rw [← z] at e
    have := lz_inj _ _ e k (by omega) (by have := le_lg (((F.m i).size + 95) / 96); omega) w
    generalize F.m i = b, F.m j = c at *; cases b; cases c; simpa [ByteArray.get!, u, v] using this
/-- the pass condition under the digest d -/
def PassAt (B : Rows.In × Rows.Out → Prop) (x : F.M.X) (d : Rows.D) : Prop := let t := F.t x.1; (t.gd x.2.i).adm x.2.n x.2.L ∧
  ∃ ρ, ∀ {γ : Type} (p : IOP _ _ _ γ) a, (cx0 1024 (t.gd x.2.i).tv ρ (t.Nq.stm x.2)).Run p ((t.gd x.2.i).ref ()) a → GSeal.Top B (t.Nq.at (F.M.cv x.1) d) x.2 p a
def p (x : F.M.X) : IOP (List TowerField.K) GSeal.Cell (List TowerField.K) (Σ x : F.M.X, List TowerField.K × (F.s x.1 x.2.i).O) := (F.s x.1 x.2.i).p.bind fun o => .ret ⟨x, o⟩
variable (Ψ : F.M.X → (ℕ → ℕ → TowerField.K) → Prop)
def GotX (D : TShort.LgShort) (x : F.M.X) : Prop := ∃ tr o, F.M.fmt.Acc (· ∈ D) x (F.M.ver F.p x) [] tr ⟨x, o⟩ ∧ Ψ x ((F.s x.1 x.2.i).lv ((F.t x.1).Nq.ins x.2 (F.M.fmt.tabs (· ∈ D) x tr)) o)
def KnowX (D : TShort.LgShort) : Prop := ∀ i (R : (F.t i).St → Prop) (c : Rows.D → P), (∀ d, (c d).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.PassAt (prim (· ∈ D)) ⟨i, x⟩ d) → (fdP (F.m i) c).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.GotX Ψ D ⟨i, x⟩
variable {F Ψ}
/-- G ideal, classical and quantum, for any property of the decoded tables that the trees give -/
theorem stepX {z : ℕ} (s : ∀ x : F.M.X, ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → (F.s x.1 x.2.i).p.Safe (1 / 2 ^ z) (fun T o => o.1 = (F.t x.1).Nq.stm x.2 → Ψ x ((F.s x.1 x.2.i).lv T o)) []) :
    (∀ (β : Type) (Q : ℕ) (A : OP _ _ β), (∀ ω, (A.calls (ideal.ans ω)).length ≤ Q) → ideal.Pr (fun ω => ¬ F.KnowX Ψ (ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ z) + Q ^ 2 / 2 ^ 257) ∧
    ∀ T, QGB T (¬ F.KnowX Ψ ·) (1 / 2 ^ z) := by
  have a : ∀ x, (F.p x).Safe (1 / 2 ^ z) (fun T a => ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 → Ψ x ((F.s x.1 x.2.i).lv T o)) [] := fun x => (IOP.safe_bind _ _ _).mpr <| by
    by_cases c : ((F.t x.1).gd x.2.i).adm x.2.n x.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) (s x c)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
  refine ⟨fun _ _ A q => (Ideal.Pr_mono _ fun _ => mt fun k i R c u r => ?_).trans (FM.knowM a (by positivity) A q), fun T => QGB.imp (P := (¬ F.M.Know F.p _ ·)) (FM.knowB a (by positivity) T) fun D => mt fun k i R c u r => ?_⟩
  all_goals
    obtain ⟨y, t, r⟩ := imgP_ok _ _ _ r
    cases r with | ask m r =>
    obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := F.run i x.i ρ ((F.t i).Nq.stm x)
    obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
    obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f a _ rfl rfl⟩
end FamS
end TowerProofs.SliceQuantum
namespace TowerProofs.SlotPrograms
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL ByteImages ByteImages.FTwoLanes ByteImages.FTwoLanes.Im
open Bt (RealK)
variable {τ ρ : Type} (I : Im) (f : ℕ → AdF) (c : Crt) (a : AdL τ ρ)
/-- 0 the table rows, 1-4 leaf V, 5.. the seals -/
def partsV : List (Unit → Bool) := let t := I.tX f; (fun _ => I.lfB) :: (t.lf 0).parts a ++ (List.range I.nf).map fun i _ => I.fmtX c t i
/-- okY less lane 1; hdSeal, disjSeal are read by no proof here -/
def okV (pin : Rows.D) : Bool := (I.fd = pin ∧ I.m.size < 2 ^ 37) && tasks (partsV I f c a)
/-- lane 1 with four further public words: L's cid, shape and circuit (sections 17, 18), the program of section 15 -/
def lfBind : Lf := let x := sec I.m 18; let s := (I.shpX 1).set 12 4; (lfOf I.S (sec I.m 17) { f 1 with sh := s, ex := x, pm := id, inst := id, zb := 0, cap := (nlOf s x).NB }).norm
def CelBind : Dg → (ℕ → TowerField.K) → Prop := (lfBind I fun _ => ⟨[], .empty, 0, 0, 0, [], fun _ _ => 0, id, id, 0, 0⟩).Cell
attribute [local irreducible] KeccakPrograms.ByteWires.cid sec hw in
theorem mx8 : mK I ≤ 4 + (lfBind I f).nl.mx := min_le_right ..
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid sec shpX in
theorem celBind : (lfBind I f).Cell = CelBind I := cell_eq rfl rfl rfl rfl rfl
theorem rowFromWords {I : Im} {f B y ln} (h : ((I.tSeal f).lf 1).Row B y ln) : (lfBind I f).Row B y ln := by
  have e : ((I.tSeal f).lf 1).KP = (lfBind I f).KP := (show _ = (I.kx 1).P by rw [lfX_eq _ one_lt_two]; rfl).trans (show I.S.P = _ from rfl)
  unfold Lf.Row at *; rwa [← e]
structure OkV (m : ByteArray) : Prop where
  sz : m.size < 2 ^ 37
  lf : (((FTwoLanes.opn m).tSeal f).lf 0).Ok
  fm : ∀ i < (FTwoLanes.opn m).nf, let I := FTwoLanes.opn m; let t := I.tX f; (SliceQuantum.Law t (I.gdX i) (I.gsX f c i) ∧ 4 ≤ I.su i 2) ∧
    ∀ n l, (I.gdX i).adm n l → (I.gsX f c i).p.Safe (1 / 2 ^ (128 + I.su i 2)) (fun T w => w.1 = fl ((I.gdX i).stm n l) → t.FitX n l ((I.gsX f c i).lv T w)) []
variable {f c a}
attribute [local irreducible] Lf.parts coreJ Un KeccakPrograms.Prog.lfOk KeccakPrograms.Prog.bdOk sealX tabD Vs.tvX Vs.refX lX lfX VO.Cm VO.Cs VO.Up sec KeccakPrograms.ByteWires.parse places fdOf pg FitX in
theorem okV_ok {m pin} (o : okV (FTwoLanes.opn m) f c a pin = true) : fdOf gB m = pin ∧ OkV f c m := by
  simp only [okV, partsV, tasks_iff, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨o1, o2, o4, o5⟩ := o
  refine ⟨o1.1, o1.2, Lf.ok_of rfl o4, fun i l => ?_⟩
  have := o5 i l; simp only [fmtX, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨a, d⟩, e, g⟩ := this
  have := sealX_law (a := (FTwoLanes.opn m).hd i (2 * (FTwoLanes.opn m).su i 6) (.inl c0, [])) ⟨fun w => ⟨(coreJ_of rfl rfl a).sx _ w, rfl⟩, d⟩ ⟨e, g, _, _, _, o2⟩
  rwa [show ((FTwoLanes.opn m).cX c i ((FTwoLanes.opn m).vX i)).2.2.2.map (·.1) = ((FTwoLanes.opn m).lX i ((FTwoLanes.opn m).vX i)).2.2.1 by simp [cX, Function.comp_def]] at this
variable (adv : ByteArray → (ℕ → AdF) × Crt)
/-- the images that pass okV with the advice adv -/
@[reducible] noncomputable def famS : FamS where
  ι := {m : ByteArray // OkV (adv m).1 (adv m).2 m}
  m := (·.1)
  inj := Subtype.val_injective
  sz i := i.2.sz.trans (by norm_num)
  t i := (FTwoLanes.opn i.1).tSeal (adv i.1).1
  s i j := (FTwoLanes.opn i.1).gsX (adv i.1).1 (adv i.1).2 j
  run i j := (i.2.fm j j.2).1.1.run
  one _ _ _ := rfl
variable {adv}
/-- a seal that passes on the log has lane tables, decoded from the log, that fit its list -/
def Down1 (i : (famS adv).ι) (D : TShort.LgShort) : Prop := ∀ ptr pa e, (chkX i.1 ptr pa e).Runs (GSeal.prim (· ∈ D)) true → ∃ (x : ((famS adv).t i).St) (g : _),
  (x.i.1, x.nt, x.L, x.ep) = (e.1, e.2.1, e.2.2.1, GSeal.ImagePinning.d32 e.2.2.2 0) ∧ (famS adv).GotX (fun _ => (· = g)) D ⟨i, x⟩ ∧ ((famS adv).t i).FitX x.n x.L g
variable (adv) in
def DownG (z : ℕ) (D : TShort.LgShort) : Prop := ∀ i : (famS adv).ι, z ≤ (FTwoLanes.opn i.1).mX → Down1 i D
attribute [local irreducible] FTwoLanes.opn gsX tX gdX mX su Im.chkSeal preX in
/-- stepGSeals: at the margin of the seals, one event for all images -/
theorem stepGSeals (z) : (∀ Q, GSeal.ideal.Rare (¬ DownG adv z ·) ∅ Q (Q * (1 / 2 ^ (128 + z)) + Q ^ 2 / 2 ^ 257)) ∧ ∀ T, QGB T (¬ DownG adv z ·) (1 / 2 ^ (128 + z)) := by
  have G := FamS.stepX (F := famS adv) (z := 128 + z) (Ψ := fun x g => z ≤ (FTwoLanes.opn x.1.1).mX → ((famS adv).t x.1).FitX x.2.n x.2.L g) fun x a => by
    by_cases c : z ≤ (FTwoLanes.opn x.1.1).mX
    · exact IOP.Safe.mono (epsX (Nat.add_le_add_left ((mX_le.1 c).2 _ x.2.i.2) _)) (fun _ _ _ y e _ => y e) ((x.1.2.fm _ x.2.i.2).2 _ _ a)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y _ a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
  have d : ∀ D, (famS adv).KnowX (fun x g => z ≤ (FTwoLanes.opn x.1.1).mX → ((famS adv).t x.1).FitX x.2.n x.2.L g) D → DownG adv z D := fun D k i u _ _ _ r =>
    have ⟨x, a, tr, o, b, c⟩ := k i _ _ (fun _ => chk_x (c := (famS adv).M.cv i)) r; ⟨x, _, a, ⟨tr, o, b, rfl⟩, c u⟩
  exact ⟨fun Q => Ideal.rare _ (fun D => mt (d D)) fun A a => Ideal.PrC_empty .. ▸ G.1 _ _ A a, fun T => (G.2 T).imp fun _ => mt (d _)⟩
variable (i : (famS adv).ι)
noncomputable abbrev lV : Lf := ((famS adv).t i).lf 0
noncomputable abbrev lS : Lf := ((famS adv).t i).lf 1
/-- calls on the slice are in the log D, the others in a plain record H -/
def Rec (D : (lV i).Lg) (H : List (KeccakPerm.S × KeccakPerm.S)) (g : KeccakPerm.S × KeccakPerm.S) : Prop := FamilyFormats.sl (FamilyFormats.prim (lV i).κ (· ∈ D)) g ∧ (¬ FamilyFormats.Sl g.1 → g ∈ H)
/-- V's witness for the word y under the anchor A -/
def WitV (D : (lV i).Lg) (y A : Dg) : Prop := ∃ w, Lf.Dec i.2.lf D w ∧ (FTwoLanes.opn i.1).CelX 0 y w ∧ d4 w 176 = A
/-- a block that passes, and logs that hold its calls and miss the two events, give V's witnesses and the evidence E behind every S word -/
def Chain (Dn : (lV i).Lg → Prop) (E : (lV i).Lg → List (KeccakPerm.S × KeccakPerm.S) → Dg → Prop) : Prop := let I := FTwoLanes.opn i.1; let t := (famS adv).t i
  ∀ ptr pa lf ev, (I.blockX I.kx (I.preX ptr pa) lf ev).run gB = true →
    (∀ DK H, Dn DK → ∀ b ∈ lf, (∀ c ∈ (leafSeal I.kx b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (Rec i DK H) c) → if b.1 = 0 then WitV i DK (itemB b.2) (ancB b.2) else E DK H (itemB b.2)) ∧
    ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkX i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → Down1 i DG → ∃ (x : t.St) (g : _), (x.i.1, x.nt, x.L) = (e.1, e.2.1, e.2.2.1) ∧ (famS adv).GotX (fun _ => (· = g)) DG ⟨i, x⟩ ∧
      ∀ DK H, (∀ J < 2 * x.n, ∀ c < (t.lf (J % 2)).KP.ncall, RealK (KeccakPrograms.gate (g J) c) → Rec i DK H (KeccakPrograms.gate (g J) c)) → Dn DK → claimX (WitV i DK) (E DK H) e
variable {i}
theorem Rec.sl {l : Lf} {D H y ln} (b : l.Row (Rec i D H) y ln) : l.Row (FamilyFormats.sl (FamilyFormats.prim (lV i).κ (· ∈ D))) y ln := ⟨b.1, fun j n => (b.2 j n).1⟩
attribute [local irreducible] FTwoLanes.opn tSeal CelX in
theorem witV {D H y ln} (k : KnowBlock i.2.lf D) (r : (lV i).Row (Rec i D H) y ln) : WitV i D y (anc ln) := by
  obtain ⟨w, a, b, x⟩ := k y ln (Rec.sl r)
  refine ⟨w, a, (celX two_pos).1 ▸ b, ?_⟩
  rw [(celX two_pos).2, xq4] at x
  rw [d4, x 0 (by omega) (by omega), x 1 (by omega) (by omega), x 2 (by omega) (by omega), x 3 (by omega) (by omega)]; rfl
attribute [local irreducible] FTwoLanes.opn gsX tX gdX CelX Im.chkSeal preX chkX WitV leafSeal kx KnowBlock Rec in
theorem chainSeal {Dn : (lV i).Lg → Prop} {E : _ → _ → _ → Prop} (h : ∀ D H, Dn D → ∀ y ln, (lS i).Row RealK y ln → (lS i).Row (Rec i D H) y ln → E D H y) : Chain i (fun D => KnowBlock i.2.lf D ∧ Dn D) E := by
  intro ptr pa lf ev r
  obtain ⟨x, r⟩ := gd_ok (r ▸ run_runs gB _)
  refine ⟨fun DK H k b m c => ?_, fun e m DG c k => ?_⟩
  · have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x b m); have l := of_decide_eq_true y.1
    obtain ⟨ln, u, v⟩ := leafSeal_row (f := (adv i.1).1) (B := fun g => RealK g ∧ Rec i DK H g) l (y.2 ▸ OP.runs_of_calls (B := KeccakPrograms.ByteWires.onL fun g => RealK g ∧ Rec i DK H g) _ _ fun z n => ⟨by rw [OP.calls_fn _ _ z n]; exact KeccakPerm.kL_f _, c z n⟩)
    obtain ⟨_ | _ | _, b⟩ := b
    exacts [v rfl ▸ witV k.1 ⟨u.1, fun j n => (u.2 j n).2⟩, h _ _ k.2 _ _ ⟨u.1, fun j n => (u.2 j n).1⟩ ⟨u.1, fun j n => (u.2 j n).2⟩, by omega]
  obtain ⟨x, g, a, b, z⟩ := k ptr pa e (by have z := OP.runs_of_calls _ _ c; rwa [show (chkX i.1 ptr pa e).run gB = true from (chkX_eq i.2.sz).trans (run_of (chksSeal_run _ r e m))] at z)
  obtain ⟨_, _, _, _⟩ := e; simp only [Prod.mk.injEq] at a; obtain ⟨rfl, rfl, rfl, -⟩ := a
  refine ⟨x, g, rfl, b, fun DK H u k J l y m => ?_⟩
  have n : x.L.length - x.nt = 2 * x.n := by have := x.len.1; rw [tSeal_k.2] at this; omega
  dsimp only at l m ⊢; rw [n] at l ⊢
  obtain ⟨p, q⟩ := z J l y m; have s : (((famS adv).t i).lf (J % 2)).Row (Rec i DK H) y (g J) := ⟨p.1, fun c v => u J l c v (p.2 c v)⟩
  split
  · exact ⟨_, q ‹_›, witV k.1 (by rwa [‹J % 2 = 0›] at s)⟩
  rw [show J % 2 = 1 by omega] at p s; exact h _ _ k.2 _ _ p s
variable (i) in
attribute [local irreducible] FTwoLanes.opn StepK Chain KnowBlock KeccakPrograms.ByteWires.cid sec hw kx in
/-- SUPPLY reads V alone, at V's margin, for ANY program on lane 1 -/
theorem aloneV : StepK (lV i) (mL (FTwoLanes.opn i.1) 0) (fun D => KnowBlock i.2.lf D ∧ True) ∧ Chain i (fun D => KnowBlock i.2.lf D ∧ True) fun _ _ _ => True :=
  ⟨(stepV i.2.lf (by rw [lfX_eq _ two_pos]; exact le_rfl)).imp fun _ z => ⟨z, trivial⟩, chainSeal fun _ _ _ _ _ _ _ => trivial⟩
variable {r : ℕ} {lab : List TowerField.K} {x : ℕ}
attribute [local irreducible] FTwoLanes.opn StepK Chain KnowBlock lfBind CelBind tSeal mK in
/-- END, the row profile: all three formats at margin x; V and L alone at theirs -/
theorem FinE {k} {R : Rx} (o : OkS (lV i) (lfBind (FTwoLanes.opn i.1) (adv i.1).1) k R.toRw r lab) : let C := CelBind (FTwoLanes.opn i.1); let Dn := fun (W : _ → _) D => KnowBlock i.2.lf D ∧ DownS o C (W D) D
    (∀ x ≤ mK (FTwoLanes.opn i.1), R.Safe x → StepK (lV i) x (Dn (RowW R))) ∧ StepK (lV i) (mK (FTwoLanes.opn i.1)) (Dn fun _ _ _ _ _ _ => True) ∧
    ∀ W, Chain i (Dn W) fun D H y => ∃ e : Ev, e.call lab ∈ H ∧ Face r lab (CelD o C D (e.c 0)) (W D (e.c (r + 1))) y e := by
  have m := And.intro (mK_seal (f := (adv i.1).1) (I := FTwoLanes.opn i.1) 0 two_pos) (mx8 (FTwoLanes.opn i.1) (adv i.1).1)
  rw [← celBind _ (adv i.1).1]
  exact ⟨fun x u s => stepE o i.2.lf ⟨u.trans m.1, u.trans m.2⟩ s, stepVL o i.2.lf m, fun W => chainSeal fun _ _ d _ _ a b => (d.faceB o (rowFromWords a) (Rec.sl (rowFromWords b)) (rowFromWords b).2).imp fun _ y => ⟨y.1.2 (sha_off _), y.2⟩⟩
attribute [local irreducible] FTwoLanes.opn StepK Chain KnowBlock KeccakPrograms.ByteWires.cid sec hw kx in
/-- END, rows without a link -/
theorem FinP {k z} {R : ℕ → Rx} (o : OkP (lV i) (lS i) k (fun n => (R n).toRw) r lab z) (s : ∀ n < r, (R n).Safe x) (u : x ≤ mL (FTwoLanes.opn i.1) 0) : let Dn := fun D => KnowBlock i.2.lf D ∧ DownP (lV i) (lS i) r lab z R D
    StepK (lV i) x Dn ∧ Chain i Dn fun D H y => ∃ e : EvP, (∀ n < r, (e.i r lab n, KeccakPerm.f (e.i r lab n)) ∈ H) ∧ FaceP r lab z (fun n => RowW (R n) D) y e :=
  ⟨stepP o i.2.lf s (by rw [lV, lfX_eq _ two_pos]; exact u), chainSeal fun _ _ d _ _ a b => (d.faceB a (Rec.sl b) b.2).imp fun _ y => ⟨fun n m => (y.1 n m).2 (shaJ_off _ _ _), y.2⟩⟩
#print axioms stepGSeals
#print axioms aloneV
#print axioms FinE
#print axioms FinP
end TowerProofs.SlotPrograms
