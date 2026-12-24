import WordProgramProof.SealedProfile
import WordProgramProof.GenericChain
import WordProgramProof.Tower
/-! THE TOWER, L with the binder: bytes > top > batch > (V; L, r rows, the SHA3 call) > V's hidden child > ledger, with and without the rows. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin CompiledCircuits.MaskedVerifierText
open TowerProofs.SlotPrograms (Ev Face file wpW shOf prOf cidR rxOf OkS Lk Rx labD lfBind CelBind CelD RowW DownS KnowBlock SetK)
open Leaf (Dg d4)
variable {σ τ ρ : Type} [δ : DialE] (c : Cfg) (m : ByteArray) (d : AdE)
def coreW (R : TowerProofs.SlotPrograms.Prog) : Bool := (c.headE m && R.check d.o (tagCv c.nt c.chid 201)) && c.checkBind (sec m 17) (sec m 18) d.p' d.L' d.x' && c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x d.μ d.g
/-- THE TEST; c, the dial and the pin are its parameters, all else is advice -/
def imageW (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (GC : List ℕ × List ℕ) (k : Lk) (kv : List TowerProofs.KeccakPrograms.HI) (pin : TowerProofs.Rows.D) : Bool := let b := file m "row"
  (d.o = (wpW b).getD 7 0 && c.coreW m d (prOf b)) && TowerProofs.SlotPrograms.ThreeLevelTower.okE c.r (opn m) a f aL row GC k kv pin c.nt c.chid δ.n
variable {c m} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (fam1 adv).ι)
def stG : StpGeneric (TowerProofs.Rows.In × TowerProofs.Rows.Out) (Ob × TLanes.Lv × Bs) := ⟨_, fun D => TowerProofs.GSeal.prim (· ∈ D), OneAttackerJoin.DownG adv, fun D x => OneAttackerJoin.Got i D x.1 x.2.1 x.2.2, fun _ => []⟩
abbrev Gd : Prop := let t := tH i; let v := t.vk 0; v.GoodU (q0 v.f) v.f.lv.tail (t.lv 0).1 (t.lv 0).2
variable {i} (r : Rf ((tH i).vk 0))
noncomputable def stH : StpGeneric (TowerProofs.Rows.In × TowerProofs.Rows.Out) (Bs × TLanes.Lv) := let t := (fam1 adv).t i; ⟨_, fun D => nH (TowerProofs.BlakeCipher.prim (tH i).π (· ∈ D)), OneAttackerJoin.DownU r, fun D x => x.2.length ≤ x.1.length * (opn i.1).nb ∧
  ∀ y ∈ x.2, ∃ v ∈ x.1, ∃ f j, r.Dec D f ∧ y = ((j % 2, Bt.item (wds v.1) j), t.lz (t.vk 0) (t.la 0) (t.em 0) f j), fun _ => []⟩
variable {k : Lk} {R : Rx} (s : OkS (lV i) (lfBind (opn i.1) (adv i.1).2) k R.toRw c.r (labD c.nt c.chid δ.n)) (Row : (lV i).Lg → Dg → Dg → Dg → Dg → Asg → Prop) (θ : (lV i).Lg → (lV i).Lg)
/-- StepK, as ObjS -/
def stW : StpGeneric (TowerProofs.KeccakPerm.S × TowerProofs.KeccakPerm.S) Obj := ⟨(lV i).Lg, fun D => TowerProofs.FamilyFormats.sl (TowerProofs.FamilyFormats.prim (lV i).κ (· ∈ D)), fun D => TowerProofs.SlotPrograms.Dn2 i.2.2.lf s (CelBind (opn i.1)) (Row D) D (θ D),
  fun D x => x.2.elim (fun w => x.1.1 = 0 ∧ Lf.Dec i.2.2.lf (θ D) w ∧ Cel (opn i.1) 0 x.1.2 w) fun e => x.1.1 = 1 ∧ Face c.r (labD c.nt c.chid δ.n) (CelD s (CelBind (opn i.1)) (θ D) (e.c 0)) (Row D (e.c (c.r + 1))) x.1.2 e,
  (·.2.elim (fun _ => []) fun e => [TowerProofs.SlotPrograms.shaIn (labD c.nt c.chid δ.n ++ (e.c 0).l ++ e.tx.l)])⟩
attribute [local irreducible] opn Im.gs Im.tLanes t1 pinF Cel chkAt Im.claim OneAttackerJoin.Got lfBind CelBind in
theorem lawW : LawGeneric i.1 ((fam1 adv).t i) (stG i) (stH r) (stW s Row θ) := ⟨i.2.1, nl2 _, fun _ l => (kp_eq _ _ l).2, fun _ d => d i, fun _ d V => (d V).imp fun _ x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ d => fun
  | 0, _, y, l, _, v => (d.1 y l v).elim fun w x => ⟨.inl w, ⟨rfl, x.1, cel _ 0 ▸ x.2.1⟩, nofun⟩
  | 1, _, y, z, u, v => have ⟨e, ⟨j, n, p, q⟩, x⟩ := d.2 y z (TowerProofs.SlotPrograms.ThreeLevelTower.rowFromGraded v)
    ⟨.inr e, ⟨rfl, by rw [TowerProofs.SlotPrograms.sha_eq_fast, TowerProofs.SlotPrograms.Fast.sha, ← p, ← show _ = _ from (TowerProofs.SlotPrograms.ThreeLevelTower.rowFromGraded u).2 j n]; exact q, x⟩, forall_mem_singleton.2
      (((TowerProofs.SlotPrograms.ThreeLevelTower.rowFromGraded (B := fun g => ∃ j < (((fam1 adv).t i).lf 1).KP.ncall, TowerProofs.KeccakPrograms.gate z j = g) ⟨u.1, fun j n => ⟨j, n, rfl⟩⟩).2 j n).imp fun _ t => ⟨t.1, ((congrArg _ t.2).trans p).symm⟩)⟩⟩
variable (n : c.ts = 1)
/-- bytes that the node accepts > four good logs > E -/
def ChainW (E : List (Blk W4 × List (Mt W4)) → (Asg → Fact W4 × Wit W4) → List Obj → Prop) : Prop := ∀ Ln, ChainGeneric (IE n) c.P c.Hs Ln (sE n) i.1 ((fam1 adv).t i) (stG i) (stH r) (stW s Row θ)
  fun ch W => LastGeneric i.1 (AllK c.chid) (c.dcK d.μ) W fun tb => E ch (c.rdV d tb) W
variable {d r s Row θ n}
attribute [local irreducible] checkBind checkP checkC sec opn Cel CelBind ChainGeneric EndL TowerProofs.SlotPrograms.Prog.check DecK VOk lfBind leafOf tagLift
theorem chainW {P E} (o : c.coreW i.1 d P = true) (k : ∀ D W ch st Ln uv, (∀ w ∈ W, (stW s Row θ).G D w) → (∀ x e, ((1, encW (sE n x)), .inr e) ∈ W → let u := c.euOf d.L' d.o x e
      u.OkL c.nt c.chid (IE n).o c.P c.r c.d ∧ c.P.ok (u.i.bk (val (IE n).o)) = true ∧ u.c c.r = cvOf c.nt c.chid (u.i.blocks (val (IE n).o))) →
      NodeE (IE n) c.P c.Hs Ln (sE n) (HasTop (IE n) fun b y => if b then ∃ z v, ((0, z), .inl v) ∈ W ∧ VOk (IE n) c.P c.Hs c.Au (decW y) (uv v) else ∃ e, ((1, y), .inr e) ∈ W) ch st → E ch uv W) :
    ChainW d r s Row θ n E := fun Ln => by
  simp only [coreW, headE, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at o; obtain ⟨⟨⟨⟨⟨-, o1⟩, o2⟩, -⟩, kl⟩, kv⟩ := o
  have F := fitInst n (partsBind kl).1 c.chid QuadByteHash.p12
  have x : c.checkP (cB i.1 true) (aB i.1 true).ex d.p d.L d.gh d.x = true := by unfold checkC at kv; simp only [Bool.and_eq_true, and_assoc] at kv; exact kv.1
  replace x := Rel.exact (Bool.and_eq_true_iff.1 (partsP F x).2.1).1
  refine chainGeneric o1 (by unfold opn; exact o2) (lawW r s Row θ) fun DK W ch st g y D p z => ?_
  have f : ∀ y w, ((0, y), .inl w) ∈ W → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec i.1 7) y w := fun y w u => by
    have t : Cel _ (if true then 0 else 1) _ _ := (g _ u).2.2
    rw [cel_leaf _ true x] at t; unfold leafOf at t; replace t := (cell_bytes x).1 t
    exact ⟨⟨t.one, fun b l => ⟨p y w u b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩
  choose! T t using fun w (u : Fill _ _ (d4 w 169) w) => kid_know n kv z (decW (d4 w 169)) w u
  refine ⟨T, fun y w u => (t w ⟨(f y w u).1, rfl⟩).1, k DK W ch st Ln _ g (fun x e u => ?_) (y.mono fun _ => .mono ?_)⟩
  · obtain ⟨-, p, q, -⟩ := g _ u; obtain ⟨q, v⟩ := celD_shows q; obtain ⟨_, q⟩ := celBind_tab (partsBind kl).2.2.1 q
    obtain ⟨⟨a, b⟩, w⟩ := link_sound_bind F kl q
    exact ⟨⟨a.1, a.2.1, congrArg decW ((show d4 e.w 176 = _ by unfold lfBind at v; exact v).symm.trans w), (congrArg decW p).trans (by rw [append_assoc]; rfl)⟩, b, a.2.2⟩
  rintro (_ | _) y ⟨w | w, u⟩
  exacts [(nomatch (g _ u).1), ⟨w, u⟩, ⟨_, w, u, by have := (t w ⟨(f _ w u).1, rfl⟩).2; rw [(f _ w u).2] at this; unfold rdV unitP; unfold unitP at this; exact this⟩, (nomatch (g _ u).1)]
attribute [local irreducible] coreW TowerProofs.SlotPrograms.ThreeLevelTower.okE file cidR prOf shOf TowerProofs.SlotPrograms.StepK ChainW KnowBlock DownS TowerProofs.SlotPrograms.Dn2 mK mH HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk HiddenChild.checkAsk EndN TL.StepH OneAttackerJoin.DownU OneAttackerJoin.DownG Im.tLanes t1 pinF in
theorem imageW_end {aL : ℕ → AdL τ ρ} {row GC kv pin} (o : c.imageW m d (adv m).1 (adv m).2 aL row GC k kv pin = true) : let b := file m "row"; let R := rxOf (shOf b) (prOf b) (cidR b); let J := opn m
    TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ (setB J = true ∧ SetK b J (cdP J 0)) ∧ ∃ n h, ∃ i : (fam1 adv).ι, i.1 = m ∧ ∃ (u : Gd i) (s : OkS (lV i) (lfBind (opn i.1) (adv i.1).2) k R.toRw c.r (labD c.nt c.chid δ.n)),
    ((∀ Q, TowerProofs.GSeal.ideal.Rare (¬ OneAttackerJoin.DownG adv ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧ ∀ T, QGB T (¬ OneAttackerJoin.DownG adv ·) (1 / 2 ^ 132)) ∧ TL.StepH (tH i) OneAttackerJoin.n0 (mH J) (OneAttackerJoin.DownU (.plain u)) ∧ RareQ (AllK c.chid) ∧
    (TowerProofs.SlotPrograms.StepK (lV i) (min (mK J) (shOf b).x) (stW s (RowW R ·) id).Dn ∧ ChainW d (.plain u) s (RowW R ·) id n fun ch uv W => EndN ch d.L' d.o n h uv W) ∧
    TowerProofs.SlotPrograms.StepK (lV i) (mK J) (stW s (fun _ _ _ _ _ _ => True) id).Dn ∧ ChainW d (.plain u) s (fun _ _ _ _ _ _ => True) id n (EndO d n h) := by
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; replace u := (Bool.and_eq_true_iff.1 u).2
  obtain ⟨p, q, f, -, i, rfl, ⟨z, j⟩, s⟩ := TowerProofs.SlotPrograms.ThreeLevelTower.okE_ok v
  have w := u; unfold coreW checkC checkP at w; simp only [Bool.and_eq_true, decide_eq_true_eq, cons.injEq] at w; obtain ⟨⟨⟨-, kr⟩, kl⟩, ⟨kv, a⟩, b⟩ := w
  replace b := (CompiledPolyTest.omOk_eq _).symm.trans b; have n := kv.1.1.1.1.2.1; obtain ⟨h, ⟨-, rl⟩, -⟩ := partsBind kl; have e := TowerProofs.SlotPrograms.ThreeLevelTower.FinE s
  exact ⟨p, ⟨q.1.1, q.2⟩, n, h, i, rfl, z, s, ⟨(OneFin (τ := τ) (ρ := ρ)).2.1, stepGGraded⟩, j,
    ⟨capC fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A e => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) a b l A e), HiddenChild.know_q (pk := c.chid) a b⟩, ⟨(e.1 _ (min_le_left ..) (f.le (min_le_right ..))).imp fun D => TowerProofs.SlotPrograms.dn2 D,
    chainW u fun D W _ _ _ _ g t y => floorN h rl y (fun _ => id) fun x ⟨e, m⟩ => have ⟨a, _, b⟩ := t x e m; ⟨e, m, a.1, a.2, b, fun j l => rowRel.1 (TowerProofs.SlotPrograms.Prog.check_sound kr ((g _ m).2.2.2 j l).2), a.4⟩⟩, e.2.1.imp fun D => TowerProofs.SlotPrograms.dn2 D,
    chainW u fun _ _ _ _ _ _ _ t y => floorO h rl y (fun _ => id) fun x ⟨e, m⟩ => ⟨e, m, (t x e m).1, (t x e m).2.1⟩⟩
#print axioms imageW_end
end CompiledCircuits.Cfg
