import WordProgramProof.TowerProfile
import WordProgramProof.OneWorldTheft
import WordProgramProof.HashSignerUnforgeability
import WordProgramProof.ShutDevicePressed
import WordProgramProof.Binder
/-! THEFT AND BINDING under the seal: the step with honest devices and hosts inside; a shut member has PRESSED, a shut host has signed this form. -/
set_option maxRecDepth 20000
namespace TowerProofs.SlotPrograms
open SliceQuantum Leaf
variable {V S : Lf} {k : Lk} {R : Rx} {r lb} {ι Key Rq : Type} {v : V.Ok} {o : OkS V S k R.toRw r lb} (lab : Rq → Rows.D) (key : (ℕ → TowerField.K) → Key) (a : ι → Key) (U : List (ι × Rq)) (L : List ι)
variable (R k) in
/-- the row passes on the attacker's calls D0; x is decoded from all calls D, meets the relation and holds no shut key that never signed s -/
def RowU (D D0 : Finset (Ent R.κ)) (w s c c' : Dg) (x : ℕ → TowerField.K) : Prop := let u := s.l ++ c.l ++ c'.l ++ w.l; (R.Pass D0 u k.PR ∧ x = R.dec D0 D u) ∧ R.Rel x (pubR c c') ∧ Unf lab key a U L (lab4 u) x
variable {lab key a U L}
attribute [local irreducible] Rx.dec Unf Lf.Dec in
theorem Good.dn2 {D0 D} (g : Good v o lab key ⟨a, U, L, D0, D⟩) : Dn2 v o S.Cell (RowU k R lab key a U L D D0) D0 D := ⟨fun y l u => g.2.1 y l ⟨u.1, fun j n z => (u.2 j n z).imp fun _ x => ⟨g.1 x.1, x.2⟩⟩, fun y ln ⟨⟨_, s⟩, c⟩ => by
  obtain ⟨⟨tx, u⟩, ⟨l, v, t⟩, w⟩ := Lk.sound o.lk s
  obtain ⟨z, p, q, m⟩ := g.2.2.1 _ l ⟨v.1, v.calls fun j n z => (c j n z).imp fun _ x => ⟨g.1 x.1, x.2⟩⟩
  replace m := fun i (j : i < 4) => m i (by omega) (j.trans_eq o.cid.2.1.symm)
  refine ⟨⟨k.c ln, tx, z, fun n => R.dec D0 D (y.l ++ (k.c ln n).l ++ (k.c ln (n + 1)).l ++ (k.c ln (r + 1)).l)⟩, u, ⟨p, q, (Leaf.D.ext (m 0 (by omega)) (m 1 (by omega)) (m 2 (by omega)) (m 3 (by omega))).trans t.symm⟩, fun n m => ?_⟩
  obtain ⟨_, f⟩ := w n m; obtain ⟨_, e⟩ := f.1
  have := g.2.2.2 _ ⟨rfl, _, _, e, f.calls c⟩
  exact ⟨⟨⟨rfl, _, _, e, f.calls c⟩, rfl⟩, pub12 _ _ _ _ ▸ this.1, this.2⟩⟩
open Classical LedgerRules.ChainCircuits
theorem dW_lab {x y : W4} {a b c : Dg} (e : wD x = lab4 ((encW y).l ++ a.l ++ b.l ++ c.l)) : x = y := congrArg dW e
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
variable (R) (net : UInt64) (chid : W4) (ι) [Fintype ι] (Y β α : Type) in
/-- THE STEP WITH DEVICES at margin x, for the good event E (asks, requests, leaks, all calls, the attacker's calls): asks, secrets and the function on the slice uniform, set-up calls Z given; κ = the devices' formats -/
def StepU (x : ℕ) (E : (ι → Rows.D × Rows.D) → List (ι × Σ _ : β, Req Y) → List ι → Finset (Ent R.κ) → Finset (Ent R.κ) → Prop) : Prop :=
  ∀ (κ : β → DevFormat R.κ Y) (l : ℕ), (∀ b, (κ b).Ok net chid l) → let G := sgnE net chid κ; let F := tkD net chid; ∀ (A : _ → GmN _ ι _ _ _ α) t q Q, G.Cap F A t q Q →
  ∀ Z, ∀ ω ∈ (FamilyFormats.ro R.κ).con Z, (∀ e ∈ Z, FamilyFormats.kind R.κ e.1 = 0 ∨ 5 < FamilyFormats.kind R.κ e.1) → Z.card + Q ≤ 2 ^ 130 →
  pr (fun z : (ι → _ × (Fin t → _)) × (FamilyFormats.ro R.κ).Ω => z.2 ∈ (FamilyFormats.ro R.κ).con Z ∧ ∃ y, (G.play F A z.1).run ((FamilyFormats.ro R.κ).ans z.2) = some y ∧ ¬ E (fun j => (z.1 j).1) y.2.1 y.2.2.1 ((FamilyFormats.ro R.κ).log z.2 (G.play F A z.1) Z) y.2.2.2) ≤
  (Q * (1 / 2 ^ (128 + x)) + 5 / 6 * (Z.card + Q) ^ 2 / 2 ^ 256 + Fintype.card ι * (t * (2 * q + t * l) * (1 / 2 ^ 512) + Q / 2 ^ 256)) * pr (· ∈ (FamilyFormats.ro R.κ).con Z)
attribute [local irreducible] Good Dn2 pr Sgn.play Sgn.Cap in
theorem stepU [Fintype ι] {net chid Y β α x n} (y : R.Keyed ∧ R.Head) (s : R.Safe x) (u : x ≤ 4 + V.nl.mx ∧ x ≤ 4 + S.nl.mx) :
    StepU R ι net chid Y β α x fun a U L D D0 => Dn2 v o S.Cell (RowU k R (wD ·.2.s) (keyE n) a U L D D0) D0 D := fun κ l p A t q Q h Z ω a b c =>
  have ⟨_, _, _, g⟩ := sgnE_ok rfl p
  (pr_mono fun _ => .imp_right (.imp fun _ => .imp_right (mt Good.dn2))).trans ((stepT v o (keyE n) g (by positivity) y s u h a b c).trans_eq (by rw [cardE]))
end TowerProofs.SlotPrograms
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
open TowerProofs.SlotPrograms hiding okP okF partsE step
variable {σ τ ρ ι Y β α : Type} [δ : DialE] {c : Cfg} (d : AdE) (a : ι → TowerProofs.Rows.D × TowerProofs.Rows.D) (U : List (ι × Σ _ : β, Req Y)) (L : List ι) (n : c.ts = 1) (h : c.ok = true)
/-- x is the ask of a shut device whose requests all have S -/
def Shut (x : W4 × W4) (S : W4 → Prop) : Prop := ∃ j ∉ L, x = (dW (a j).1, dW (a j).2) ∧ ∀ q, (j, q) ∈ U → S q.2.s
/-- units pinned as in EndN. SafeT for all holdings whose listed asks are shut and signed at presses only; EndBk for all hosts' cells whose binding keys are shut and signed the listed forms only -/
def EndU (ch : List (Blk W4 × List (Mt W4))) (uv : Asg → Fact W4 × Wit W4) (W : List Obj) : Prop := ∃ B ⊆ liftB (IE n) c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∃ X : List UE, X.length ≤ 2 * cellsN ch ∧
  (∀ x ∈ X, From ch d.L' d.o n uv W x ∧ TrueE c.nt c.chid c.r c.d (ME n h) x) ∧ (∀ B' (hon : Hon W4) as, B ⊆ B' → Tg B' → (NC (IE n).o.H (zero (IE n).o) B' → Fresh ch) → hon.Ok c.d (ME n h) →
    (∀ x ∈ as, Shut a U L x fun s => ∃ p ∈ hon.runs, p.1.2 = tkOf c.nt c.chid x ∧ p.2.2.tau = none ∧ sE n (cellQ (IE n).o c.P p.2.2) = s) → EndT c.nt c.chid c.r c.d (ME n h) QuadByteHash.p12 (lanes c.chid) X B' ch hon as) ∧
  ∀ bs : List Bnd, (∀ b ∈ bs, b.Ok c.nt c.chid (IE n).o c.d ∧ Shut a U L b.a fun s => ∃ y ∈ b.sg, sE n y = s) → EndBk c.nt c.chid c.r c.d (ME n h) X ch bs
variable {d a U L n}
attribute [local irreducible] EndE EndT EndBk Rx.dec Rx.Pass sOf lane TowerProofs.SlotPrograms.Prog.check in
theorem floorU {Ln ch st e uv W k s P cid D D0} (rl : c.r ≤ 12) (kr : P.check d.o (tagCv c.nt c.chid 201) = true) (y : NodeE (IE n) c.P c.Hs Ln (sE n) (HasTop (IE n) e) ch st)
    (kv : ∀ y, e true (encW y) → ∃ z v, ((0, z), .inl v) ∈ W ∧ VOk (IE n) c.P c.Hs c.Au y (uv v)) (ks : ∀ y, e false y → ∃ v, ((1, y), .inr v) ∈ W)
    (t : ∀ x e, ((1, encW (sE n x)), .inr e) ∈ W → let u := c.euOf d.L' d.o x e; u.OkL c.nt c.chid (IE n).o c.P c.r c.d ∧ c.P.ok (u.i.bk (val (IE n).o)) = true ∧ u.c c.r = cvOf c.nt c.chid (u.i.blocks (val (IE n).o)))
    (g : ∀ y e, ((1, y), .inr e) ∈ W → ∀ j < c.r, RowU k (rxOf s P cid) (wD ·.2.s) (keyE d.o) a U L D D0 (e.c (c.r + 1)) y (e.c j) (e.c (j + 1)) (e.x j)) : EndU d a U L n h ch uv W := by
  obtain ⟨B, b1, b2, X, x1, tr, d1, d2, nd, bt⟩ := floor0 (L := d.L') (o := d.o) (Q := fun u => u.Ok c.nt c.chid (IE n).o c.P c.r c.d ∧ c.P.ok (u.i.bk (val (IE n).o)) = true) h y kv fun x m =>
    have ⟨e, m⟩ := ks _ m; have ⟨p, q, b⟩ := t x e m; ⟨e, m, ⟨p.1, p.2, b, fun j l => rowRel.1 (TowerProofs.SlotPrograms.Prog.check_sound kr (g _ _ m j l).2.1), p.4⟩, q⟩
  have t1 : ∀ x ∈ X, From ch d.L' d.o n uv W x ∧ TrueE c.nt c.chid c.r c.d (ME n h) x := fun | (_, .inl _), m => tr _ m | (_, .inr _), m => ⟨(tr _ m).1, (tr _ m).2.1⟩
  have uf : ∀ {x S} z, Shut a U L x S → RowOn c.r X z x → S (sE n z) := fun z ⟨i, i1, p, i2⟩ ⟨_, _, t, y, j, l, o⟩ => by
    obtain ⟨_, -, -, -, e, e1, e2⟩ := (tr _ t).1
    refine by_contra fun z => (g _ _ e1 j l).2.2 i i1 (fun q v t => z (y ▸ dW_lab t ▸ i2 q v)) ?_
    rw [e2, p] at o; exact congrArg (fun x : W4 × W4 => (wD x.1, wD x.2)) o
  exact ⟨B, b1, b2, X, x1, t1, fun B' _ _ sb tg fr ho w => (main_E (c.ok_P h) readsL rl (fun _ => slot_tg ..) tg d1 d2 nd (fun x m => (t1 x m).2) (bt B' sb) fr ho).theft fun z x m => uf z (w x m),
    fun bs w => whole_K (F := ME n h) (c.ok_P h) readsL rl (fun _ _ m => (tr _ m).2) (bt B (Subset.refl _)) (fun b m => (w b m).1) fun b m z => uf z (w b m).2⟩
variable [Fintype ι] {m : ByteArray} {k : Lk} {aL : ℕ → AdL τ ρ} {kv : List TowerProofs.KeccakPrograms.HI} {pin : TowerProofs.Rows.D}
attribute [local irreducible] coreS coreW okE ThreeLevelTower.okE file cidR prOf shOf ChainS ChainW StepU Dn2 RowU mK EndU opn lfBind CelBind checkBind checkCWide checkC headE TowerProofs.SlotPrograms.Prog.check Im.tLanes OneAttackerJoin.t1 pinF
/-- END under the SEAL; the seal's and the child's steps are imageS_end's (i, n, h, s are unique) -/
theorem imageS_theft {adv : ByteArray → (ℕ → AdF) × Crt} (o : c.imageS m d (adv m).1 (adv m).2 aL k kv pin = true) : let b := file m "row"; let R := rxOf (shOf b) (prOf b) (cidR b); let W := RowU k R (wD ·.2.s) (keyE d.o)
    ∃ n h, ∃ i : (famS adv).ι, i.1 = m ∧ ∃ s : OkS (lV i) (lfBind (opn i.1) (adv i.1).1) k R.toRw c.r (labD c.nt c.chid δ.n),
    StepU R ι c.nt c.chid Y β α (min (mK (opn m)) (shOf b).x) (fun a U L D => DnS s (W a U L D) fun _ => D) ∧ ∀ a U L D, ChainS d s (W a U L D) (fun _ => D) n (EndU d a U L n h) := by
  obtain ⟨-, -, n, h, i, rfl, s, -⟩ := imageS_end o; obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; replace u := (Bool.and_eq_true_iff.1 u).2
  have w := u; unfold coreS at w; simp only [Bool.and_eq_true] at w
  refine ⟨n, h, i, rfl, s, ?_, fun _ _ _ _ => chainS u fun _ _ _ _ _ _ g t y => floorU h (partsBind w.1.2).2.1.2 w.1.1.2 y (fun _ => id) (fun _ => id) t fun _ _ m => (g _ m).2.2.2⟩
  unfold DnS; rw [← celBind _ (adv i.1).1]
  exact stepU (rx_head (by unfold shOf; exact le_rfl) _) ((okE_ok v).2.2.1.le (min_le_right ..)) ⟨(min_le_left ..).trans (mK_seal 0 two_pos), (min_le_left ..).trans (mx8 ..)⟩
/-- END on the tower; the steps, and the child's, are imageW_end's -/
theorem imageW_theft {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {row GC} (o : c.imageW m d (adv m).1 (adv m).2 aL row GC k kv pin = true) : let b := file m "row"; let R := rxOf (shOf b) (prOf b) (cidR b); let W := RowU k R (wD ·.2.s) (keyE d.o)
    ∃ n h, ∃ i : (OneAttackerJoin.fam1 adv).ι, i.1 = m ∧ ∃ (u : Gd i) (s : OkS (OneAttackerJoin.lV i) (lfBind (opn i.1) (adv i.1).2) k R.toRw c.r (labD c.nt c.chid δ.n)),
    StepU R ι c.nt c.chid Y β α (min (mK (opn m)) (shOf b).x) (fun a U L D => (stW s (W a U L D) fun _ => D).Dn) ∧ ∀ a U L D, ChainW d (.plain u) s (W a U L D) (fun _ => D) n (EndU d a U L n h) := by
  obtain ⟨-, -, n, h, i, rfl, z, s, -⟩ := imageW_end o; obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; replace u := (Bool.and_eq_true_iff.1 u).2
  have w := u; unfold coreW at w; simp only [Bool.and_eq_true] at w
  refine ⟨n, h, i, rfl, z, s, ?_, fun _ _ _ _ => chainW u fun _ _ _ _ _ _ g t y => floorU h (partsBind w.1.2).2.1.2 w.1.1.2 y (fun _ => id) (fun _ => id) t fun _ _ m => (g _ m).2.2.2⟩
  unfold stW; dsimp only; rw [← celBind _ (adv i.1).2]
  exact stepU (rx_head (by unfold shOf; exact le_rfl) _) ((ThreeLevelTower.okE_ok v).2.2.1.le (min_le_right ..)) ⟨(min_le_left ..).trans (mK_le 0 two_pos), (min_le_left ..).trans (mx8 ..)⟩
#print axioms imageS_theft
#print axioms imageW_theft
end CompiledCircuits.Cfg
