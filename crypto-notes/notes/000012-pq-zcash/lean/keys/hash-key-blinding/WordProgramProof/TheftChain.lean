import WordProgramProof.RowProfileImage
import WordProgramProof.OneWorldTheft
import WordProgramProof.HashSignerUnforgeability
import WordProgramProof.ShutDevicePressed
/-! THEFT: the step stK with the honest devices inside; the chain ends in SafeT, where a shut device has PRESSED. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
theorem DownGeneric.with {Ω m t g h} {k : StpGeneric _ (TowerProofs.SliceQuantum.Ty × Ω)} {ptr pa cut A Φ Φ'} (i : ∀ D W, (∀ w ∈ W, k.G D w) → Φ W → Φ' W) (d : DownGeneric m t g h k ptr pa cut A Φ) : DownGeneric m t g h k ptr pa cut A Φ' := fun DG a b => (d DG a b).imp fun _ x => ⟨x.1, x.2.1,
  fun DH a b => (x.2.2 DH a b).imp fun _ x => ⟨x.1, fun DK a b c => (x.2 DK a b c).imp fun _ x => ⟨x.1, x.2.1, i _ _ (fun w m => (x.2.1 w m).1) x.2.2⟩⟩⟩
namespace Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.SlotPrograms hiding okP okF partsE step
variable {σ τ ρ ι Y β : Type} {c : Cfg} {k : Lk} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {i : (fam1 adv).ι} (r : Rf ((tH i).vk 0)) (b : ByteArray)
  (s : OkS (lV i) (((fam1 adv).t i).lf 1) k (rxOf (shOf b) (prOf b) (cidR b)).toRw c.r (label c.nt c.chid)) (d : AdE) (a : ι → TowerProofs.Rows.D × TowerProofs.Rows.D) (U : List (ι × Σ _ : β, Req Y)) (L : List ι)
/-- the step stK in the world with asks a, requests U, leaked devices L; a log = the attacker's calls, all calls -/
noncomputable def stT := c.stK i.1 (prOf b) (fun D : Finset (Ent (rxOf (shOf b) (prOf b) (cidR b)).κ) × Finset (Ent (rxOf (shOf b) (prOf b) (cidR b)).κ) => TowerProofs.FamilyFormats.prim _ (· ∈ D.1))
  (fun D => TowerProofs.SlotPrograms.Good i.2.2.lf s (wD ·.2.s) (keyE d.o) ⟨a, U, L, D.1, D.2⟩) (Lf.Dec i.2.2.lf ·.2) (Lf.Dec s.L ·.2) fun D w y u v x =>
    ((rxOf (shOf b) (prOf b) (cidR b)).Pass D.1 (y.l ++ u.l ++ v.l ++ w.l) k.PR ∧ x = (rxOf (shOf b) (prOf b) (cidR b)).dec D.1 D.2 (y.l ++ u.l ++ v.l ++ w.l)) ∧ Unf (wD ·.2.s) (keyE d.o) a U L (wD (decW y)) x
attribute [local irreducible] opn Im.gs Im.tLanes t1 pinF Cel cidR prOf shOf chkAt Im.claim OneAttackerJoin.Got Rx.dec Unf Lf.Dec in
theorem lawT : LawGeneric i.1 ((fam1 adv).t i) (stG i) (stH r) (stT b s d a U L) := have l := lawE r b s; ⟨l.sz, l.nl, l.kp, l.dg, l.dh, fun D g => fun
  | 0, _, y, l, _, u => (g.2.1 y l ⟨u.1, fun j n => (u.2 j n).imp fun _ x => ⟨g.1 x.1, x.2⟩⟩).elim fun w x => ⟨.inl w, ⟨rfl, x.1, cel _ 0 ▸ x.2⟩, nofun⟩
  | 1, _, y, ln, t, ⟨⟨_, e⟩, u⟩ => by
    obtain ⟨⟨tx, j, n, p, q⟩, ⟨l, v⟩, w⟩ := Lk.sound s.lk e
    obtain ⟨z, x⟩ := g.2.2.1 _ l ⟨v.1, v.calls fun j n => (u j n).imp fun _ x => ⟨g.1 x.1, x.2⟩⟩
    refine ⟨.inr ⟨k.c ln, tx, z, fun n => Rx.dec _ D.1 D.2 (y.l ++ (k.c ln n).l ++ (k.c ln (n + 1)).l ++ (k.c ln (c.r + 1)).l)⟩, ⟨rfl, by rw [TowerProofs.SlotPrograms.sha_eq_fast, TowerProofs.SlotPrograms.Fast.sha, ← p, ← show _ = _ from t.2 j n]; exact q, ⟨x.1, cel _ 1 ▸ x.2⟩, fun n m => ?_⟩, forall_mem_singleton.2 ⟨j, n, p.symm⟩⟩
    obtain ⟨_, f⟩ := w n m; obtain ⟨_, f'⟩ := f.1
    have := g.2.2.2 _ ⟨rfl, _, _, f', f.calls u⟩
    exact ⟨⟨⟨⟨rfl, _, _, f', f.calls u⟩, rfl⟩, this.2⟩, pub12 _ _ _ _ ▸ this.1⟩⟩
variable (n : c.ts = 1) (h : c.ok = true)
/-- EndN with SafeT, for all holdings whose listed asks are those of shut devices and whose runs hold every request to them -/
def EndZ (ch : List (Blk W4 × List (Mt W4))) (uv : Asg → Fact W4 × Wit W4) (W : List Obj) : Prop := ∃ B ⊆ liftB (IE n) c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∃ X : List UE, X.length ≤ 2 * cellsN ch ∧
  (∀ x ∈ X, From ch d.L' d.o n uv W x ∧ TrueE c.nt c.chid c.r c.d (ME n h) x) ∧ ∀ B' (hon : Hon W4) as, B ⊆ B' → Tg B' → (NC (IE n).o.H (zero (IE n).o) B' → Fresh ch) → hon.Ok c.d (ME n h) →
    (∀ x ∈ as, ∃ j ∉ L, x = (dW (a j).1, dW (a j).2) ∧ ∀ q, (j, q) ∈ U → ∃ p ∈ hon.runs, p.1.2 = tkOf c.nt c.chid x ∧ p.2.2.tau = none ∧ sE n (cellQ (IE n).o c.P p.2.2) = q.2.s) →
    EndT c.nt c.chid c.r c.d (ME n h) QuadByteHash.p12 (lanes c.chid) X B' ch hon as
variable (Dc : Lg → Prop) (Gc : Lg → Asg → (ℕ → ℕ → UInt64) → Prop)
/-- bytes that the node accepts > four good logs, the third with devices > EndZ -/
def ChainT : Prop := ∀ Ln, ChainGeneric (IE n) c.P c.Hs Ln (sE n) i.1 ((fam1 adv).t i) (stG i) (stH r) (stT b s d a U L) fun ch W => LastGeneric i.1 Dc Gc W fun tb => EndZ d a U L n h ch (c.rdV d tb) W
variable {r b s d a U L n h Dc Gc}
attribute [local irreducible] coreE DownGeneric LastGeneric opn Im.gs Im.tLanes t1 pinF Cel cidR prOf shOf EndE EndT TrueE Rx.dec TowerProofs.SlotPrograms.Good sOf lane in
theorem chainT (u : c.coreE i.1 d (prOf b) = true) (lc : ∀ D, Dc D → ∀ y w, Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec i.1 7) (encW y) w → ∃ T, Gc D w T ∧ VOk (IE n) c.P c.Hs c.Au y (c.rdV d (fun _ => T) w)) :
    ChainT r b s d a U L n h Dc Gc := fun Ln _ _ _ _ ch _ _ z => by
  have y := (image_chain (n := n) u h (lawT r b s d a U L) lc) Ln _ _ _ _ _ _ _ z
  refine DownGeneric.with (fun D W g y => LastGeneric.mono (Ψ := fun tb => EndN ch d.L' d.o n h (c.rdV d tb) W) (fun _ e => ?_) y) y
  obtain ⟨B, b1, b2, X, x1, x2, e⟩ := e
  exact ⟨B, b1, b2, X, x1, x2, fun B' hon as p q f v w => (e B' hon as p q f v).theft fun _ x m ⟨_, _, t, y, j, l, o⟩ => by
    obtain ⟨i, i1, rfl, i2⟩ := w x m; obtain ⟨_, -, -, -, e, e1, e2⟩ := (x2 _ t).1
    refine by_contra fun z => ((g _ e1).2.2.2 j l).1.2 i i1 (fun q v t => z ((i2 q v).imp fun _ => .imp_right (.imp_right (.imp_right (·.trans ((congrArg dW t).trans (congrArg (sE n) y))))))) ?_
    rw [e2] at o; exact congrArg (fun x : W4 × W4 => (wD x.1, wD x.2)) o⟩
variable {α : Type} [Fintype ι]
open Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
attribute [local irreducible] coreE checkC okE okZ ChainT StepsE opn Im.gs Im.tLanes t1 pinF Cel file cidR prOf shOf TowerProofs.SlotPrograms.Good TowerProofs.pr Sgn.play Sgn.Cap in
/-- END. The other steps and the child's as in imageE_end (StepsE). The step with devices: asks, secrets and the function on Keccak's slice uniform, set-up calls Z given; A sees every tk, calls, asks for rows, leaks devices; κ = the formats in which a device signs. -/
theorem imageE_theft {m} {aL : ℕ → AdL τ ρ} {row GC kv pin} (o : c.imageE m d (adv m).1 (adv m).2 aL row GC k kv pin = true) : let b := file m "row"; let S := shOf b; let R := rxOf S (prOf b) (cidR b)
    ∃ n h, ∃ i : (fam1 adv).ι, i.1 = m ∧ ∃ (u : Gd i) (s : _), StepsE (c := c) (k := k) (i := i) d n h (Rf.plain u) b s ∧
    (∀ (κ : β → DevFormat R.κ Y) (l : ℕ), (∀ b, (κ b).Ok c.nt c.chid l) → let v := sgnE c.nt c.chid κ; let F := tkD c.nt c.chid
      ∀ (A : _ → GmN _ ι _ _ _ α) t q Q, v.Cap F A t q Q → ∀ Z, ∀ ω ∈ (TowerProofs.FamilyFormats.ro R.κ).con Z, (∀ e ∈ Z, TowerProofs.FamilyFormats.kind R.κ e.1 = 0 ∨ 5 < TowerProofs.FamilyFormats.kind R.κ e.1) → Z.card + Q ≤ 2 ^ 130 →
      TowerProofs.pr (fun z : (ι → _ × (Fin t → _)) × (TowerProofs.FamilyFormats.ro R.κ).Ω => z.2 ∈ (TowerProofs.FamilyFormats.ro R.κ).con Z ∧ ∃ y, (v.play F A z.1).run ((TowerProofs.FamilyFormats.ro R.κ).ans z.2) = some y ∧
        ¬ (stT b s d (fun j => (z.1 j).1) y.2.1 y.2.2.1).Dn (y.2.2.2, (TowerProofs.FamilyFormats.ro R.κ).log z.2 (v.play F A z.1) Z)) ≤
      (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (Z.card + Q) ^ 2 / 2 ^ 256 + Fintype.card ι * (t * (2 * q + t * l) * (1 / 2 ^ 512) + Q / 2 ^ 256)) * TowerProofs.pr (· ∈ (TowerProofs.FamilyFormats.ro R.κ).con Z)) ∧
    ∀ (a : ι → _) (U : List (ι × Σ _ : β, Req Y)) L, ChainT (Rf.plain u) b s d a U L n h (DownC (sec i.1 7) d.L d.gh · n) fun D w => c.DecC D (ev w (d.gh.2.var 247)) := by
  intro b S R
  obtain ⟨-, -, n, h, i, rfl, u, s, e⟩ := imageE_end o; obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 o
  refine ⟨n, h, i, rfl, u, s, e, fun κ l p1 A t q Q p4 Z ω p5 p6 p7 => ?_, fun _ _ _ => chainT (Bool.and_eq_true_iff.1 x).2 lawC⟩
  obtain ⟨_, _, _, g⟩ := sgnE_ok rfl p1; have j := rx_head (s := S) (P := prOf b) (by unfold S shOf; exact le_rfl) (cidR b)
  refine (stepT (R := R) i.2.2.lf s (keyE d.o) g (by positivity) j (okE_ok y).2.2.1 p4 p5 p6 p7).trans_eq (by rw [cardE])
#print axioms imageE_theft
end Cfg
end CompiledCircuits
