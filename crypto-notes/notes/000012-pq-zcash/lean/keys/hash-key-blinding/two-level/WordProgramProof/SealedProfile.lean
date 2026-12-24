import WordProgramProof.RowLaneNode
import WordProgramProof.SignatureSide
import WordProgramProof.BinderLink
import WordProgramProof.SupplyWithoutRows
import WordProgramProof.ProfileTest
import LedgerRules.ChildExtractor
/-! THE ROW PROFILE UNDER THE SEAL, three steps: bytes > seals > (V; L, r rows, the SHA3 call) > V's hidden child > the ledger on words. With the rows: EndN. Without: EndO. -/
set_option maxRecDepth 20000
namespace TowerProofs.SlotPrograms
open SliceQuantum Leaf
variable {V S : Lf} {k : Lk} {R : Rx} {r lab} (v : V.Ok) (o : OkS V S k R.toRw r lab) (C : Dg → (ℕ → TowerField.K) → Prop) (Row : Dg → Dg → Dg → Dg → (ℕ → TowerField.K) → Prop)
/-- KnowBlock and DownS for lanes on the calls D0, decoded from the calls D -/
def Dn2 (D0 D : V.Lg) : Prop := (∀ y ln, V.Row (FamilyFormats.sl (FamilyFormats.prim V.κ (· ∈ D0))) y ln → ∃ w, Lf.Dec v D w ∧ V.Cell y w ∧ ∀ i < 8, i < V.nl.xq → w (V.o + (8 + i)) = ln (16 + 2 * i)) ∧ ∀ y ln, S.Row (FamilyFormats.sl (FamilyFormats.prim V.κ (· ∈ D0))) y ln →
  ∃ e : Ev, (∃ d < S.KP.ncall, let g := KeccakPrograms.gate ln d; g.1 = shaIn (lab ++ (e.c 0).l ++ e.tx.l) ∧ y = ⟨g.2 0, g.2 1, g.2 2, g.2 3⟩) ∧ CelD o C D (e.c 0) (e.c r) e.w ∧ ∀ n < r, Row (e.c (r + 1)) y (e.c n) (e.c (n + 1)) (e.x n)
variable {v o C Row}
theorem dn2 (D) : KnowBlock v D ∧ DownS o C Row D → Dn2 v o C Row D D := id
end TowerProofs.SlotPrograms
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
open TowerProofs.SlotPrograms (Ev Face pubR file wpW shOf prOf cidR rxOf okE okE_ok OkS Lk Rx labD famS lV lfBind CelBind CelD RowW DownS KnowBlock SetK)
open Leaf (Dg d4)
theorem AccF.sealed {I P Hs sw ch L Lb ls s A cap J p} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (h : AccF I P Hs sw L Lb (fun q => closedTop cap (sealTop J p) (q.1, bl q.2)) ls ch s A) :
    AccE I P Hs lane_ sw L (stampQ J (cutQ J bl) p) ch s.1 A := h.acc.imp fun q k => by
  obtain ⟨b, e, k⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 k).2
  rw [stampQ, cutQ, show openTop (bl q.2) = some b from e]; exact k
namespace Cfg
variable {τ ρ : Type} [δ : DialE] (c : Cfg) (m : ByteArray) (d : AdE)
/-- head (ids 8, 12); the row's word program; L's file; V's file with its child -/
def coreS (R : TowerProofs.SlotPrograms.Prog) : Bool := (([8, 9, 23, 87, 56, 120].map (hw m) = [c.net, c.branch, 8, 12, 2, 1] && c.lgE < hw m 14) && R.check d.o (tagCv c.nt c.chid 201)) &&
  c.checkBind (sec m 17) (sec m 18) d.p' d.L' d.x' && c.checkCWide (sec m 6) (sec m 7) d.p d.L d.gh d.x d.μ d.g
/-- THE TEST; c, the dial and the pin are its parameters, all else is advice -/
def imageS (f : ℕ → AdF) (ct : Crt) (aL : ℕ → AdL τ ρ) (k : Lk) (kv : List TowerProofs.KeccakPrograms.HI) (pin : TowerProofs.Rows.D) : Bool := let b := file m "row"
  (d.o = (wpW b).getD 7 0 && c.coreS m d (prOf b)) && okE (opn m) f ct aL k kv c.r c.nt c.chid δ.n pin
variable {c m} {adv : ByteArray → (ℕ → AdF) × Crt} {i : (famS adv).ι} {k : Lk} {R : Rx} (s : OkS (lV i) (lfBind (opn i.1) (adv i.1).1) k R.toRw c.r (labD c.nt c.chid δ.n))
  (Row : (lV i).Lg → Dg → Dg → Dg → Dg → Asg → Prop) (θ : (lV i).Lg → (lV i).Lg)
/-- decoded from θ D (D itself, or D and the devices' calls): V's assignment; or S's wires, L's assignment showing c_0, and Row on the chain -/
def ObjS (D : (lV i).Lg) (x : Obj) : Prop := x.2.elim (fun w => x.1.1 = 0 ∧ Lf.Dec i.2.lf (θ D) w ∧ (opn i.1).CelX 0 x.1.2 w) fun e => x.1.1 = 1 ∧
  Face c.r (labD c.nt c.chid δ.n) (CelD s (CelBind (opn i.1)) (θ D) (e.c 0)) (Row D (e.c (c.r + 1))) x.1.2 e
variable (c i) in
/-- the object's lane table meets the rows on true calls and holds its anchor, or its SHA3 input -/
def Tie (L : TLanes.Lv) (x : Obj) : Prop := let l := ((famS adv).t i).lf x.1.1; ∃ z, (x.1, z) ∈ L ∧ l.Row Bt.RealK x.1.2 z ∧
  x.2.elim (d4 · 176 = anc z) fun e => ∃ j < l.KP.ncall, (TowerProofs.KeccakPrograms.gate z j).1 = TowerProofs.SlotPrograms.shaIn (labD c.nt c.chid δ.n ++ (e.c 0).l ++ e.tx.l)
def DnS (D : (lV i).Lg) : Prop := TowerProofs.SlotPrograms.Dn2 i.2.lf s (CelBind (opn i.1)) (Row D) D (θ D)
/-- for a list A of stamps: each log holds the calls that check what was accepted or decoded, and is good; then the decoded objects give Φ -/
def DownQ (ptr : TowerProofs.ReferenceVerifier.Tm → ℕ) (pa : Array TowerProofs.Q → ℕ) (cut : Ask → List ByteArray) (A : List Ask) (Φ : List Obj → Prop) : Prop := let J := opn i.1; let t := (famS adv).t i
  ∀ DG, (∀ e ∈ A.flatMap (obsQ J cut), ∀ c ∈ (chkX i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → TowerProofs.SlotPrograms.Down1 i DG →
  ∃ X : List (Ob × (ℕ → ℕ → TowerField.K)), X.map (·.1) = A.flatMap (obsQ J cut) ∧ (∀ x ∈ X, ∃ y : t.St, (y.i.1, y.nt, y.L, y.ep) = (x.1.1, x.1.2.1, x.1.2.2.1, TowerProofs.GSeal.ImagePinning.d32 x.1.2.2.2 0) ∧ (famS adv).GotX (fun _ => (· = x.2)) DG ⟨i, y⟩) ∧
  let L := X.flatMap tabs; ∀ DK, (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.sl (TowerProofs.FamilyFormats.prim (lV i).κ (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 c)) → DnS s Row θ DK →
  ∃ W : List Obj, W.length ≤ L.length ∧ (∀ w ∈ W, ObjS s Row θ DK w ∧ c.Tie i L w) ∧ Φ W
variable {s Row θ}
attribute [local irreducible] opn Im.tSeal Im.CelX lfBind CelBind in
theorem objS {D L} (g : DnS s Row θ D) : ∀ j < 2, ∀ y z, ((j, y), z) ∈ L → (((famS adv).t i).lf j).Row Bt.RealK y z → (((famS adv).t i).lf j).Row (TowerProofs.FamilyFormats.sl (TowerProofs.FamilyFormats.prim (lV i).κ (· ∈ D))) y z →
    ∃ w, (ObjS s Row θ D ((j, y), w) ∧ c.Tie i L ((j, y), w)) ∧ w.elim (d4 · 176 = anc z) fun _ => True
  | 0, _, y, z, m, u, v => by
    obtain ⟨w, a, b, x⟩ := g.1 y z v
    rw [(celX two_pos).2, xq4] at x
    have : d4 w 176 = anc z := by rw [d4, x 0 (by omega) (by omega), x 1 (by omega) (by omega), x 2 (by omega) (by omega), x 3 (by omega) (by omega)]; rfl
    exact ⟨.inl w, ⟨⟨rfl, a, (celX two_pos).1 ▸ b⟩, z, m, u, this⟩, this⟩
  | 1, _, y, z, m, u, v => by
    obtain ⟨e, ⟨j, n, p, q⟩, x⟩ := g.2 y z (TowerProofs.SlotPrograms.rowFromWords v)
    refine ⟨.inr e, ⟨⟨rfl, by rw [TowerProofs.SlotPrograms.sha_eq_fast, TowerProofs.SlotPrograms.Fast.sha, ← p, ← show _ = _ from (TowerProofs.SlotPrograms.rowFromWords u).2 j n]; exact q, x⟩, z, m, u, ?_⟩, trivial⟩
    exact ((TowerProofs.SlotPrograms.rowFromWords (B := fun g => ∃ j < (((famS adv).t i).lf 1).KP.ncall, TowerProofs.KeccakPrograms.gate z j = g) ⟨u.1, fun j n => ⟨j, n, rfl⟩⟩).2 j n).imp fun _ t => ⟨t.1, (congrArg _ t.2).trans p⟩
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.CelX Im.chkSeal Im.preX chkX Tie DnS in
theorem downQ {I ptr pa cut A Φ} (x : ∀ q ∈ A, stampQ (opn i.1) cut ((opn i.1).preX ptr pa) q = true)
    (f : ∀ D W, (∀ w ∈ W, ObjS s Row θ D w) → (∀ q ∈ A, HasQ I (fun y a => ∃ w, ((0, y), .inl w) ∈ W ∧ d4 w 176 = a) (fun y => ∃ e, ((1, y), .inr e) ∈ W) q.1) → Φ W) : DownQ s Row θ ptr pa cut A Φ := fun DG r d => by
  classical
  let t := (famS adv).t i
  have x := fun q m => TowerProofs.GSeal.ImagePinning.gd_ok ((show TowerProofs.OP.run _ _ = true from x q m) ▸ TowerProofs.GSeal.ImagePinning.run_runs TowerProofs.GSeal.ImagePinning.gB _)
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × _ => (∃ y : t.St, (y.i.1, y.nt, y.L, y.ep) = (z.1.1, z.1.2.1, z.1.2.2.1, TowerProofs.GSeal.ImagePinning.d32 z.1.2.2.2 0) ∧ (famS adv).GotX (fun _ => (· = z.2)) DG ⟨i, y⟩) ∧
      Im.claimX (fun y A => ∃ ln, ((0, y), ln) ∈ tabs z ∧ (t.lf 0).Row Bt.RealK y ln ∧ anc ln = A) (fun y => ∃ ln, ((1, y), ln) ∈ tabs z ∧ (t.lf 1).Row Bt.RealK y ln) z.1)
    (A.flatMap (obsQ (opn i.1) cut)) (forall_mem_flatMap.2 fun q m ⟨_, _, _, _⟩ o => by
      obtain ⟨s, g, a, b, z⟩ := d ptr pa _ (((chkX_eq i.2.sz).trans (Im.run_of (chksSeal_run _ (x q m).2 _ o))) ▸ TowerProofs.OP.runs_of_calls _ _ (r _ (mem_flatMap.2 ⟨q, m, o⟩)))
      refine ⟨g, ⟨s, a, b⟩, ?_⟩
      simp only [Prod.mk.injEq] at a; obtain ⟨rfl, rfl, rfl, -⟩ := a
      have n : s.L.length - s.nt = 2 * s.n := by have := s.len.1; rw [tSeal_k.2] at this; omega
      intro j l y m; dsimp only [tabs] at l m ⊢; rw [n] at l ⊢
      obtain ⟨p, r⟩ := z j l y m
      have v := mem_map_of_mem (f := fun y : Dg × ℕ => ((y.2 % 2, y.1), g y.2)) (mem_zipIdx_iff_getElem?.2 (show (s.L.take (2 * s.n))[(y, j).2]? = some (y, j).1 from (getElem?_take_of_lt l).trans m))
      split
      · next e => rw [e] at p; simp only [e] at v; exact ⟨_, r e, _, v, p, rfl⟩
      · have e : j % 2 = 1 := by omega
        rw [e] at p; simp only [e] at v; exact ⟨_, v, p⟩)
  refine ⟨X, u, fun z m => (g z m).1, fun DK r0 d0 => ?_⟩
  obtain ⟨W, a, b, e⟩ := pick (Q := fun (z : Ty × _) (w : Obj) => w.1 = z.1 ∧ (ObjS s Row θ DK w ∧ c.Tie i (X.flatMap tabs) w) ∧ w.2.elim (d4 · 176 = anc z.2) fun _ => True)
    ((X.flatMap tabs).filter fun z => z.1.1 < 2 ∧ (t.lf z.1.1).Row Bt.RealK z.1.2 z.2) fun z m => have ⟨m, u⟩ := mem_filter.1 m; have u := of_decide_eq_true u
      have ⟨w, v⟩ := objS d0 _ u.1 _ _ m u.2 ⟨u.2.1, fun j l => r0 _ m j l (u.2.2 j l)⟩; ⟨(_, w), rfl, v⟩
  refine ⟨W, a.trans (length_filter_le ..), fun w m => (b w m).elim fun _ v => v.2.1, f DK W (fun w m => (b w m).elim fun _ v => v.2.1.1) fun q v => hasQ (length_map encW ▸ (x q v).1.1) fun o w0 j l y n => ?_⟩
  obtain ⟨z, w, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w0⟩ : o ∈ X.map (·.1))
  have := (g z w).2 j l y n; split at this <;> simp only [*, ite_true, ite_false]
  · refine this.imp fun _ => .imp_right fun ⟨_, p, r, n⟩ => ?_
    obtain ⟨⟨_, w | w⟩, u, rfl, v, z⟩ := e _ (mem_filter.2 ⟨mem_flatMap.2 ⟨z, w, p⟩, decide_eq_true ⟨two_pos, r⟩⟩); exacts [⟨w, u, z.trans n⟩, (nomatch v.1.1)]
  · obtain ⟨_, p, r⟩ := this
    obtain ⟨⟨_, w | w⟩, u, rfl, v, -⟩ := e _ (mem_filter.2 ⟨mem_flatMap.2 ⟨z, w, p⟩, decide_eq_true ⟨one_lt_two, r⟩⟩); exacts [(nomatch v.1.1), ⟨w, u⟩]
omit δ in
attribute [local irreducible] nlOf TowerProofs.KeccakPrograms.ByteWires.cid TowerProofs.KeccakPrograms.ByteWires.parse sec parse Im.shpX in
theorem celBind_tab {m y w} (h : exact (sec m 18) = true) (z : CelBind (opn m) y w) : OnFile (sec m 18) y w :=
  have t := (cell_iff rfl rfl (nlOf_fits h _).1).1 z; ⟨_, t.one, fun b l => t.bk b (l.trans_eq (nlOf_fits h _).2.1.symm), t.rows, t.pub, t.id⟩
variable (n : c.ts = 1) (h : c.ok = true)
/-- EndN without rows: true V units and L units (with BK) give EndL -/
def EndO (ch : List (Blk W4 × List (Mt W4))) (uv : Asg → Fact W4 × Wit W4) (W : List Obj) : Prop := ∃ B ⊆ liftB (IE n) c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∃ X : List UE, X.length ≤ 2 * cellsN ch ∧
  (∀ x ∈ X, From ch d.L' d.o n uv W x ∧ TrueL c.nt c.chid c.r c.d (ME n h) x ∧ ∀ u, x.2 = .inr u → c.P.ok (u.i.bk (val (IE n).o)) = true) ∧
  ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → (NC (IE n).o.H (zero (IE n).o) B' → Fresh ch) → hon.Ok c.d (ME n h) → EndL c.nt c.chid c.d (ME n h) QuadByteHash.p12 (lanes c.chid) X B' ch hon
variable (s Row θ) in
/-- bytes that the node accepts > three good logs > E -/
def ChainS (E : List (Blk W4 × List (Mt W4)) → (Asg → Fact W4 × Wit W4) → List Obj → Prop) : Prop := ∀ Ln ptr pa cut M ch st A, AccE (IE n) c.P c.Hs Ln (sE n) M (stampQ (opn i.1) cut ((opn i.1).preX ptr pa)) ch st A →
  DownQ s Row θ ptr pa cut A fun W => LastGeneric i.1 (AllK c.chid) (c.dcK d.μ) W fun tb => E ch (c.rdV d tb) W
variable {d n}
attribute [local irreducible] checkBind checkCWide sec opn Im.CelX CelBind DownQ EndL TowerProofs.SlotPrograms.Prog.check DecK VOk lfBind
theorem floorO {Ln ch st e uv W} (rl : c.r ≤ 12) (y : NodeE (IE n) c.P c.Hs Ln (sE n) (HasTop (IE n) e) ch st) (kv : ∀ y, e true (encW y) → ∃ z v, ((0, z), .inl v) ∈ W ∧ VOk (IE n) c.P c.Hs c.Au y (uv v))
    (ks : ∀ x, e false (encW (sE n x)) → ∃ v, ((1, encW (sE n x)), .inr v) ∈ W ∧ let u := c.euOf d.L' d.o x v; u.OkL c.nt c.chid (IE n).o c.P c.r c.d ∧ c.P.ok (u.i.bk (val (IE n).o)) = true) : EndO d n h ch uv W := by
  obtain ⟨B, b1, b2, X, x1, tr, d1, d2, nd, bt⟩ := floor0 (Q := fun u => u.OkL c.nt c.chid (IE n).o c.P c.r c.d ∧ c.P.ok (u.i.bk (val (IE n).o)) = true) h y kv ks
  have tr : ∀ x ∈ X, From ch d.L' d.o n uv W x ∧ TrueL c.nt c.chid c.r c.d (ME n h) x ∧ ∀ u, x.2 = .inr u → c.P.ok (u.i.bk (val (IE n).o)) = true := fun
    | (_, .inl _), m => ⟨(tr _ m).1, (tr _ m).2, nofun⟩ | (_, .inr _), m => ⟨(tr _ m).1, (tr _ m).2.1, fun _ e => Sum.inr.inj e ▸ (tr _ m).2.2⟩
  exact ⟨B, b1, b2, X, x1, tr, fun B' _ sb tg fr ho => whole_L (c.ok_P h) readsL (by omega) (fun _ => slot_tg ..) tg d1 d2 nd (fun x m => (tr x m).2.1) (bt B' sb) fr ho⟩
theorem celD_shows {V S k R r lab} {o : OkS V S k (Rx.toRw R) r lab} {C D z c w} (h : CelD o C D z c w) : C c w ∧ d4 w (S.o + 8) = z := h.2
/-- k: the floor, from V facts and L units -/
theorem chainS {P E} (o : c.coreS i.1 d P = true) (k : ∀ D W ch st Ln uv, (∀ w ∈ W, ObjS s Row θ D w) → (∀ x e, ((1, encW (sE n x)), .inr e) ∈ W → let u := c.euOf d.L' d.o x e
      u.OkL c.nt c.chid (IE n).o c.P c.r c.d ∧ c.P.ok (u.i.bk (val (IE n).o)) = true ∧ u.c c.r = cvOf c.nt c.chid (u.i.blocks (val (IE n).o))) →
      NodeE (IE n) c.P c.Hs Ln (sE n) (HasTop (IE n) fun b y => if b then ∃ z v, ((0, z), .inl v) ∈ W ∧ VOk (IE n) c.P c.Hs c.Au (decW y) (uv v) else ∃ e, ((1, y), .inr e) ∈ W) ch st → E ch uv W) :
    ChainS d s Row θ n E := fun Ln _ _ _ _ ch st _ a => downQ (I := IE n) a.node.1 fun DK W g y D r z => by
  simp only [coreS, Bool.and_eq_true] at o; obtain ⟨⟨-, kl⟩, kv⟩ := o
  have f : ∀ y w, ((0, y), .inl w) ∈ W → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec i.1 7) y w := fun y w u => have ⟨_, t⟩ := celX_tab 0 two_pos (file_q (kidWide kv).1).2.1 (g _ u).2.2
    ⟨⟨t.one, fun b l => ⟨r y w u b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩
  choose! T t using downKAll n kv z
  refine ⟨T, fun y w u => (t w (f y w u).1).1, k DK W ch st Ln _ g (fun x e u => ?_) (a.node.2.mono (forall_mem_map.2 fun q m => (y q m).hasTop (fun y A ⟨w, u, p⟩ => ⟨_, w, u, ?_⟩) fun _ => id))⟩
  · obtain ⟨-, p, q, -⟩ := g _ u; obtain ⟨q, v⟩ := celD_shows q; obtain ⟨_, q⟩ := celBind_tab (partsBind kl).2.2.1 q
    obtain ⟨⟨a, b⟩, w⟩ := link_sound_bind (fitInst n (partsBind kl).1 c.chid QuadByteHash.p12) kl q
    exact ⟨⟨a.1, a.2.1, congrArg decW ((show d4 e.w 176 = _ by unfold lfBind at v; exact v).symm.trans w), (congrArg decW p).trans (by rw [append_assoc]; rfl)⟩, b, a.2.2⟩
  · have := (t w (f _ w u).1).2.item; rw [(f _ w u).2, p, rdV_eq] at this
    unfold rdV unitP at this ⊢; exact this
attribute [local irreducible] coreS okE file cidR prOf shOf TowerProofs.SlotPrograms.StepK ChainS KnowBlock DownS TowerProofs.SlotPrograms.Dn2 mK Im.mX HiddenChild.okAll OmPolyForm.omOk EndN in
/-- END. x = any margin that V, L and the rows have; without the rows, the margin of V and L -/
theorem imageS_end {aL : ℕ → AdL τ ρ} {kv pin} (o : c.imageS m d (adv m).1 (adv m).2 aL k kv pin = true) : let b := file m "row"; let R := rxOf (shOf b) (prOf b) (cidR b); let J := opn m
    TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ SetK b J (J.cdSeal 0) ∧ ∃ n h, ∃ i : (famS adv).ι, i.1 = m ∧ ∃ s : OkS (lV i) (lfBind (opn i.1) (adv i.1).1) k R.toRw c.r (labD c.nt c.chid δ.n),
    ((∀ Q, TowerProofs.GSeal.ideal.Rare (¬ TowerProofs.SlotPrograms.Down1 i ·) ∅ Q (Q * (1 / 2 ^ (128 + J.mX)) + Q ^ 2 / 2 ^ 257)) ∧ ∀ T, QGB T (¬ TowerProofs.SlotPrograms.Down1 i ·) (1 / 2 ^ (128 + J.mX))) ∧ RareQ (AllK c.chid) ∧
    (TowerProofs.SlotPrograms.StepK (lV i) (min (mK J) (shOf b).x) (DnS s (RowW R ·) id) ∧ ChainS d s (RowW R ·) id n fun ch uv W => EndN ch d.L' d.o n h uv W) ∧
    TowerProofs.SlotPrograms.StepK (lV i) (mK J) (DnS s (fun _ _ _ _ _ _ => True) id) ∧ ChainS d s (fun _ _ _ _ _ _ => True) id n (EndO d n h) := by
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; replace u := (Bool.and_eq_true_iff.1 u).2
  obtain ⟨p, q, f, -, i, rfl, -, s⟩ := okE_ok v
  have w := u; unfold coreS at w; simp only [Bool.and_eq_true] at w; obtain ⟨⟨⟨-, kr⟩, kl⟩, kv⟩ := w
  obtain ⟨y, a, b, -⟩ := kidWide kv; obtain ⟨h, n, -⟩ := okQ y; have rl := (partsBind kl).2.1.2
  have g := TowerProofs.SlotPrograms.stepGSeals (adv := adv) (opn i.1).mX; have e := TowerProofs.SlotPrograms.FinE s
  exact ⟨p, q, n, h, i, rfl, s, ⟨fun Q => (g.1 Q).imp fun _ => mt (· i le_rfl), fun T => (g.2 T).imp fun _ => mt (· i le_rfl)⟩,
    ⟨capC fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A e => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know a b l A e), HiddenChild.know_q a b⟩, ⟨(e.1 _ (min_le_left ..) (f.le (min_le_right ..))).imp fun D => TowerProofs.SlotPrograms.dn2 D,
    chainS u fun D W _ _ _ _ g t y => floorN h rl y (fun _ => id) fun x ⟨e, m⟩ => have ⟨a, _, b⟩ := t x e m; ⟨e, m, a.1, a.2, b, fun j l => rowRel.1 (TowerProofs.SlotPrograms.Prog.check_sound kr ((g _ m).2.2.2 j l).2), a.4⟩⟩, e.2.1.imp fun D => TowerProofs.SlotPrograms.dn2 D,
    chainS u fun _ _ _ _ _ _ _ t y => floorO h rl y (fun _ => id) fun x ⟨e, m⟩ => ⟨e, m, (t x e m).1, (t x e m).2.1⟩⟩
#print axioms imageS_end
#print axioms AccF.sealed
end Cfg
end CompiledCircuits
