import LedgerRules.CellsToLedger
import LedgerRules.SharedCellImage
import LedgerRules.BuiltLaneEnd
import TowerBytes.MaskedSealEnd
/-! The masked seal on one image, three steps: bytes > seals > leaves (V in the eight-word form, S) > V's hidden child > ledger on words. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
open Leaf (Dg d4)
variable (J : Im) (cut : Ask → List ByteArray)
/-- the seals of a stamp: runs of (D, S item), each with the table; cut = any function that cuts the evidence in seals -/
def obsQ (q : Ask) : List Ob := J.runs ((q.1.list true).map encW) (q.1.table.map encW) (cut q)
/-- The check of a stamp under the real function -/
def stampQ (p : Pre) (q : Ask) : Bool := (J.blockP p ((q.1.list true).map encW) (q.1.table.map encW) (cut q)).run TowerProofs.GSeal.ImagePinning.gB
/-- the same at the interface of closedTop, on the wire (blockB), and its cut; bl = the blob behind the evidence slot -/
def sealTop (p : Pre) (l t : List W4) (b : LedgerRules.Bytes) : Bool := (J.blockB p (l.map encW) (t.map encW) ⟨b.toArray⟩).run TowerProofs.GSeal.ImagePinning.gB
def cutQ (bl : LedgerRules.Bytes → LedgerRules.Bytes) (q : Ask) : List ByteArray := Im.cutB ⟨((openTop (bl q.2)).getD []).toArray⟩ ((((q.1.list true).map encW).length - 1) / J.big) 0
variable {J cut} {I : Inst} {P : Par} {Hs : Hist} {Ln : Lane W4}
/-- The node with closed stamps -/
theorem AccN.sealed {ch L Lb ls s A cap p} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (h : AccN I P Hs L Lb (fun q => closedTop cap (sealTop J p) (q.1, bl q.2)) ls ch s A) :
    AccTop I P Hs lane_ L (stampQ J (cutQ J bl) p) ch s.1 A := h.acc.imp fun q k => by
  obtain ⟨b, e, k⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 k).2
  rw [stampQ, cutQ, show openTop (bl q.2) = some b from e]; exact k
theorem hasQ {v s} {q : Ask} (l : (q.1.list true).length ≤ J.big * (cut q).length) (o : ∀ e ∈ obsQ J cut q, Im.claimX v s e) : HasQ I v s q.1 := fun c m => by
  have k : ∀ i y, (q.1.list true)[i]? = some y → if i % 2 = 0 then ∃ a ∈ q.1.table.map encW, v (encW y) a else s (encW y) := fun i y u => by
    have j := (List.getElem?_eq_some_iff.1 u).1; have z : 0 < J.big := Nat.pos_of_mul_pos_right (by omega : 0 < J.big * (cut q).length)
    have w : i / J.big < (cut q).length := Nat.div_lt_of_lt_mul (by omega)
    have r : ((((q.1.list true).map encW).drop (J.big * (i / J.big))).take J.big)[i % J.big]? = some (encW y) := by rw [getElem?_take_of_lt (Nat.mod_lt _ z), getElem?_drop, Nat.div_add_mod, getElem?_map, u]; rfl
    have n := (List.getElem?_eq_some_iff.1 r).1
    have := o _ (mem_map_of_mem (a := ((cut q)[i / J.big], i / J.big)) (mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem w))) (i % J.big) (by simpa only [length_append, Nat.add_sub_cancel] using n) _ ((getElem?_append_left n).trans r)
    simp only [length_append, Nat.add_sub_cancel, show i % J.big % 2 = i % 2 from Nat.mod_mul_right_mod ..] at this
    split_ifs at this ⊢; exacts [this.imp fun _ x => ⟨by simpa only [drop_left] using tabU_sub x.1, x.2⟩, this]
  obtain ⟨j, u, w⟩ := two_get (f := fun c : W4 × W4 × W4 => if true then c.1 else c.2.1) (g := (·.2.2)) m
  obtain ⟨_, a, u⟩ := (if_pos (Nat.mul_mod_right ..)).mp (k _ _ u); obtain ⟨A, b, rfl⟩ := mem_map.1 a
  exact ⟨(if_neg (by omega)).mp (k _ _ w), A, .inl b, u⟩
variable {τ ρ : Type} {adv : ByteArray → (ℕ → AdF) × Crt} (I P Hs Ln) (i : (famX τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × (ℕ → TowerField.K)) → Prop)
/-- x.2 = the lane tables that the extractor reads in D behind the seal x.1, from a state whose fields match those of x.1, ep being read (d32) from the first word of x.1's last part -/
def GotQ (D : TShort.LgShort) (x : Ob × (ℕ → ℕ → TowerField.K)) : Prop := let e := x.1; ∃ (y : ((famX τ ρ adv).t i).St) (W : _), (y.i.1, y.nt, y.L, y.ep) = (e.1, e.2.1, e.2.2.1, TowerProofs.GSeal.ImagePinning.d32 e.2.2.2 0) ∧ (famX τ ρ adv).Dec D ⟨i, y⟩ x.2 W
def tabs (x : Ob × (ℕ → ℕ → TowerField.K)) : TLanes.Lv := (x.1.2.2.1.take (x.1.2.2.1.length - x.1.2.1)).zipIdx.map fun y => ((y.2 % 2, y.1), x.2 y.2)
/-- the chain passes the native rules; each cell has lane tables in L that meet the leaves' rows on the calls B, V's with the anchor in its lanes -/
def PlayL (B) (L : TLanes.Lv) := let t := (famX τ ρ adv).t i
  NodeTop I P Hs Ln (HasQ I (fun y A => ∃ ln, ((0, y), ln) ∈ L ∧ (t.lf 0).Row B y ln ∧ anc ln = A) fun y => ∃ ln, ((1, y), ln) ∈ L ∧ (t.lf 1).Row B y ln)
/-- bytes accepted with seals that pass on the log D of G: the lane tables decoded from D pass on true calls -/
def StepGQ (D : TShort.LgShort) : Prop := let J := opn i.1; ∀ ptr pa (cut : Ask → _) M Ck ch st A, AccTop I P Hs Ln M Ck ch st A →
  (∀ q ∈ A, Ck q = true → (q.1.list true).length ≤ J.big * (cut q).length ∧ ∀ e ∈ obsQ J cut q, (chkX i.1 ptr pa e).Runs (TowerProofs.GSeal.prim (· ∈ D)) true) →
  ∃ X : List (Ob × _), X.map (·.1) = A.flatMap (obsQ J cut) ∧ (∀ x ∈ X, GotQ i D x) ∧ PlayL I P Hs Ln i Bt.RealK (X.flatMap tabs) ch st
/-- DownY with the log asked on states of zero capacity only -/
def LeafDown (D : ((famX τ ρ adv).t i).LgK) : Prop := ∀ j < 2, ∀ y ln, (((famX τ ρ adv).t i).lf j).Row (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim _ (· ∈ D))) y ln → Wit i D j y (anc ln)
/-- lane tables that pass on the log D of Keccak-f (asked on that slice only): assignments W decoded from D give Φ -/
def StepKQ (D : ((famX τ ρ adv).t i).LgK) : Prop := ∀ L : TLanes.Lv, ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ L.length ∧ (∀ w ∈ W, DecK (hkX i) D w.1 w.2) ∧
  ∀ ch st, PlayL I P Hs Ln i (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim _ (· ∈ D))) L ch st → Φ ch (W.map fun w => (w.1 == 0, w.2))
/-- The chain, from bytes that the node accepts under the real function. Each log holds the calls that check what was accepted or decoded. -/
def ChainQ : Prop := let J := opn i.1; let t := (famX τ ρ adv).t i
  ∀ ptr pa cut M ch st A, AccTop I P Hs Ln M (stampQ J cut (J.preX ptr pa)) ch st A →
  ∀ DG, (∀ e ∈ A.flatMap (obsQ J cut), ∀ c ∈ (chkX i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → StepGQ I P Hs Ln i DG →
  ∃ X : List (Ob × _), X.map (·.1) = A.flatMap (obsQ J cut) ∧ (∀ x ∈ X, GotQ i DG x) ∧ let L := X.flatMap tabs
  ∀ DK, (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 c)) → StepKQ I P Hs Ln i Φ DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ L.length ∧ (∀ w ∈ W, DecK (hkX i) DK w.1 w.2) ∧ Φ ch (W.map fun w => (w.1 == 0, w.2))
variable {I P Hs Ln i Φ}
attribute [local irreducible] opn Im.tSeal Im.CelX in
theorem leafDown {D} (k : ∀ j u, Lf.KnowU ((hkX i).2 j u).1 D) : LeafDown i D := fun j l y ln r => by
  obtain ⟨w, a, b, x⟩ := k j (tSeal_k.1 ▸ l) y ln r
  refine ⟨w, ⟨tSeal_k.1 ▸ l, .inl a⟩, (celX l).1 ▸ b, fun e => ?_⟩
  subst e; rw [(celX l).2, xq4] at x
  rw [d4, x 0 (by omega) (by omega), x 1 (by omega) (by omega), x 2 (by omega) (by omega), x 3 (by omega) (by omega)]; rfl
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.chkSeal Im.preX chkX
theorem stepGQ {D} (d : Down1 τ ρ adv D i) : StepGQ I P Hs Ln i D := fun ptr pa cut _ _ _ _ A a k => by
  obtain ⟨x, y⟩ := a.node; let t := (famX τ ρ adv).t i
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × _ => GotQ i D z ∧ Im.claimX (fun y A => ∃ ln, ((0, y), ln) ∈ tabs z ∧ (t.lf 0).Row Bt.RealK y ln ∧ anc ln = A) (fun y => ∃ ln, ((1, y), ln) ∈ tabs z ∧ (t.lf 1).Row Bt.RealK y ln) z.1)
    (A.flatMap (obsQ (opn i.1) cut)) (forall_mem_flatMap.2 fun q m ⟨_, _, _, _⟩ o => by
      obtain ⟨s, g, W, a, b, z⟩ := d ptr pa _ ((k q m (x q m)).2 _ o)
      refine ⟨g, ⟨s, W, a, b⟩, ?_⟩
      simp only [Prod.mk.injEq] at a; obtain ⟨rfl, rfl, rfl, -⟩ := a
      have n : s.L.length - s.nt = 2 * s.n := by have := s.len.1; rw [tSeal_k.2] at this; omega
      intro j l y m; dsimp only [tabs] at l m ⊢; rw [n] at l ⊢
      obtain ⟨p, r⟩ := z j l y m
      have v := mem_map_of_mem (f := fun y : Dg × ℕ => ((y.2 % 2, y.1), g y.2)) (mem_zipIdx_iff_getElem?.2 (show (s.L.take (2 * s.n))[(y, j).2]? = some (y, j).1 from (getElem?_take_of_lt l).trans m))
      split
      · next e => rw [e] at p; simp only [e] at v; exact ⟨_, r e, _, v, p, rfl⟩
      · have e : j % 2 = 1 := by omega
        rw [e] at p; simp only [e] at v; exact ⟨_, v, p⟩)
  refine ⟨X, u, fun z m => (g z m).1, y.mono fun _ m => ?_⟩
  obtain ⟨q, v, rfl⟩ := mem_map.1 m
  refine hasQ (k q v (x q v)).1 fun o w0 j l y e => ?_
  obtain ⟨z, w, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w0⟩ : o ∈ X.map (·.1))
  have := (g z w).2 j l y e; split at this <;> simp only [*, ite_true, ite_false]
  exacts [this.imp fun _ => .imp_right (.imp fun _ => .imp_left fun p => mem_flatMap.2 ⟨z, w, p⟩), this.imp fun _ => .imp_left fun p => mem_flatMap.2 ⟨z, w, p⟩]
theorem stepKQ {D} (f : ∀ (W : List (Bool × (ℕ → TowerField.K))) ch st, NodeTop I P Hs Ln (HasQ I (fun y A => ∃ w, (true, w) ∈ W ∧ (opn i.1).CelX 0 y w ∧ d4 w 176 = A) fun y => ∃ w, (false, w) ∈ W ∧ (opn i.1).CelX 1 y w) ch st → Φ ch W)
    (d : LeafDown i D) : StepKQ I P Hs Ln i Φ D := fun L => by
  classical
  obtain ⟨W, a, b, c⟩ := pick (Q := fun (z : Ty × _) (w : ℕ × _) => w.1 = z.1.1 ∧ DecK (hkX i) D w.1 w.2 ∧ (opn i.1).CelX w.1 z.1.2 w.2 ∧ (w.1 = 0 → d4 w.2 176 = anc z.2))
    (L.filter fun z => z.1.1 < 2 ∧ (((famX τ ρ adv).t i).lf z.1.1).Row (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim _ (· ∈ D))) z.1.2 z.2) fun z m => have u := of_decide_eq_true (mem_filter.1 m).2; have ⟨w, v⟩ := d _ u.1 _ _ u.2; ⟨(_, w), rfl, v⟩
  refine ⟨W, a.trans (length_filter_le ..), fun w m => have ⟨_, v⟩ := b w m; v.2.1, fun ch st y => f _ ch st (y.mono fun _ => .mono (fun y A ⟨ln, m, r, e⟩ => ?_) fun y ⟨ln, m, r⟩ => ?_)⟩
  · obtain ⟨⟨_, w⟩, u, rfl, -, v, z⟩ := c _ (mem_filter.2 ⟨m, decide_eq_true ⟨two_pos, r⟩⟩); exact ⟨w, mem_map.2 ⟨_, u, rfl⟩, v, (z rfl).trans e⟩
  · obtain ⟨⟨_, w⟩, u, rfl, -, v, -⟩ := c _ (mem_filter.2 ⟨m, decide_eq_true ⟨one_lt_two, r⟩⟩); exact ⟨w, mem_map.2 ⟨_, u, rfl⟩, v⟩
theorem chainQ : ChainQ I P Hs Ln i Φ := fun ptr pa cut _ ch st A a DG r g => by
  obtain ⟨_, _, o⟩ := i.2
  refine (g ptr pa cut _ _ _ _ _ a fun q m k => ?_).imp fun X y => ⟨y.1, y.2.1, fun DK r0 d0 => (d0 _).imp fun W u =>
    ⟨u.1, u.2.1, u.2.2 ch st (y.2.2.mono fun _ => .mono (fun _ _ => .imp fun _ v => ⟨v.1, ⟨v.2.1.1, fun j l => r0 _ v.1 j l (v.2.1.2 j l)⟩, v.2.2⟩) fun _ => .imp fun _ v => ⟨v.1, v.2.1, fun j l => r0 _ v.1 j l (v.2.2 j l)⟩)⟩⟩
  obtain ⟨⟨l, -⟩, u⟩ := TowerProofs.GSeal.ImagePinning.gd_ok ((show OP.run _ _ = true from k) ▸ TowerProofs.GSeal.ImagePinning.run_runs TowerProofs.GSeal.ImagePinning.gB _)
  exact ⟨length_map encW ▸ l, fun e v => by
    have z := OP.runs_of_calls _ _ (r e (mem_flatMap.2 ⟨q, m, v⟩)); rwa [show (chkX i.1 ptr pa e).run TowerProofs.GSeal.ImagePinning.gB = true from (chkX_eq (okX_all o).1.2).trans (Im.run_of (chksSeal_run _ u e v))] at z⟩
end CompiledCircuits
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
theorem sec_eq : SharedImage.sec = sec := rfl
attribute [local irreducible] nlOf TowerProofs.KeccakPrograms.ByteWires.cid TowerProofs.KeccakPrograms.ByteWires.parse sec parse Im.kx Im.shpX in
theorem celX_tab {m y w} : ∀ j < 2, exact (sec m (7 + 11 * j)) = true → (opn m).CelX j y w → OnFile (sec m (7 + 11 * j)) y w
  | 0, _, h, z | 1, _, h, z => have t := (cell_iff rfl rfl (nlOf_fits h _).1).1 z; ⟨_, t.one, fun b l => t.bk b (l.trans_eq (nlOf_fits h _).2.1.symm), t.rows, t.pub, t.id⟩
variable {τ ρ : Type} {c : Cfg} {d : AdC} (Ln : Lane W4) (Dc : Dcd)
/-- the end is that of imageBase_end, so EndD.fin and end_lane apply -/
theorem endQ_iff {n : c.ts = 1} {h D ch W} : EndQ d.L d.L' d.g d.gs n h (c.dcC d.g) D ch W ↔ EndD ⟨d.p, d.p', d.L, d.L', d.g, d.gs, d.a, d.a'⟩ n h D ch W := Iff.rfl
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX StepGQ StepKQ ChainQ Down1 LeafDown LastQ StepCQ DownCChild check checkCWide sec in
/-- The join, no bound in it: for an image i that the tower's test admits and whose cells pass, the events of the tower (FinSeal) and of the child (DownCChild) give the three steps in the design's words; the chain of them -/
theorem joinQ {adv} (i : (famX τ ρ adv).ι) (o : c.cellsQ i.1 d = true) : ∃ (n : c.ts = 1) (h : c.ok = true), let I := c.instQ n c.chid QuadByteHash.p12; let Φ := LastQ (sec i.1 7) (sec i.1 18) d.L d.L' d.g d.gs n h Ln Dc
    (∀ D, Down1 τ ρ adv D i → StepGQ I c.P c.Hs Ln i D) ∧ (∀ D, LeafDown i D → StepKQ I c.P c.Hs Ln i Φ D) ∧
    (∀ D, DownCChild (sec i.1 7) d.L d.g n Dc D → StepCQ (sec i.1 7) (sec i.1 18) d.L d.L' d.g d.gs n h Ln Dc D) ∧ ChainQ I c.P c.Hs Ln i Φ := by
  simp only [cellsQ, sec_eq, Bool.and_eq_true] at o
  obtain ⟨⟨-, ks⟩, kv⟩ := o
  obtain ⟨h, n, -⟩ := okQ (kidWide kv).1
  have xv := (file_q (kidWide kv).1).2.1
  have xs := Rel.exact (Bool.and_eq_true_iff.1 (parts (fitInst n h c.chid QuadByteHash.p12) ks).2.2.1).1
  exact ⟨n, h, fun _ => stepGQ, fun _ => stepKQ fun W ch st p => lastQ Ln (p.mono fun _ => .mono (fun _ _ => .imp fun _ e => ⟨e.1, celX_tab 0 two_pos xv e.2.1, e.2.2⟩) fun _ => .imp fun _ e => ⟨e.1, celX_tab 1 one_lt_two xs e.2⟩),
    fun _ => stepCQ Ln ks, chainQ⟩
#print axioms joinQ
#print axioms endQ_iff
#print axioms AccN.sealed
end CompiledCircuits.Cfg
