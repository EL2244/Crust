import ValueLanes.LaneEndTheorem
import WordProgramProof.LeafLayout
import WordProgramProof.SlotEmbedding
import WordProgramProof.SliceFamilies
/-! THE END THEOREM FOR THE ROW PROFILE: top > batch > (V; L, r rows, the SHA3 call). The row format enters by its reference and ONE property, Safe. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.SlotPrograms
open TowerProofs.BlakeCipher SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL ByteImages ByteImages.FTwoLanes ByteImages.FTwoLanes.Im ByteImages.FTwoLanes.OneAttackerJoin
/-- a row format with its extractor and relation (witness words, public inputs) -/
structure Rx extends Rw where
  ex : List (Tab (List TowerField.K)) → List Q × List Q → ℕ → TowerField.K
  Rel : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop
namespace Rx
variable (R : Rx)
def Φ (T : List (Tab (List TowerField.K))) (a : List Q × List Q) : Prop := R.Rel (R.ex T a) fun n => KeccakPrograms.lo ((a.2.take 12).getD (4 + n) 0)
/-- round-by-round knowledge at 2^-132 -/
def Safe : Prop := R.tree.Safe (1 / 2 ^ 132) R.Φ []
/-- x is decoded from a transcript on (s, c, c') that the log D accepts -/
def Dec (D : Finset (FamilyFormats.St × FamilyFormats.Cell R.κ)) (s c c' : Dg) (x : ℕ → TowerField.K) : Prop :=
  ∃ tr a, R.N.fmt.Acc (· ∈ D) () (FamilyFormats.up R.tree) [] tr a ∧ a.2.take 12 = (s.l ++ c.l ++ c'.l).map KeccakPrograms.e ∧ x = R.ex (R.N.fmt.tabs (· ∈ D) () tr) a
/-- the same, and step 0 holds the label w -/
def DecW (D : Finset (FamilyFormats.St × FamilyFormats.Cell R.κ)) (w s c c' : Dg) (x : ℕ → TowerField.K) : Prop :=
  ∃ tr a, R.N.fmt.Acc (· ∈ D) () (FamilyFormats.up R.tree) [] tr a ∧ a.2.take 16 = (s.l ++ c.l ++ c'.l ++ w.l).map KeccakPrograms.e ∧ x = R.ex (R.N.fmt.tabs (· ∈ D) () tr) a
variable {R}
theorem t12 {a : List Q} {w s c c' : Dg} (e : a.take 16 = (s.l ++ c.l ++ c'.l ++ w.l).map KeccakPrograms.e) : a.take 12 = (s.l ++ c.l ++ c'.l).map KeccakPrograms.e := (List.take_take (i := 12) (j := 16)).symm.trans (congrArg _ e)
theorem DecW.dec {D w s c c' x} (h : R.DecW D w s c c' x) : R.Dec D s c c' x := have ⟨tr, a, u, e, v⟩ := h; ⟨tr, a, u, t12 e, v⟩
theorem know {P D} (i : R.ImplN P 16) (k : R.N.Know (fun _ => R.tree) (fun _ => R.Φ) D) {l val} {w s c c' : Dg} (u : P.Sat l ((s.l ++ c.l ++ c'.l ++ w.l).getD · 0) val) (g : ∀ j < P.ncall, FamilyFormats.prim R.κ (· ∈ D) (KeccakPrograms.gate l j)) :
    ∃ x, R.DecW D w s c c' x ∧ R.Rel x (pubR c c') := by
  obtain ⟨o, x, (e : _ = (s.l ++ c.l ++ c'.l ++ w.l).map KeccakPrograms.e)⟩ := i _ _ _ _ u g; obtain ⟨tr, a, f⟩ := k () _ x
  refine ⟨_, ⟨tr, o, a, e, rfl⟩, ?_⟩
  rw [Φ, t12 e] at f; convert f using 2 with n
  exact ((congrArg KeccakPrograms.lo (KeccakPrograms.ge _ _)).trans (KeccakPrograms.lo_e _)).symm ▸ (by rw [Nat.add_comm]; rfl)
end Rx
variable {σ τ ρ : Type}
/-- L as a leaf: cid, shape and circuit of lane 1, the program P -/
def lfL (l : Lf) (P : KeccakPrograms.Prog) : Lf := { l with KP := P }
section
variable (V S : Lf) (k : Lk) (R : Rw) (r : ℕ) (lab : List TowerField.K)
structure OkS : Prop where
  L : (lfL S k.PL).Ok
  row : R.ImplN k.PR 16
  lk : k.ok S.KP r lab = true
  cid : V.cid ≠ R.cid ∧ R.hd % 4 = V.hd % 4
/-- 0 wires, 1 cid and places, 2-5 leaf L, 6-7 the row's program -/
def partsS (kv : List KeccakPrograms.HI) (aL aR : AdL τ ρ) : List (Unit → Bool) := [fun _ => k.ok S.KP r lab, fun _ => V.cid ≠ R.cid ∧ R.hd % 4 = V.hd % 4] ++ (lfL S k.PL).parts aL ++ R.parts k.PR kv aR
variable {V S k R r lab}
theorem okS_of {kv} {aL aR : AdL τ ρ} (cb : S.nl.CB = cbQ) (h : ∀ f ∈ partsS V S k R r lab kv aL aR, f () = true) : OkS V S k R r lab := by
  simp only [partsS, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at h
  exact ⟨Lf.ok_of cb h.1.2, Rw.impl h.2, h.1.1.1, h.1.1.2.1⟩
variable {R : Rx} (o : OkS V S k R.toRw r lab)
/-- L's assignment is decoded from the log and meets the circuit C -/
def CelD (C : Dg → (ℕ → TowerField.K) → Prop) (D : V.Lg) (c : Dg) (w : ℕ → TowerField.K) : Prop := Lf.Dec o.L D w ∧ C c w
variable (R) in
def RowD (D : Finset (FamilyFormats.St × FamilyFormats.Cell R.κ)) (s c c' : Dg) (x : ℕ → TowerField.K) : Prop := R.Dec D s c c' x ∧ R.Rel x (pubR c c')
variable (R) in
def RowW (D : Finset (FamilyFormats.St × FamilyFormats.Cell R.κ)) (w s c c' : Dg) (x : ℕ → TowerField.K) : Prop := R.DecW D w s c c' x ∧ R.Rel x (pubR c c')
/-- lanes that meet the rows of the S side on logged calls: one of the calls is SHA3's and shows y; L and the rows decode on the chain, all rows under ONE label rw = c (r + 1) -/
def DownS (C : Dg → (ℕ → TowerField.K) → Prop) (D : V.Lg) : Prop := ∀ y ln, S.Row (FamilyFormats.prim V.κ (· ∈ D)) y ln → ∃ e : Ev,
  (∃ d < S.KP.ncall, let g := KeccakPrograms.gate ln d; g.1 = shaIn (lab ++ (e.c 0).l ++ e.tx.l) ∧ y = ⟨g.2 0, g.2 1, g.2 2, g.2 3⟩) ∧ CelD o C D (e.c r) e.w ∧ ∀ n < r, RowW R D (e.c (r + 1)) y (e.c n) (e.c (n + 1)) (e.x n)
theorem downS {D} (a : Lf.Know o.L D) (b : R.N.Know (fun _ => R.tree) (fun _ => R.Φ) D) : DownS o S.Cell D := fun y ln ⟨⟨_, s⟩, g⟩ => by
  obtain ⟨⟨tx, u⟩, ⟨l, v⟩, w⟩ := Lk.sound o.lk s
  obtain ⟨z, p⟩ := a _ l ⟨v.1, v.calls g⟩
  choose! x h using fun n (m : n < r) => have ⟨_, j⟩ := w n m; have ⟨_, e⟩ := j.1; Rx.know o.row b e (j.calls g)
  exact ⟨⟨k.c ln, tx, z, x⟩, u, p, h⟩
variable (lab) in
/-- the SHA3 call of the evidence -/
def Ev.call (e : Ev) : KeccakPerm.S × KeccakPerm.S := let z := shaIn (lab ++ (e.c 0).l ++ e.tx.l); (z, KeccakPerm.f z)
/-- the call is one of the lanes' calls: any record B of these holds it, so tx is read off the record -/
theorem DownS.faceB {C D} (d : DownS o C D) {y ln} {B : _ → Prop} (a : S.Row RealK y ln) (b : S.Row (FamilyFormats.prim V.κ (· ∈ D)) y ln) (c : ∀ j < S.KP.ncall, B (KeccakPrograms.gate ln j)) :
    ∃ e : Ev, B (e.call lab) ∧ Face r lab (CelD o C D) (RowW R D (e.c (r + 1))) y e :=
  have ⟨e, ⟨j, u, v, w⟩, z⟩ := d _ _ b; ⟨e, by rw [Ev.call, ← v, ← show _ = _ from a.2 j u]; exact c j u, by rw [TowerProofs.SlotPrograms.sha_eq_fast, TowerProofs.SlotPrograms.Fast.sha, ← v, ← show _ = _ from a.2 j u]; exact w, z⟩
theorem DownS.faceW {C D} (d : DownS o C D) {y ln} (a : S.Row RealK y ln) (b : S.Row (FamilyFormats.prim V.κ (· ∈ D)) y ln) : ∃ e : Ev, Face r lab (CelD o C D) (RowW R D (e.c (r + 1))) y e := (d.faceB o a b b.2).imp fun _ x => x.2
theorem DownS.face {C D} (d : DownS o C D) {y ln} (a : S.Row RealK y ln) (b : S.Row (FamilyFormats.prim V.κ (· ∈ D)) y ln) : ∃ e, Face r lab (CelD o C D) (RowD R D) y e :=
  (d.faceW o a b).imp fun _ x => ⟨x.1, x.2.1, fun n u => (x.2.2 n u).imp_left (·.dec)⟩
theorem stepE (h : V.Ok) (s : R.Safe) {D0 Q ω} (a : ω ∈ V.I.con D0) (b : ∀ e ∈ D0, ¬ FamilyFormats.Wf V.κ e.1) (c : D0.card + Q ≤ 2 ^ 130) :
    V.I.Rare (fun D => ¬ (Lf.Know h D ∧ DownS o S.Cell D)) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256)) := by
  have s' : ∀ _ : Unit, IOP.Safe (Cell := FamilyFormats.Cell0 V.κ) (1 / 2 ^ 132) R.Φ R.tree [] := fun _ => s
  have l : ∀ _ : Unit, IOP.Safe (Cell := FamilyFormats.Cell0 V.κ) (1 / 2 ^ 132) (Lf.Φ o.L) (lfL S k.PL).tree [] := fun _ => Lf.safe o.L
  have z := @FamilyFormats.knowRows V.κ Lf.hK {S.cid} {R.cid} S.hd R.hd V.N (lfL S k.PL).N R.N _ _ _ _ _ _ _ _ _ _ rfl o.cid.2 (fun _ _ => o.cid.1) (fun _ => Lf.safe h) l s' (by norm_num) _ _ a b _ c Unit
  exact Ideal.rare _ (R' := fun D : V.Lg => ¬ (V.N.Know (fun _ => V.tree) (fun _ => Lf.Φ h) D ∧ (lfL S k.PL).N.Know (fun _ => (lfL S k.PL).tree) (fun _ => Lf.Φ o.L) D ∧ R.N.Know (fun _ => R.tree) (fun _ => R.Φ) D)) (fun _ => mt fun z => ⟨Lf.know h z.1, downS o (Lf.know _ z.2.1) z.2.2⟩) z
end
variable {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {i : (fam1 adv).ι} {k : Lk} {R : Rx} {r : ℕ} {lab : List TowerField.K} (o : OkS (lV i) (((fam1 adv).t i).lf 1) k R.toRw r lab)
def DownE (D : (lV i).Lg) : Prop := OneAttackerJoin.DownK i D ∧ DownS o (Cel (FTwoLanes.opn i.1) 1) D
/-- the evidence behind an item; the record B holds its SHA3 call -/
def EvB (B : KeccakPerm.S × KeccakPerm.S → Prop) (D : (lV i).Lg) (y : SliceQuantum.Ty) : Prop := if y.1 = 0 then ∃ w, Lf.Dec i.2.2.lf D w ∧ Cel (FTwoLanes.opn i.1) 0 y.2 w else ∃ e : Ev, B (e.call lab) ∧ Face r lab (CelD o (Cel (FTwoLanes.opn i.1) 1) D) (RowW R D (e.c (r + 1))) y.2 e
def EvE (D : (lV i).Lg) := EvB o (FamilyFormats.prim (lV i).κ (· ∈ D)) D
variable {o}
theorem DownE.ev {D} (d : DownE o D) {y : SliceQuantum.Ty} {ln} (l : y.1 < 2) (a : (((fam1 adv).t i).lf y.1).Row RealK y.2 ln) (b : (((fam1 adv).t i).lf y.1).Row (FamilyFormats.prim _ (· ∈ D)) y.2 ln) : EvE o D y := by
  obtain ⟨_ | _ | _, y⟩ := y; exacts [d.1 _ _ b, d.2.faceB o a b b.2, by omega]
variable (o)
attribute [local irreducible] FTwoLanes.opn gs tLanes t1 pinF Cel Im.chk Im.pre chkAt OneAttackerJoin.Got OneAttackerJoin.DownG OneAttackerJoin.DownH Im.claim Rf.Dec EvE in
/-- END: the Keccak step for three formats in one slice, bare leaves, and the chain of OneFin with both lanes decoded (the remaining steps are OneFin's) -/
theorem FinE (s : R.Safe) : let I := FTwoLanes.opn i.1; let t := (fam1 adv).t i; let π := (tH i).π
    (∀ D0 Q, ∀ ω ∈ (lV i).I.con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf (lV i).κ e.1) → D0.card + Q ≤ 2 ^ 130 → (lV i).I.Rare (¬ DownE o ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
    ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).run gB = true →
      (∀ DK, DownE o DK → ∀ b ∈ lf, (∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim _ (· ∈ DK)) c) → EvE o DK (b.1, itemB b.2)) ∧
      ∀ q : Rf ((tH i).vk 0), ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → DownG adv DG → ∃ L V, OneAttackerJoin.Got i DG e L V ∧
        ∀ DH, (∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, prim π (· ∈ DH) c) → DownH q DH → ∃ L' : TLanes.Lv, L'.length ≤ V.length * I.nb ∧
          (∀ y ∈ L', ∃ v ∈ V, ∃ f J, q.Dec DH f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧
          ∀ DK, (∀ y ∈ L ++ L', ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.prim _ (· ∈ DK) (KeccakPrograms.gate y.2 c)) → DownE o DK → I.claim (EvE o DK) e := by
  refine ⟨fun _ _ _ a b c => ?_, fun ptr pa lf ev p => ⟨fun DK d b m c => ?_, fun q e m DG c z => ?_⟩⟩
  · simpa only [DownE, OneAttackerJoin.DownK, Lf.Know, lV, cel] using stepE o i.2.2.lf s a b c
  · obtain ⟨x, -⟩ := gd_ok (p ▸ run_runs gB _)
    have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x _ m); have l := of_decide_eq_true y.1
    obtain ⟨_, u⟩ := row_of (B := fun g => RealK g ∧ FamilyFormats.prim _ (· ∈ DK) g) (kp_eq (a := (adv i.1).1) (f := pinF (FTwoLanes.opn i.1) (adv i.1).2) _ _ l).2
      ((show ((FTwoLanes.opn i.1).leaf b).run KeccakPerm.kL = true from y.2) ▸ OP.runs_of_calls (B := KeccakPrograms.ByteWires.onL fun g => RealK g ∧ FamilyFormats.prim _ (· ∈ DK) g) _ _ fun z n => ⟨by rw [OP.calls_fn _ _ z n]; exact KeccakPerm.kL_f _, c z n⟩)
    exact d.ev l ⟨u.1, fun j n => (u.2 j n).1⟩ ⟨u.1, fun j n => (u.2 j n).2⟩
  refine ((((OneFin (τ := Unit) (ρ := Unit)).2.2.2 i).2.2 q).2 ptr pa lf ev p e m DG c z).imp fun L => .imp fun V => .imp_right fun g DH u d => (g DH u d).imp fun L' x => ⟨x.1, x.2.1, fun DK w z => ?_⟩
  exact (x.2.2 DK (fun y m e j n => w y m j (e ▸ n)) z.1).mono fun y ⟨⟨l, _, m, u⟩, _⟩ => z.ev (nl2 _ ▸ l) u ⟨u.1, fun j n => w _ m j n (u.2 j n)⟩
#print axioms FinE
end TowerProofs.SlotPrograms
