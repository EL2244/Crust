import WordProgramProof.LeafLayout
import WordProgramProof.SlotEmbedding
import WordProgramProof.TwoPlaceFamilies
/-! StepK of the row profile (V with its anchor; L, r rows, the SHA3 call). The row format enters by its reference and ONE property, Safe. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.SlotPrograms
open TowerProofs.BlakeCipher SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL
/-- a row format with its extractor and relation (witness words, public inputs) -/
structure Rx extends Rw where
  ex : List (Tab (List TowerField.K)) → List Q × List Q → ℕ → TowerField.K
  Rel : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop
namespace Rx
variable (R : Rx)
def Φ (T : List (Tab (List TowerField.K))) (a : List Q × List Q) : Prop := R.Rel (R.ex T a) fun n => KeccakPrograms.lo ((a.2.take 12).getD (4 + n) 0)
/-- round-by-round knowledge at margin x -/
def Safe (x : ℕ) : Prop := R.tree.Safe (1 / 2 ^ (128 + x)) R.Φ []
/-- x is decoded from a transcript on (s, c, c') that the log D accepts -/
def Dec (D : Finset (FamilyFormats.St × FamilyFormats.Cell R.κ)) (s c c' : Dg) (x : ℕ → TowerField.K) : Prop :=
  ∃ tr a, R.N.fmt.Acc (· ∈ D) () (FamilyFormats.up R.tree) [] tr a ∧ a.2.take 12 = (s.l ++ c.l ++ c'.l).map KeccakPrograms.e ∧ x = R.ex (R.N.fmt.tabs (· ∈ D) () tr) a
/-- the same, and step 0 holds the label w -/
def DecW (D : Finset (FamilyFormats.St × FamilyFormats.Cell R.κ)) (w s c c' : Dg) (x : ℕ → TowerField.K) : Prop :=
  ∃ tr a, R.N.fmt.Acc (· ∈ D) () (FamilyFormats.up R.tree) [] tr a ∧ a.2.take 16 = (s.l ++ c.l ++ c'.l ++ w.l).map KeccakPrograms.e ∧ x = R.ex (R.N.fmt.tabs (· ∈ D) () tr) a
variable {R}
theorem Safe.le {x y} (s : R.Safe x) (l : y ≤ x) : R.Safe y := IOP.Safe.mono (epsX (by omega)) (fun _ _ _ z => z) s
theorem t12 {a : List Q} {w s c c' : Dg} (e : a.take 16 = (s.l ++ c.l ++ c'.l ++ w.l).map KeccakPrograms.e) : a.take 12 = (s.l ++ c.l ++ c'.l).map KeccakPrograms.e := (List.take_take (i := 12) (j := 16)).symm.trans (congrArg _ e)
theorem DecW.dec {D w s c c' x} (h : R.DecW D w s c c' x) : R.Dec D s c c' x := have ⟨tr, a, u, e, v⟩ := h; ⟨tr, a, u, t12 e, v⟩
theorem know {P D} (i : R.ImplN P 16) (k : R.N.Know (fun _ => R.tree) (fun _ => R.Φ) D) {l val} {w s c c' : Dg} (u : P.Sat l ((s.l ++ c.l ++ c'.l ++ w.l).getD · 0) val) (g : ∀ j < P.ncall, FamilyFormats.sl (FamilyFormats.prim R.κ (· ∈ D)) (KeccakPrograms.gate l j)) :
    ∃ x, R.DecW D w s c c' x ∧ R.Rel x (pubR c c') := by
  obtain ⟨o, x, (e : _ = (s.l ++ c.l ++ c'.l ++ w.l).map KeccakPrograms.e)⟩ := i _ _ _ _ u g; obtain ⟨tr, a, f⟩ := k () _ (x.sl (show 64 ≤ _ by norm_num) rfl)
  refine ⟨_, ⟨tr, o, a, e, rfl⟩, ?_⟩
  rw [Φ, t12 e] at f; convert f using 2 with n
  exact ((congrArg KeccakPrograms.lo (KeccakPrograms.ge _ _)).trans (KeccakPrograms.lo_e _)).symm ▸ (by rw [Nat.add_comm]; rfl)
end Rx
variable {σ τ ρ : Type}
/-- L as a leaf: cid, shape and circuit of lane 1, the program P -/
def lfL (l : Lf) (P : KeccakPrograms.Prog) : Lf := { l with KP := P }
/-- Lf.Know with the log asked on the slice only -/
def KnowN {l : Lf} (h : l.Ok) (C : Dg → (ℕ → TowerField.K) → Prop) (D : l.Lg) : Prop := ∀ y ln, l.Row (FamilyFormats.sl (FamilyFormats.prim l.κ (· ∈ D))) y ln → ∃ w, Lf.Dec h D w ∧ C y w
theorem knowN {l : Lf} (h : l.Ok) {D} (k : l.N.Know (fun _ => l.tree) (fun _ => Lf.Φ h) D) : KnowN h l.Cell D := fun y _ r =>
  have ⟨_, x⟩ := r.ex h; have ⟨tr, a, f⟩ := k () _ (x.sl Lf.hK rfl); ⟨_, ⟨tr, _, a, rfl⟩, f y rfl⟩
/-- and the K words of block 0 are the lanes after the item (the anchor) -/
def KnowBlock {l : Lf} (h : l.Ok) (D : l.Lg) : Prop := ∀ y ln, l.Row (FamilyFormats.sl (FamilyFormats.prim l.κ (· ∈ D))) y ln → ∃ w, Lf.Dec h D w ∧ l.Cell y w ∧ ∀ i < 8, i < l.nl.xq → w (l.o + (8 + i)) = ln (16 + 2 * i)
theorem knowLeaf {l : Lf} (h : l.Ok) {D} (k : l.N.Know (fun _ => l.tree) (fun _ => Lf.Φ8 h) D) : KnowBlock h D := fun y _ r =>
  have ⟨_, x, z⟩ := r.ex8 h; have ⟨tr, a, f⟩ := k () _ (x.sl Lf.hK rfl); ⟨_, ⟨tr, _, a, rfl⟩, f.1 y rfl, fun i u v => by simpa only [KeccakPrograms.lo_e] using congrArg KeccakPrograms.lo ((f.2.2 i u v).trans (z i v ((Nat.add_lt_add_left v 4).trans_le f.2.1)))⟩
theorem wide {l : Lf} {B y ln} (r : l.Row B y ln) : l.Row (FamilyFormats.sl B) y ln := ⟨r.1, fun c u _ => r.2 c u⟩
/-- the SHA3 call is off the slice -/
theorem sha_off (l) : ¬ FamilyFormats.Sl (shaIn l) := fun h => absurd h.1.1 (by decide : ¬ 1 ≤ (0 : TowerField.K).toNat / 2 ^ 32 % 2 ^ 8)
section
variable (V S : Lf) (k : Lk) (R : Rw) (r : ℕ) (lab : List TowerField.K)
structure OkS : Prop where
  L : (lfL S k.PL).Ok
  row : R.ImplN k.PR 16
  lk : k.ok S.KP r lab = true
  cid : (V.cid ≠ S.cid ∧ V.cid ≠ R.cid ∧ R.cid ≠ S.cid) ∧ S.nl.xq = 4 ∧ (R.hd % 4 = V.hd % 4 ∨ R.hd % 4 = S.hd % 4)
/-- 0 wires, 1 cid and places, 2-5 leaf L, 6-7 the row's program -/
def partsS (kv : List KeccakPrograms.HI) (aL aR : AdL τ ρ) : List (Unit → Bool) := [fun _ => k.ok S.KP r lab, fun _ => (V.cid ≠ S.cid ∧ V.cid ≠ R.cid ∧ R.cid ≠ S.cid) ∧ S.nl.xq = 4 ∧ (R.hd % 4 = V.hd % 4 ∨ R.hd % 4 = S.hd % 4)] ++ (lfL S k.PL).parts aL ++ R.parts k.PR kv aR
variable {V S k R r lab}
theorem okS_of {kv} {aL aR : AdL τ ρ} (cb : S.nl.CB = cbQ) (h : ∀ f ∈ partsS V S k R r lab kv aL aR, f () = true) : OkS V S k R r lab := by
  simp only [partsS, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at h
  exact ⟨Lf.ok_of cb h.1.2, Rw.impl h.2, h.1.1.1, h.1.1.2.1⟩
variable {R : Rx} (o : OkS V S k R.toRw r lab)
/-- L's assignment is decoded from the log, meets the circuit C on the item c and shows z as its second word -/
def CelD (C : Dg → (ℕ → TowerField.K) → Prop) (D : V.Lg) (z c : Dg) (w : ℕ → TowerField.K) : Prop := Lf.Dec o.L D w ∧ C c w ∧ d4 w (S.o + 8) = z
variable (R) in
def RowD (D : Finset (FamilyFormats.St × FamilyFormats.Cell R.κ)) (s c c' : Dg) (x : ℕ → TowerField.K) : Prop := R.Dec D s c c' x ∧ R.Rel x (pubR c c')
variable (R) in
def RowW (D : Finset (FamilyFormats.St × FamilyFormats.Cell R.κ)) (w s c c' : Dg) (x : ℕ → TowerField.K) : Prop := R.DecW D w s c c' x ∧ R.Rel x (pubR c c')
/-- lanes that meet the rows of the S side, their calls on the slice logged: one of the calls is SHA3's and shows y; L decodes on (c_r, c_0); Row holds on the chain under ONE label rw = c (r + 1) -/
def DownS (C : Dg → (ℕ → TowerField.K) → Prop) (Row : Dg → Dg → Dg → Dg → (ℕ → TowerField.K) → Prop) (D : V.Lg) : Prop := ∀ y ln, S.Row (FamilyFormats.sl (FamilyFormats.prim V.κ (· ∈ D))) y ln → ∃ e : Ev,
  (∃ d < S.KP.ncall, let g := KeccakPrograms.gate ln d; g.1 = shaIn (lab ++ (e.c 0).l ++ e.tx.l) ∧ y = ⟨g.2 0, g.2 1, g.2 2, g.2 3⟩) ∧ CelD o C D (e.c 0) (e.c r) e.w ∧ ∀ n < r, Row (e.c (r + 1)) y (e.c n) (e.c (n + 1)) (e.x n)
theorem downS {D Row} (a : KnowBlock o.L D) (b : ∀ l val (w s c c' : Dg), k.PR.Sat l ((s.l ++ c.l ++ c'.l ++ w.l).getD · 0) val → (∀ j < k.PR.ncall, FamilyFormats.sl (FamilyFormats.prim R.κ (· ∈ D)) (KeccakPrograms.gate l j)) → ∃ x, Row w s c c' x) :
    DownS o S.Cell Row D := fun y ln ⟨⟨_, s⟩, g⟩ => by
  obtain ⟨⟨tx, u⟩, ⟨l, v, t⟩, w⟩ := Lk.sound o.lk s
  obtain ⟨z, p, q, m⟩ := a _ l ⟨v.1, v.calls g⟩
  replace m := fun i (j : i < 4) => m i (by omega) (j.trans_eq o.cid.2.1.symm)
  choose! x h using fun n (m : n < r) => have ⟨_, j⟩ := w n m; have ⟨_, e⟩ := j.1; b _ _ _ _ _ _ e (j.calls g)
  exact ⟨⟨k.c ln, tx, z, x⟩, u, ⟨p, q, (Leaf.D.ext (m 0 (by omega)) (m 1 (by omega)) (m 2 (by omega)) (m 3 (by omega))).trans t.symm⟩, h⟩
variable (lab) in
/-- the SHA3 call of the evidence -/
def Ev.call (e : Ev) : KeccakPerm.S × KeccakPerm.S := let z := shaIn (lab ++ (e.c 0).l ++ e.tx.l); (z, KeccakPerm.f z)
/-- the call is one of the lanes' calls: any record B of these holds it, so tx is read off the record -/
theorem DownS.faceB {C Row D} (d : DownS o C Row D) {y ln} {B : _ → Prop} (a : S.Row RealK y ln) (b : S.Row (FamilyFormats.sl (FamilyFormats.prim V.κ (· ∈ D))) y ln) (c : ∀ j < S.KP.ncall, B (KeccakPrograms.gate ln j)) :
    ∃ e : Ev, B (e.call lab) ∧ Face r lab (CelD o C D (e.c 0)) (Row (e.c (r + 1))) y e :=
  have ⟨e, ⟨j, u, v, w⟩, z⟩ := d _ _ b; ⟨e, by rw [Ev.call, ← v, ← show _ = _ from a.2 j u]; exact c j u, by rw [TowerProofs.SlotPrograms.sha_eq_fast, TowerProofs.SlotPrograms.Fast.sha, ← v, ← show _ = _ from a.2 j u]; exact w, z⟩
variable (V) in
/-- StepK for the event E at margin x: Keccak-f a random permutation asked both ways, set-up calls D0 given; quantum callers of a random function on the cells -/
def StepK (x : ℕ) (E : V.Lg → Prop) : Prop := (∀ D0 (Q : ℕ), ∀ ω ∈ V.I.con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf V.κ e.1) → V.I.Rare (¬ E ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + x)) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
  ∀ T, FamilyFormats.QK V.κ T (¬ E ·) (1 / 2 ^ (128 + x))
theorem StepK.imp {x E E'} (k : StepK V x E) (i : ∀ D, E D → E' D) : StepK V x E' := ⟨fun _ Q ω a b => (k.1 _ Q ω a b).imp fun D => mt (i D), fun T => (k.2 T).imp fun D => mt (i D)⟩
/-- V alone, at its own margin, whatever else is in the slice -/
theorem stepV (h : V.Ok) {x} (u : x ≤ 4 + V.nl.mx) : StepK V x (KnowBlock h) := StepK.imp (@FamilyFormats.knowA V.κ Lf.hK Unit _ (fun _ => {V.cid}) (fun _ => V.hd) (fun _ => V.N) (fun _ _ => V.tree) (fun _ _ => Lf.Φ8 h) _
  (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => (Lf.safeY h u).2) rfl rfl x (by have := GeneratorTree.mx8 (s := V.nl); omega) rfl) fun _ y => knowLeaf h (y ())
variable (h : V.Ok) {x : ℕ} (u : x ≤ 4 + V.nl.mx ∧ x ≤ 4 + S.nl.mx)
include u
/-- V and L alone, at their margin; no row is read -/
theorem stepVL : StepK V x fun D => KnowBlock h D ∧ DownS o S.Cell (fun _ _ _ _ _ => True) D := StepK.imp (@FamilyFormats.knowC V.κ Lf.hK Bool _ (cond · {V.cid} {S.cid}) (cond · V.hd S.hd) (fun | true => V.N | false => (lfL S k.PL).N)
  (fun | true => fun _ => V.tree | false => fun _ => (lfL S k.PL).tree) (fun | true => fun _ => Lf.Φ8 h | false => fun _ => Lf.Φ8 o.L) _ (fun | true, true, _, _, _ | false, false, _, _, _ => rfl | true, false, _, _, e => (o.cid.1.1 e).elim | false, true, _, _, e => (o.cid.1.1 e.symm).elim)
  S.hd (fun | true => .inl rfl | false => .inr rfl) (fun | true, _ => (Lf.safeY h u.1).2 | false, _ => (Lf.safeY o.L u.2).2) rfl rfl x (by have := GeneratorTree.mx8 (s := V.nl); omega) rfl)
  fun _ y => ⟨knowLeaf h (y true), downS o (knowLeaf _ (y false)) fun _ _ _ _ _ _ _ _ => ⟨0, trivial⟩⟩
theorem stepE (s : R.Safe x) : StepK V x fun D => KnowBlock h D ∧ DownS o S.Cell (RowW R D) D := StepK.imp (@FamilyFormats.knowC V.κ Lf.hK (Option Bool) _ (·.elim {R.cid} (cond · {V.cid} {S.cid})) (·.elim R.hd (cond · V.hd S.hd))
  (fun | none => R.N | some true => V.N | some false => (lfL S k.PL).N) (fun | none => fun _ => R.tree | some true => fun _ => V.tree | some false => fun _ => (lfL S k.PL).tree)
  (fun | none => fun _ => R.Φ | some true => fun _ => Lf.Φ8 h | some false => fun _ => Lf.Φ8 o.L) _ (fun
    | none, none, _, _, _ | some true, some true, _, _, _ | some false, some false, _, _, _ => rfl | some true, some false, _, _, e => (o.cid.1.1 e).elim | some false, some true, _, _, e => (o.cid.1.1 e.symm).elim
    | some true, none, _, _, e => (o.cid.1.2.1 e).elim | none, some true, _, _, e => (o.cid.1.2.1 e.symm).elim | none, some false, _, _, e => (o.cid.1.2.2 e).elim | some false, none, _, _, e => (o.cid.1.2.2 e.symm).elim)
  S.hd (fun | none => o.cid.2.2 | some true => .inl rfl | some false => .inr rfl) (fun | none, _ => s | some true, _ => (Lf.safeY h u.1).2 | some false, _ => (Lf.safeY o.L u.2).2) rfl rfl x (by have := GeneratorTree.mx8 (s := V.nl); omega) rfl)
  fun _ y => ⟨knowLeaf h (y (some true)), downS o (knowLeaf _ (y (some false))) fun _ _ _ _ _ _ => Rx.know o.row (y none)⟩
end
#print axioms stepVL
#print axioms stepE
end TowerProofs.SlotPrograms
