import WordProgramProof.EndTheorem
import WordProgramProof.FormSlotEmbedding
/-! StepK for rows without a link under the seal (V; r rows of r formats, r SHA3 calls). Logs are asked on the slices only. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.SlotPrograms
open TowerProofs.BlakeCipher SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL
/-- chain words c_0..c_r = A and rw = c_(r+1), txid, j, the rows' witness words -/
structure EvP where
  c : ℕ → Dg
  tx : Dg
  j : BitVec 16
  x : ℕ → ℕ → TowerField.K
/-- the input of the call that gives the label of row n + 1 -/
def EvP.i (e : EvP) (r : ℕ) (lab : List TowerField.K) (n : ℕ) : KeccakPerm.S := shaJ (lab ++ (e.c r).l ++ e.tx.l) e.j (n + 1)
/-- WHAT THE JOIN HANDS OVER for an S word y; Row n w s c c' x: a row of format n on (s, c, c', w) has the witness x -/
def FaceP (r : ℕ) (lab : List TowerField.K) (z : Dg) (Row : ℕ → Dg → Dg → Dg → Dg → (ℕ → TowerField.K) → Prop) (y : Dg) (e : EvP) : Prop :=
  y = dg (KeccakPerm.f (e.i r lab 0)) ∧ e.c 0 = z ∧ ∀ n < r, Row n (e.c (r + 1)) (dg (KeccakPerm.f (e.i r lab n))) (e.c n) (e.c (n + 1)) (e.x n)
variable {σ τ ρ : Type}
section
variable (V S : Lf) (k : Lp) (R : ℕ → Rw) (r : ℕ) (lab : List TowerField.K) (z : Dg)
structure OkP : Prop where
  row : ∀ n < r, (R n).ImplN (k.PR n) 16
  lk : k.ok S.KP r lab z = true
  cid : ∀ n < r, (V.cid ≠ (R n).cid ∧ (R n).hd % 4 = 0) ∧ ∀ m < r, (R n).cid = (R m).cid → n = m
/-- 0 wires, 1 cids and places, then two parts a row -/
def partsP (kv : ℕ → List KeccakPrograms.HI) (a : ℕ → AdL τ ρ) : List (Unit → Bool) := [fun _ => k.ok S.KP r lab z, fun _ => (List.range r).all fun n => (V.cid ≠ (R n).cid ∧ (R n).hd % 4 = 0) && (List.range r).all fun m => (R n).cid = (R m).cid → n = m] ++
  (List.range r).flatMap fun n => (R n).parts (k.PR n) (kv n) (a n)
variable {V S k R r lab z}
theorem okP_of {kv} {a : ℕ → AdL τ ρ} (h : ∀ f ∈ partsP V S k R r lab z kv a, f () = true) : OkP V S k R r lab z := by
  simp only [partsP, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun n u => Rw.impl (h.2 n u), h.1.1, h.1.2.1⟩
variable (V S r lab z) (R : ℕ → Rx) in
/-- lanes that meet the rows of the S side, their calls on the slice logged: r calls in a row are SHA3's, the first shows y, the rows decode under their digests -/
def DownP (D : V.Lg) : Prop := ∀ y ln, S.Row (FamilyFormats.sl (FamilyFormats.prim V.κ (· ∈ D))) y ln → ∃ (e : EvP) (q : ℕ), y = dg (KeccakPrograms.gate ln q).2 ∧ (e.c 0 = z ∧ 0 < r) ∧ ∀ n < r, q + n < S.KP.ncall ∧ (KeccakPrograms.gate ln (q + n)).1 = e.i r lab n ∧
  RowW (R n) D (e.c (r + 1)) (dg (KeccakPrograms.gate ln (q + n)).2) (e.c n) (e.c (n + 1)) (e.x n)
variable {R : ℕ → Rx}
/-- the r calls are calls of the lanes: any record B of these holds them, so tx and j are read off the record -/
theorem DownP.faceB {D} (d : DownP V S r lab z R D) {y ln} {B : _ → Prop} (a : S.Row RealK y ln) (b : S.Row (FamilyFormats.sl (FamilyFormats.prim V.κ (· ∈ D))) y ln) (c : ∀ j < S.KP.ncall, B (KeccakPrograms.gate ln j)) :
    ∃ e : EvP, (∀ n < r, B (e.i r lab n, KeccakPerm.f (e.i r lab n))) ∧ FaceP r lab z (fun n => RowW (R n) D) y e :=
  have ⟨e, q, u, v, w⟩ := d _ _ b; have g : ∀ n < r, KeccakPerm.f (e.i r lab n) = (KeccakPrograms.gate ln (q + n)).2 := fun n m => (w n m).2.1 ▸ (a.2 _ (w n m).1).symm
  ⟨e, fun n m => by rw [g n m, ← (w n m).2.1]; exact c _ (w n m).1, g 0 v.2 ▸ u, v.1, fun n m => g n m ▸ (w n m).2.2⟩
theorem shaJ_off (l j n) : ¬ FamilyFormats.Sl (shaJ l j n) := fun h => absurd h.1.1 (by decide : ¬ 1 ≤ (0 : TowerField.K).toNat / 2 ^ 32 % 2 ^ 8)
theorem stepP (o : OkP V S k (fun n => (R n).toRw) r lab z) (h : V.Ok) {x} (s : ∀ n < r, (R n).Safe x) (u : x ≤ 4 + V.nl.mx) : StepK V x fun D => KnowBlock h D ∧ DownP V S r lab z R D := by
  have := @FamilyFormats.knowC V.κ Lf.hK (Option (Fin r)) _ (·.elim {V.cid} fun n => {(R n).cid}) (·.elim V.hd fun n => (R n).hd) (fun | none => V.N | some n => (R n).N) (fun | none => fun _ => V.tree | some n => fun _ => (R n).tree)
    (fun | none => fun _ => Lf.Φ8 h | some n => fun _ => (R n).Φ) _ (fun | none, none, _, _, _ => rfl | none, some n, _, _, e => ((o.cid n n.2).1.1 e).elim | some n, none, _, _, e => ((o.cid n n.2).1.1 e.symm).elim | some n, some m, _, _, e => congrArg some (Fin.ext ((o.cid n n.2).2 m m.2 e)))
    0 (fun | none => .inl rfl | some n => .inr (o.cid n n.2).1.2) (fun | none, _ => (Lf.safeY h u).2 | some n, _ => s n n.2) rfl rfl x (by have := GeneratorTree.mx8 (s := V.nl); omega) rfl
  refine StepK.imp this fun D y => ⟨knowLeaf h (y none), fun _ ln ⟨⟨_, s⟩, g⟩ => ?_⟩
  obtain ⟨q, tx, j, a, w⟩ := Lp.sound o.lk s
  choose! x b using fun n (m : n < r) => have ⟨_, c⟩ := (w n m).2.2; have ⟨_, e⟩ := c.1; Rx.know (o.row n m) (y (some ⟨n, m⟩)) e (c.calls g)
  exact ⟨⟨k.c z ln, tx, j, x⟩, q, a, ⟨rfl, by have := o.lk; simp only [Lp.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.1.1.2⟩, fun n m => ⟨(w n m).1, (w n m).2.1, b n m⟩⟩
end
#print axioms stepP
end TowerProofs.SlotPrograms
