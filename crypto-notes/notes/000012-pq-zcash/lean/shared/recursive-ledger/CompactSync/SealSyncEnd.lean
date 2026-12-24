import CompactSync.BoundedSyncEnd
import LedgerRules.BoundedSeal
import LedgerRules.PlainLedgerEnd
/-! The node that syncs from bounded seals (CovA, SynA.cov): StepQa and the chain (ChainQa), for every image that okX admits; the steps of any end of the seal apply. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
open Leaf (Dg d4)
/-- the tests of blockP on lengths -/
def One (J : Im) (cut : Ask → List ByteArray) (q : Ask) : Prop := let C := (q.1.list true).map encW; C.length ≤ J.big * (cut q).length ∧ ((q.1.table.map encW).getLast? = some TL.mark → C.length ≤ J.big)
theorem hasOne {J : Im} {cut v s M q ev} (z : ∀ c ∈ q.1, 0 < c.2) (k : One J cut (stmM M q, ev)) (o : ∀ e ∈ obsQ J cut (stmM M q, ev), Im.claimX v s e) :
    ∀ c ∈ q.1, s (encW c.1.2.2) ∧ ∃ a ∈ q.2.take c.2, v (encW c.1.1) (encW a) := fun c m => by
  simp only [One, obsQ, stmM_eq] at k o
  obtain ⟨j, u, a, b⟩ := two_at (f := fun c : (W4 × W4 × W4) × ℕ => encW c.1.1) (g := fun c => encW c.1.2.2) m
  have y := fun i w => @claimX_bound _ _ _ _ _ _ _ ⟨k.1, k.2 (by simp [tailU, ← append_assoc])⟩ (by simp [length_flatMap, mul_comm]) o i w
  obtain ⟨_, i, x⟩ := (if_pos (Nat.mul_mod_right ..)).mp (y _ _ a)
  rw [Nat.mul_div_cancel_left _ two_pos, show (q.1.map (·.2 - 1)).getD j 0 + 1 = c.2 by have := z c m; simp [u]; omega, ← map_take] at i
  obtain ⟨A, h, rfl⟩ := mem_map.1 i
  exact ⟨(if_neg (by omega)).mp (y _ _ b), A, fillT_mem (z c m) h, x⟩
variable {τ ρ : Type} {adv : ByteArray → (ℕ → AdF) × Crt} (I : Inst) (P : Par) (Hs : Hist) (Ln : Lane W4) (i : (famX τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × (ℕ → TowerField.K)) → Prop)
def StepQa (D : TShort.LgShort) : Prop := let J := opn i.1; ∀ ptr pa (cut : Ask → _) Ck ch st A, CovA I P Hs Ln Ck ch st A →
  (∀ q ∈ A, Ck q = true → One J cut q ∧ ∀ e ∈ obsQ J cut q, (chkX i.1 ptr pa e).Runs (TowerProofs.GSeal.prim (· ∈ D)) true) →
  ∃ X : List (Ob × _), X.map (·.1) = A.flatMap (obsQ J cut) ∧ (∀ x ∈ X, GotQ i D x) ∧ PlayL I P Hs Ln i Bt.RealK (X.flatMap tabs) ch st
def ChainQa : Prop := let J := opn i.1; let t := (famX τ ρ adv).t i
  ∀ ptr pa cut ch st A, CovA I P Hs Ln (stampQ J cut (J.preX ptr pa)) ch st A →
  ∀ DG, (∀ e ∈ A.flatMap (obsQ J cut), ∀ c ∈ (chkX i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → StepQa I P Hs Ln i DG →
  ∃ X : List (Ob × _), X.map (·.1) = A.flatMap (obsQ J cut) ∧ (∀ x ∈ X, GotQ i DG x) ∧ let L := X.flatMap tabs
  ∀ DK, (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 c)) → StepKQ I P Hs Ln i Φ DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ L.length ∧ (∀ w ∈ W, DecK (hkX i) DK w.1 w.2) ∧ Φ ch (W.map fun w => (w.1 == 0, w.2))
variable {I P Hs Ln i Φ}
section
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.chkSeal Im.preX chkX
theorem stepQa {D} (d : Down1 τ ρ adv D i) : StepQa I P Hs Ln i D := fun ptr pa cut _ _ _ A a k => by
  obtain ⟨x, y⟩ := a; let t := (famX τ ρ adv).t i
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
  have cl : ∀ q ∈ A, ∀ o ∈ obsQ (opn i.1) cut q, Im.claimX (fun y A => ∃ ln, ((0, y), ln) ∈ X.flatMap tabs ∧ (t.lf 0).Row Bt.RealK y ln ∧ anc ln = A) (fun y => ∃ ln, ((1, y), ln) ∈ X.flatMap tabs ∧ (t.lf 1).Row Bt.RealK y ln) o := fun q v o w0 j l y e => by
    obtain ⟨z, w, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w0⟩ : o ∈ X.map (·.1))
    have := (g z w).2 j l y e; split at this <;> simp only [*, ite_true, ite_false]
    exacts [this.imp fun _ => .imp_right (.imp fun _ => .imp_left fun p => mem_flatMap.2 ⟨z, w, p⟩), this.imp fun _ => .imp_left fun p => mem_flatMap.2 ⟨z, w, p⟩]
  refine ⟨X, u, fun z m => (g z m).1, y.mono ?_⟩
  rintro q (⟨y, v, s1, s2⟩ | ⟨b, ev, v, p, _, mb, s1, s2⟩) c w
  · exact s2 ▸ hasQ (I := I) (length_map encW ▸ (k y v (x y v)).1.1) (cl y v) c (s1 w)
  · cases mem_singleton.1 mb
    exact (hasOne (M := 8192) p (k _ v (x _ v)).1 (cl _ v) _ (s2 c w)).imp_right (.imp fun _ z => ⟨.inl (prefix_iff_eq_take.1 s1 ▸ z.1), z.2⟩)
theorem chainQa : ChainQa I P Hs Ln i Φ := fun ptr pa cut ch st A a DG r g => by
  obtain ⟨_, _, o⟩ := i.2
  refine (g ptr pa cut _ _ _ _ a fun q m k => ?_).imp fun X y => ⟨y.1, y.2.1, fun DK r0 d0 => (d0 _).imp fun W u =>
    ⟨u.1, u.2.1, u.2.2 ch st (y.2.2.mono fun _ => .mono (fun _ _ => .imp fun _ v => ⟨v.1, ⟨v.2.1.1, fun j l => r0 _ v.1 j l (v.2.1.2 j l)⟩, v.2.2⟩) fun _ => .imp fun _ v => ⟨v.1, v.2.1, fun j l => r0 _ v.1 j l (v.2.2 j l)⟩)⟩⟩
  obtain ⟨l, u⟩ := TowerProofs.GSeal.ImagePinning.gd_ok ((show OP.run _ _ = true from k) ▸ TowerProofs.GSeal.ImagePinning.run_runs TowerProofs.GSeal.ImagePinning.gB _)
  exact ⟨l, fun e v => by
    have z := OP.runs_of_calls _ _ (r e (mem_flatMap.2 ⟨q, m, v⟩)); rwa [show (chkX i.1 ptr pa e).run TowerProofs.GSeal.ImagePinning.gB = true from (chkX_eq (okX_all o).1.2).trans (Im.run_of (chksSeal_run _ u e v))] at z⟩
end
/-- the node's rule closedTop gives the premise; top = sealTop, or sealBlock by block1_B -/
theorem CovA.sealed {J : Im} {ch s A cap p top} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (w : ∀ l t b, top l t b = true → sealTop J p l t b = true) (h : CovA I P Hs Ln (fun q => closedTop cap top (q.1, bl q.2)) ch s A) : CovA I P Hs Ln (stampQ J (cutQ J bl) p) ch s A := ⟨fun q m => by
  obtain ⟨b, e, k⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 (h.1 q m)).2
  rw [stampQ, cutQ, show openTop (bl q.2) = some b from e]; exact w _ _ _ k, h.2⟩
variable (I P Hs Ln i Φ)
attribute [local irreducible] opn Im.okX Im.mX StepQa ChainQa Down1 QGB in
/-- the end-to-end statement for the syncing node, at the seals' margin, classical and quantum -/
theorem syncQ : ((∀ Q, TowerProofs.GSeal.ideal.Rare (¬ StepQa I P Hs Ln i ·) ∅ Q (Q * (1 / 2 ^ (128 + (opn i.1).mX)) + Q ^ 2 / 2 ^ 257)) ∧ ∀ T, QGB T (¬ StepQa I P Hs Ln i ·) (1 / 2 ^ (128 + (opn i.1).mX))) ∧ ChainQa I P Hs Ln i Φ :=
  have v := FinGSeal (τ := τ) (ρ := ρ) (adv := adv) (opn i.1).mX
  ⟨⟨fun Q => rare_mono (fun _ => mt fun k => stepQa (k i le_rfl)) (v.1 Q), fun T => (v.2 T).imp fun _ => mt fun k => stepQa (k i le_rfl)⟩, chainQa⟩
#print axioms syncQ
#print axioms CovA.sealed
end CompiledCircuits
