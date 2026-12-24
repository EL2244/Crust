import CompactSync.BoundedProofBytes
import CompactSync.SyncingNodeChains
import CompactSync.BoundedTops
import LedgerRules.BoundedTop
import LedgerRules.ChildStepFree
/-! imageBase_end for the node that syncs from compact evidence: same test, same image, same four steps, same bounds, same end. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
section
open LedgerRules.Safe.Fam
variable {I : Inst} {P : Par} {Hs : Hist} {Ln : Lane W4} {L : Lim} {Ck : Ask → Bool} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Hs.S W4)} {A : List Ask}
def SubA (A : List Ask) (q : StmTop W4) : Prop := Sub A q ∨ ∃ b e, (stmU b, e) ∈ A ∧ (∀ c ∈ b.1, 0 < c.2) ∧ SubB [b] q
theorem SubA.mono {B q} (i : A ⊆ B) : SubA A q → SubA B q := .imp (.mono i) fun ⟨b, e, m, z⟩ => ⟨b, e, i m, z⟩
variable (I P Hs Ln Ck) in
def CovA (ch : List (Blk W4 × List (Mt W4))) (s : St W4 (Hs.S W4)) (A : List Ask) : Prop := (∀ q ∈ A, Ck q = true) ∧ NodeTop I P Hs Ln (SubA A) ch s
theorem entry_ok {G x} {r t : OutC Hs Ln} (e : entry I.o P Hs L Ln Ck G r x = .ok t) : ∃ b, t.ch = b :: r.ch ∧ applyL I.o P Hs Ln r.s b.1 b.2 = .ok t.s ∧ r.asked ⊆ t.asked ∧ r.owed ⊆ t.owed ∧
    ((∀ q ∈ r.asked, Ck q = true) → ∀ q ∈ t.asked, Ck q = true) ∧ ∀ k ∈ b.1, Pend G.length t.asked t.owed (stmTop I.o P r.s.1 k) := by
  unfold entry at e; split at e
  · cases u : stepC I.o P Hs L Ln G r.s x.1 x.2.2 with
    | error => rw [u] at e; cases e
    | ok z => rw [u] at e; cases e; have u := stepC_ok u
              exact ⟨_, rfl, u.1, Subset.refl _, subset_append_left .., id, fun p m => have ⟨j, a, b⟩ := u.2 p m; .inr ⟨j, a, mem_append_right _ b⟩⟩
  · cases u : checkTop I.o P Hs L Ln Ck r.s x.1 x.2.2 with
    | error => rw [u] at e; cases e
    | ok z =>
      rw [u] at e; cases e; obtain ⟨a, c⟩ := checkTop_ok.1 u
      have a := check_evs (s' := z.1) (b := z.2.1) (ms := z.2.2) ((checkBlock_ok ..).1 a).1
      exact ⟨_, rfl, a.1, subset_append_right .., Subset.refl _, fun k => forall_mem_append.2 ⟨c, k⟩, fun p m => have ⟨_, m, _⟩ := a.2 p m; .inl ⟨_, mem_append_left _ (mem_map_of_mem m), Subset.refl _, rfl⟩⟩
theorem foldA {G} {Z : StmTop W4 → Prop} : ∀ {xs : List EntC} {r r' : OutC Hs Ln}, xs.foldlM (entryA I.o P Hs L Ln Ck G) r = .ok r' →
    (∀ q ∈ r.asked, Ck q = true) ∧ NodeTop I P Hs Ln (fun q => Z q ∨ Pend G.length r.asked r.owed q) (r.ch ++ ch) r.s.1 →
    (∀ q ∈ r'.asked, Ck q = true) ∧ NodeTop I P Hs Ln (fun q => Z q ∨ Pend G.length r'.asked r'.owed q) (r'.ch ++ ch) r'.s.1
  | [], _, _, h, k => by cases h; exact k
  | x :: xs, r, r', h, k => by
    rw [foldlM_cons] at h
    cases e : entryA I.o P Hs L Ln Ck G r x with
    | error => rw [e] at h; cases h
    | ok t =>
      rw [e] at h; obtain ⟨b, a1, a2, a3, a4, a5, a6⟩ := entry_ok e; rw [cutsA, length_map] at a6
      exact foldA h ⟨a5 k.1, a1 ▸ .cons (l := r.s.2) (k.2.mono fun _ => .imp_right (.imp (.mono a3) fun ⟨j, a, b⟩ => ⟨j, a, a4 b⟩)) a2 fun p m => .inr (a6 p m)⟩
theorem CovA.file {l G xs r} (h : CovA I P Hs Ln Ck ch s A) (f : fileA I.o P Hs L Ln Ck stmU G (s, l) xs = .ok r) : CovA I P Hs Ln Ck (r.ch ++ ch) r.s.1 (r.asked ++ A) := by
  unfold fileA at f
  cases e : xs.foldlM (entryA I.o P Hs L Ln Ck G) ⟨(s, l), [], [], []⟩ with
  | error => rw [e] at f; cases f
  | ok t =>
    rw [e] at f; simp only [Except.bind] at f; split at f <;> cases f
    rename_i c; simp only [Bool.and_eq_true, all_eq_true, isPrefixOf_iff_prefix, Bool.not_eq_true', isEmpty_eq_false_iff] at c
    have z := foldA (ch := ch) e ⟨nofun, h.2.mono fun _ => .inl⟩
    refine ⟨forall_mem_append.2 ⟨forall_mem_append.2 ⟨c.2, z.1⟩, h.1⟩, z.2.mono ?_⟩
    rintro q (u | u | ⟨j, a, b⟩)
    · exact u.mono (subset_append_right ..)
    · exact .inl (u.mono fun _ m => mem_append_left _ (mem_append_right _ m))
    · refine .inr ⟨gatherA t.owed j, G[j].2, mem_append_left _ (mem_append_left _ (mem_map.2 ⟨(G[j], j), mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem a), rfl⟩)), fun y m => ?_,
        _, .head _, (c.1 _ b).2, fun _ m => mem_flatMap.2 ⟨q, mem_map.2 ⟨(j, q), mem_filter.2 ⟨b, by simp⟩, rfl⟩, mem_map_of_mem m⟩⟩
      obtain ⟨_, m1, v⟩ := mem_flatMap.1 m; obtain ⟨w, m2, rfl⟩ := mem_map.1 m1; obtain ⟨_, -, rfl⟩ := mem_map.1 v
      exact length_pos_iff.2 (c.1 _ (mem_filter.1 m2).1).1
variable {Lb : LaneB W4}
variable (I P Hs L Lb Ck) in
/-- The node that syncs from bounded seals: files in turn (live blocks are files with no proof), undo -/
inductive SynA : List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → List Ask → Prop
  | nil : SynA [] [] (genesis I.o P Hs, Lb.init) []
  | file {ls ch s A deep cap G xs r} : SynA ls ch s A → fileNA I.o P Hs L Ck stmU Lb deep cap G s xs = some r →
      SynA ((xs.map (·.2.2)).reverse ++ ls) (r.1.ch ++ ch) (r.1.s.1, r.2) (r.1.asked ++ A)
  | undo {lb ls b ch s s0 A} : SynA (lb :: ls) (b :: ch) s A → (archS I.o P Hs (fun _ => (P, Hs)) (ch.map (mb I.o))).st = s0.1 → LaneRun I.o P Lb ls ch s0.2 → SynA ls ch s0 A
theorem SynA.cov (hP : P.Ok) (N : Slot I.o P Hs) {ls s} (h : SynA I P Hs L Ck Lb ls ch s A) : CovA I P Hs lane_ Ck ch s.1 A ∧ LaneRun I.o P Lb ls ch s.2 := by
  induction h with
  | nil => exact ⟨⟨nofun, .nil⟩, .nil⟩
  | @undo _ _ b ch s _ _ _ e u ih =>
    obtain ⟨⟨a, h⟩, -⟩ := ih; generalize s.1 = t at h; generalize q : b :: ch = z at h
    cases h with | nil => cases q | cons h => cases q; exact ⟨⟨a, e ▸ (NodeO.split (F := .const box N hP) h.toO).1.arch.1 ▸ h⟩, u⟩
  | @file _ ch s _ _ _ _ xs r k h ih =>
    have n : s.1.n = ch.length := by simpa using (NodeO.split (F := .const box N hP) ih.1.2.toO).1.n (const_ok hP N.toSound)
    unfold fileNA at h; split at h; swap; cases h
    obtain ⟨t, a, h⟩ := Option.bind_eq_some_iff.1 h
    split at h; swap; cases h
    rename_i d; obtain ⟨_, b, rfl⟩ := Option.map_eq_some_iff.1 h
    have l := of_decide_eq_true (Bool.and_eq_true_iff.1 d).1
    have := lanes_run ih.2 (n ▸ b)
    rw [map_snd_zip (by simp [l]), reverse_reverse, show (fun x : (W4 × LedgerRules.Bytes) × Blk W4 × List Mint => x.1.2) = (·.2) ∘ Prod.fst from rfl, ← map_map, map_fst_zip (by simp [l]), map_map] at this
    exact ⟨ih.1.file (toOpt a), this⟩
/-- tops only -/
def Tops (J : Im) (cut : CutTop) : Prop := ∀ q, ∃ x, cut q = .inr x ∧ J.top x.1 = true
theorem tops_cutT (J : Im) (bl : LedgerRules.Bytes → LedgerRules.Bytes) : Tops J fun q => cutT J (q.1, bl q.2) := fun q => ⟨_, rfl, by
  unfold obC obT; dsimp only; cases e : List.find? _ _; exact decide_eq_true (Nat.le_add_right ..); exact (Bool.and_eq_true_iff.1 (find?_some e :)).1⟩
/-- the node's rule closedTop gives ChainA's premise -/
theorem CovA.closed {cap J p} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (h : CovA I P Hs Ln (fun q => closedTop cap (topClosed J p) (q.1, bl q.2)) ch s A) :
    CovA I P Hs Ln (stamp J (fun q => cutT J (q.1, bl q.2)) p) ch s A := ⟨fun q m => closed_stamp _ (q.1, bl q.2) (h.1 q m), h.2⟩
end
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (I : Inst) (P : Par) (Hs : Hist) (Ln : Lane W4) (i : (famA τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × (ℕ → TowerField.K)) → Prop)
/-- StepG with CovA for AccTop -/
def StepGa (D : TShort.LgShort) : Prop := let J := opn i.1; ∀ ptr pa cut Ck ch st A, Tops J cut → CovA I P Hs Ln Ck ch st A →
  (∀ q ∈ A, Ck q = true → bare J cut q = true ∧ ∀ e ∈ obs J cut q, (chkAt i.1 ptr pa e).Runs (TowerProofs.GSeal.prim (· ∈ D)) true) →
  ∃ X : List (Ob × TLanes.Lv × Bs), X.map (·.1) = A.flatMap (obs J cut) ∧ (∀ x ∈ X, GotA i D x.1 x.2.1 x.2.2) ∧
    Play I P Hs Ln (fun y => (BareR J (A.flatMap (lfs cut)) y ∨ ((famA τ ρ adv).t i).EvBase Bt.RealK (X.flatMap (·.2.1)) y) ∨ J.EvC Nt.RealB (X.flatMap (·.2.2)) y) ch st
/-- ChainTop with CovA (SynA.cov) for AccTop -/
def ChainA : Prop := let J := opn i.1; let t := (famA τ ρ adv).t i
  ∀ ptr pa cut ch st A, Tops J cut → CovA I P Hs Ln (stamp J cut (J.pre ptr pa)) ch st A → let lf := A.flatMap (lfs cut)
  ∀ DG, (∀ e ∈ A.flatMap (obs J cut), ∀ c ∈ (chkAt i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → StepGa I P Hs Ln i DG →
  ∃ X : List (Ob × TLanes.Lv × Bs), X.map (·.1) = A.flatMap (obs J cut) ∧ (∀ x ∈ X, GotA i DG x.1 x.2.1 x.2.2) ∧ let V := X.flatMap (·.2.2)
  ∀ DH, (∀ v ∈ V, ∀ c ∈ (J.cli v.1 v.2).calls TowerProofs.Rows.E, TowerProofs.BlakeCipher.prim t.π (· ∈ DH) c) → StepH I P Hs Ln i DH → ∃ L', GotH i DH V L' ∧ let L := X.flatMap (·.2.1) ++ L'
  ∀ DK, (∀ b ∈ lf, ∀ c ∈ (J.leaf b).calls TowerProofs.KeccakPerm.kL, TowerProofs.KeccakPrograms.ByteWires.onL (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) c) →
    (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK) (TowerProofs.KeccakPrograms.gate y.2 c)) → StepK I P Hs Ln i Φ DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) DK w.1 w.2) ∧ Φ ch (W.map fun w => (w.1 == 0, w.2))
variable {I P Hs Ln i Φ}
section
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj Cel Im.chk Im.pre chkAt
theorem stepGa {D} (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (e : (opn i.1).h = pq (I.cv DomainTagNumber.it)) (d : DownAA τ ρ adv D) : StepGa I P Hs Ln i D := fun ptr pa cut _ _ _ A tp a k => by
  have x := a.1
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × TLanes.Lv × Bs => GotA i D z.1 z.2.1 z.2.2 ∧ (opn i.1).claim (fun y => ((famA τ ρ adv).t i).EvBase Bt.RealK z.2.1 y ∨ (opn i.1).EvC Nt.RealB z.2.2 y) z.1)
    (A.flatMap (obs (opn i.1) cut)) fun o m => have ⟨q, m, v⟩ := mem_flatMap.1 m; have ⟨L, V, z⟩ := d i ptr pa o ((k q m (x q m)).2 o v); ⟨(L, V), z⟩
  have cl : ∀ q ∈ A, ∀ o ∈ obs (opn i.1) cut q, (opn i.1).claim (fun y => (BareR (opn i.1) (A.flatMap (lfs cut)) y ∨ ((famA τ ρ adv).t i).EvBase Bt.RealK (X.flatMap (·.2.1)) y) ∨ (opn i.1).EvC Nt.RealB (X.flatMap (·.2.2)) y) o := fun q v o w => by
    obtain ⟨z, t, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w⟩ : o ∈ X.map (·.1))
    exact (g z t).2.mono fun _ => .imp (fun ⟨l, _, p, r⟩ => .inr ⟨l, _, mem_flatMap.2 ⟨z, t, p⟩, r⟩) fun ⟨l, p, r⟩ => ⟨l, mem_flatMap.2 ⟨z, t, p⟩, r⟩
  refine ⟨X, u, fun z m => (g z m).1, a.2.mono ?_⟩
  rintro q (⟨y, v, s1, s2⟩ | ⟨b, ev, v, p, _, mb, s1, s2⟩) c w
  · obtain ⟨z, z1, -⟩ := tp y
    exact s2 ▸ hasTop (cut := cut) n e (by simp [z1]) (by simp [lfs, z1]) (cl y v) c (s1 w)
  · cases mem_singleton.1 mb; obtain ⟨z, z1, z2⟩ := tp (stmU b, ev)
    exact (hasU n e z2 p (cl _ v _ (by simp [obs, z1])) _ (s2 c w)).imp_right fun z => .inr (by rwa [← prefix_iff_eq_take.1 s1] at z)
theorem chainA : ChainA I P Hs Ln i Φ := fun ptr pa cut ch st A tp a DG r g => by
  refine (g ptr pa cut _ _ _ _ tp a fun q m k => have k := Bool.and_eq_true_iff.1 k; ⟨k.1, fun e u => (chkAt_eq i.2.el.1).trans (all_eq_true.1 k.2 e u) ▸
    OP.runs_of_calls _ _ (r e (mem_flatMap.2 ⟨q, m, u⟩))⟩).imp fun X y => ⟨y.1, y.2.1, fun DH r1 d1 => (d1 _).imp fun L' z => ⟨z.1, fun DK r0 r0' d0 => (d0 _ _).imp fun W u =>
    ⟨u.1, u.2.1, u.2.2 ch st ((z.2 _ ch st (y.2.2.mono fun y => .imp_right fun ⟨e, n, p, q⟩ => ⟨e, n, Im.run_of p ▸ OP.runs_of_calls _ _ (r1 e n), q⟩)).mono fun y v => ?_)⟩⟩⟩
  obtain (⟨b, m, u, v, w⟩ | ⟨u, _, m, v⟩) | ⟨u, _, m, v⟩ := v
  exacts [.inl ⟨b, m, u, v ▸ OP.runs_of_calls _ _ (r0 b m), w⟩, have m := mem_append_left _ m; .inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩,
    have m := mem_append_right _ m; .inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩]
end
namespace Cfg
open CompiledCircuits.MaskedVerifierText
variable {c : Cfg} {m : ByteArray} {d : AdTop} {μ : HiddenVerifierText.Map} {g : Prog × Lay} {a : ListProofImage.Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {row : ℕ → ℕ} {pin : TowerProofs.Rows.D}
attribute [local irreducible] check checkP baseTop sec Steps EndTop leafOf DecC opn Im.gs Im.tLanes pinF Im.okDisj okBase Cel StepGa ChainA DownAA DownKA Im.DownC StepCTop Last in
/-- End for the syncing node. Steps (bounds for StepH, StepK) and the child's step are those of imageBase_end; the top's step has its bound. -/
theorem imageBase_syncA (Ln : Lane W4) (o : c.imageBase m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), let I := c.instQ n c.chid QuadByteHash.p12
    (TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.Steps I Ln i (Last m d Ln n h) ∧
      (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ StepGa I c.P c.Hs Ln i ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧ ChainA I c.P c.Hs Ln i (Last m d Ln n h)) ∧
    ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ StepCTop m d Ln n h ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256)) := by
  obtain ⟨n, h, ⟨u, i, rfl, s⟩, z⟩ := imageBase_end Ln o
  have F := fitInst n h c.chid QuadByteHash.p12
  have t := tagLift_it F (Bool.and_eq_true_iff.1 o).2
  obtain ⟨-, v, -, -⟩ := FinA (τ := τ) (ρ := ρ) (adv := fun _ => (a, f))
  exact ⟨n, h, ⟨u, i, rfl, s, fun Q => rare_mono (fun _ => mt (stepGa t.1 t.2)) (v Q), chainA⟩, z mca⟩
#print axioms imageBase_syncA
#print axioms SynA.cov
#print axioms CovA.closed
#print axioms tops_cutT
end Cfg
end CompiledCircuits
