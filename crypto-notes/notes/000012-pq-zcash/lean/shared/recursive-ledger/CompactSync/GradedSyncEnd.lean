import CompactSync.BoundedSyncEnd
import LedgerRules.GradedTowerEnd
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (I : Inst) (P : Par) (Hs : Hist) (Ln : Lane W4) (i : (famA τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × (ℕ → TowerField.K)) → Prop)
def ChainAN : Prop := let J := opn i.1; let t := (famA τ ρ adv).t i
  ∀ ptr pa cut ch st A, Tops J cut → CovA I P Hs Ln (stamp J cut (J.pre ptr pa)) ch st A → let lf := A.flatMap (lfs cut)
  ∀ DG, (∀ e ∈ A.flatMap (obs J cut), ∀ c ∈ (chkAt i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → StepGa I P Hs Ln i DG →
  ∃ X : List (Ob × TLanes.Lv × Bs), X.map (·.1) = A.flatMap (obs J cut) ∧ (∀ x ∈ X, GotA i DG x.1 x.2.1 x.2.2) ∧ let V := X.flatMap (·.2.2)
  ∀ DH, (∀ v ∈ V, ∀ c ∈ (J.cli v.1 v.2).calls TowerProofs.Rows.E, nH (TowerProofs.BlakeCipher.prim t.π (· ∈ DH)) c) → StepHN I P Hs Ln i DH → ∃ L', GotH i DH V L' ∧ let L := X.flatMap (·.2.1) ++ L'
  ∀ DK, (∀ b ∈ lf, ∀ c ∈ (J.leaf b).calls TowerProofs.KeccakPerm.kL, TowerProofs.KeccakPrograms.ByteWires.onL (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK))) c) →
    (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 c)) → StepKN I P Hs Ln i Φ DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) DK w.1 w.2) ∧ Φ ch (W.map fun w => (w.1 == 0, w.2))
variable {I P Hs Ln i Φ}
section
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj Cel Im.chk Im.pre chkAt
theorem stepGa1 {D} (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (e : (opn i.1).h = pq (I.cv DomainTagNumber.it)) (d : DownI i D) : StepGa I P Hs Ln i D := fun ptr pa cut _ _ _ A tp a k => by
  have x := a.1
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × TLanes.Lv × Bs => GotA i D z.1 z.2.1 z.2.2 ∧ (opn i.1).claim (fun y => ((famA τ ρ adv).t i).EvBase Bt.RealK z.2.1 y ∨ (opn i.1).EvC Nt.RealB z.2.2 y) z.1)
    (A.flatMap (obs (opn i.1) cut)) fun o m => have ⟨q, m, v⟩ := mem_flatMap.1 m; have ⟨L, V, z⟩ := d ptr pa o ((k q m (x q m)).2 o v); ⟨(L, V), z⟩
  have cl : ∀ q ∈ A, ∀ o ∈ obs (opn i.1) cut q, (opn i.1).claim (fun y => (BareR (opn i.1) (A.flatMap (lfs cut)) y ∨ ((famA τ ρ adv).t i).EvBase Bt.RealK (X.flatMap (·.2.1)) y) ∨ (opn i.1).EvC Nt.RealB (X.flatMap (·.2.2)) y) o := fun q v o w => by
    obtain ⟨z, t, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w⟩ : o ∈ X.map (·.1))
    exact (g z t).2.mono fun _ => .imp (fun ⟨l, _, p, r⟩ => .inr ⟨l, _, mem_flatMap.2 ⟨z, t, p⟩, r⟩) fun ⟨l, p, r⟩ => ⟨l, mem_flatMap.2 ⟨z, t, p⟩, r⟩
  refine ⟨X, u, fun z m => (g z m).1, a.2.mono ?_⟩
  rintro q (⟨y, v, s1, s2⟩ | ⟨b, ev, v, p, _, mb, s1, s2⟩) c w
  · obtain ⟨z, z1, -⟩ := tp y
    exact s2 ▸ hasTop (cut := cut) n e (by simp [z1]) (by simp [lfs, z1]) (cl y v) c (s1 w)
  · cases mem_singleton.1 mb; obtain ⟨z, z1, z2⟩ := tp (stmU b, ev)
    exact (hasU n e z2 p (cl _ v _ (by simp [obs, z1])) _ (s2 c w)).imp_right fun z => .inr (by rwa [← prefix_iff_eq_take.1 s1] at z)
theorem chainAN : ChainAN I P Hs Ln i Φ := fun ptr pa cut ch st A tp a DG r g => by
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
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase Cel StepG StepGa StepHN StepKN ChainN ChainAN DownI DownKU Im.DownU cids setB tie mG mH mK check checkP checkC sec EndTop leafOf DecC StepCTop Last DownC in
theorem imageGraded_syncA (Ln : Lane W4) (o : c.imageGraded m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), let I := c.instQ n c.chid QuadByteHash.p12
    (TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.StepsX I Ln i (Last m d Ln n h) ∧
      (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ StepGa I c.P c.Hs Ln i ·) ∅ Q (Q * (1 / 2 ^ (128 + mG (opn m))) + Q ^ 2 / 2 ^ 257)) ∧
      (∀ T, EndTheorem.Qs i T (StepGa I c.P c.Hs Ln i) (StepHN I c.P c.Hs Ln i) (StepKN I c.P c.Hs Ln i (Last m d Ln n h))) ∧ ChainAN I c.P c.Hs Ln i (Last m d Ln n h)) ∧
    (∀ Q : ℕ, TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ StepCTop m d Ln n h ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ eC) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ T : ℕ, QC T (¬ StepCTop m d Ln n h ·) (1 / 2 ^ eC) := by
  obtain ⟨n, h, ⟨⟨u, -⟩, i, rfl, s⟩, z⟩ := imageGraded_end Ln o
  obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o
  have t := tagLift_it (fitInst n h c.chid QuadByteHash.p12) (Bool.and_eq_true_iff.1 o).2
  obtain ⟨-, y, -⟩ := FinGraded (τ := τ) (ρ := ρ) (adv := fun _ => (a, f))
  exact ⟨n, h, ⟨u, i, rfl, s, fun Q => (y _ Q).imp fun _ => mt fun z => stepGa1 t.1 t.2 (z i le_rfl),
    fun T => ⟨(((FinGradedN i (Bool.and_eq_true_iff.1 w).1).2.2.1 T).imp (fun _ z => stepGa1 t.1 t.2 (z i le_rfl)) (fun _ => id) fun _ => id).1, (s.2.2.2.1 T).2⟩, chainAN⟩, z⟩
#print axioms imageGraded_syncA
end Cfg
end CompiledCircuits
