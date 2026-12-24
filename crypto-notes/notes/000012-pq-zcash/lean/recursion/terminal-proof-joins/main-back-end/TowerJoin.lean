import LedgerRules.ChildStepFree
/-! The lower half of the tower's end theorem, for any block check Ck. It assumes evidence for each item of an accepted statement: a wallet proof in lf, a table of a wallet proof's verifier in L0, or a batch. Batches are given as inputs V of the top's program with true hash calls (short_tower), or as statements U that the batch verifier accepts on the log (short_tower_batches). -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {I : Inst} {P : Par} {Hs : Hist} {Ln : Lane W4} {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {i : (famA τ ρ adv).ι} {Φ : List (Blk W4 × List (Mt W4)) → List (Bool × (ℕ → TowerField.K)) → Prop}
variable (I P Hs Ln i Φ) in
/-- the end of ChainTop -/
def Low (ch : List (Blk W4 × List (Mt W4))) (lf : List (ℕ × ByteArray)) (L : TLanes.Lv) : Prop := let t := (famA τ ρ adv).t i
  ∀ DK, (∀ b ∈ lf, ∀ c ∈ ((opn i.1).leaf b).calls TowerProofs.KeccakPerm.kL, TowerProofs.KeccakPrograms.ByteWires.onL (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) c) →
    (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK) (TowerProofs.KeccakPrograms.gate y.2 c)) → StepK I P Hs Ln i Φ DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) DK w.1 w.2) ∧ Φ ch (W.map fun w => (w.1 == 0, w.2))
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj Cel Im.chk Im.pre chkAt
theorem low {ch st lf L0 L} (y : Play I P Hs Ln (fun y => (BareR (opn i.1) lf y ∨ ((famA τ ρ adv).t i).EvBase Bt.RealK L0 y) ∨ ((famA τ ρ adv).t i).EvBase Bt.RealK L y) ch st) : Low I P Hs Ln i Φ ch lf (L0 ++ L) :=
  fun DK r0 r0' d0 => (d0 _ _).imp fun W u => ⟨u.1, u.2.1, u.2.2 ch st (y.mono fun y v => by
    obtain (⟨b, m, u, v, w⟩ | ⟨u, _, m, v⟩) | ⟨u, _, m, v⟩ := v
    exacts [.inl ⟨b, m, u, v ▸ OP.runs_of_calls _ _ (r0 b m), w⟩, have m := mem_append_left _ m; .inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩,
      have m := mem_append_right _ m; .inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩])⟩
variable {M Ck ch st A} (a : AccTop I P Hs Ln M Ck ch st A) (lf : List (ℕ × ByteArray)) (L0 : TLanes.Lv)
include a
theorem play {e} (c : ∀ q ∈ A, Ck q = true → HasTop I (ln e) q.1) : Play I P Hs Ln e ch st := a.node.2.mono fun _ m => have ⟨q, v, u⟩ := mem_map.1 m; u ▸ c q v (a.node.1 q v)
theorem short_tower (V : Bs) : let J := opn i.1; let t := (famA τ ρ adv).t i
    (∀ q ∈ A, Ck q = true → HasTop I (ln fun y => (BareR J lf y ∨ t.EvBase Bt.RealK L0 y) ∨ J.EvC Nt.RealB V y) q.1) →
    ∀ DH, (∀ v ∈ V, ∀ c ∈ (J.cli v.1 v.2).calls TowerProofs.Rows.E, TowerProofs.BlakeCipher.prim t.π (· ∈ DH) c) → StepH I P Hs Ln i DH → ∃ L, GotH i DH V L ∧ Low I P Hs Ln i Φ ch lf (L0 ++ L) :=
  fun c _ r1 d1 => (d1 V).imp fun _ z => ⟨z.1, low (z.2 _ ch st ((play a c).mono fun _ => .imp_right fun ⟨e, n, p, q⟩ => ⟨e, n, Im.run_of p ▸ OP.runs_of_calls _ _ (r1 e n), q⟩))⟩
theorem short_tower_batches : let J := opn i.1; let t := (famA τ ρ adv).t i; let O := TowerProofs.BlakeCipher.ideal t.π (TL.hJ (hkA i))
    (∀ (β : Type) (B : OP _ _ β) (Q : ℕ), Q ≤ 2 ^ 129 → (∀ ω, (B.calls (O.ans ω)).length ≤ Q) → O.Pr (fun ω => ¬ t.KnowH (O.log ω B ∅)) ≤ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (5 / 6) Q) ∧
    ∀ (U : List (Fin (t.n + 1) × List TowerProofs.Q)) DH, t.KnowH DH →
      (∀ q ∈ A, Ck q = true → HasTop I (ln fun y => (BareR J lf y ∨ t.EvBase Bt.RealK L0 y) ∨ ∃ u ∈ U, t.Pass (TowerProofs.BlakeCipher.prim t.π (· ∈ DH)) u.1 u.2 ∧ t.Cov u.1 u.2 y) q.1) →
      ∃ L : TLanes.Lv, (L.length ≤ (U.map fun u => t.ns u.1).sum ∧ ∀ y ∈ L, ∃ x f j, t.Dec DH x f ∧ y.2 = t.lz (t.vk x) (t.la x) (t.em x) f j) ∧ Low I P Hs Ln i Φ ch lf (L0 ++ L) := by
  intro J t O
  refine ⟨fun _ B _ q c => TL.stepH (hkA i) q B c, fun U DH k c => ?_⟩
  refine (TShort.pool (A := fun u => t.Pass (TowerProofs.BlakeCipher.prim t.π (· ∈ DH)) u.1 u.2) (R := fun u l => ∀ y, t.Cov u.1 u.2 y → t.EvBase Bt.RealK l y) _ (fun u r => ?_) U).imp
    fun L z => ⟨⟨z.1, z.2.1⟩, low ((play a c).mono fun y => .imp_right fun ⟨u, m, p, q⟩ => z.2.2 _ (List.Subset.refl _) u m p y q)⟩
  obtain ⟨f, d, g⟩ := k.2 _ _ r
  refine ⟨(List.range _).map fun j => ((t.la u.1 (j % (t.vk u.1).ni), Bt.item u.2 j), _), by rw [length_map, length_range], forall_mem_map.2 fun j _ => ⟨_, f, j, d, rfl⟩, ?_⟩
  rintro l s _ ⟨j, n, rfl⟩; exact ⟨(g j n).1, _, s (mem_map_of_mem (mem_range.2 (by omega))), (g j n).2⟩
omit a in
attribute [local irreducible] Cfg.imageBase Cfg.Steps Cfg.Last Cfg.StepCTop Low GotH StepH in
/-- short_tower at the end theorem's files and conclusion: Steps bounds the failure of StepH and StepK, and the last bound, for Q ≤ 2^131, is on the failure of the history proof's step StepCTop, with Φ given by Last -/
theorem short_tower_end {c : Cfg} {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (o : c.imageBase m d μ g a f aL row pin = true) :
    ∃ (n : c.ts = 1) (h : c.ok = true) (i : (famA τ ρ fun _ => (a, f)).ι), i.1 = m ∧ let I := c.instQ n c.chid QuadByteHash.p12; let Φ := Cfg.Last m d Ln n h; let J := opn i.1; let t := (famA τ ρ fun _ => (a, f)).t i
    c.Steps I Ln i Φ ∧ (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ Cfg.StepCTop m d Ln n h ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    ∀ M Ck ch st A, AccTop I c.P c.Hs Ln M Ck ch st A → ∀ lf L0 V, (∀ q ∈ A, Ck q = true → HasTop I (ln fun y => (BareR J lf y ∨ t.EvBase Bt.RealK L0 y) ∨ J.EvC Nt.RealB V y) q.1) →
      ∀ DH, (∀ v ∈ V, ∀ c ∈ (J.cli v.1 v.2).calls TowerProofs.Rows.E, TowerProofs.BlakeCipher.prim t.π (· ∈ DH) c) → StepH I c.P c.Hs Ln i DH → ∃ L, GotH i DH V L ∧ Low I c.P c.Hs Ln i Φ ch lf (L0 ++ L) :=
  have ⟨n, h, ⟨_, i, e, s⟩, z⟩ := Cfg.imageBase_end Ln o; ⟨n, h, i, e, s, z Cfg.mca, fun _ _ _ _ _ a lf L0 V => short_tower a lf L0 V⟩
omit a in
/-- evidence is needed: a chain with a payment has no play without it -/
theorem evidence_needed {b ms ch st} (y : Play I P Hs Ln (fun _ => False) ((b, ms) :: ch) st) : ∃ s : St W4 (Hs.S W4), ∀ k ∈ b, (stmTop I.o P s k).cells = [] := by
  cases y with | cons _ _ h => exact ⟨_, fun k m => eq_nil_iff_forall_not_mem.2 fun c u => (h k m c u).1⟩
#print axioms short_tower_end
#print axioms short_tower
#print axioms short_tower_batches
end CompiledCircuits
