import LedgerRules.ChildStepExtractor
/-! The extractor may take any accepted run on the witness's words; off collisions the trees are read by look-ups (Fmt.tab_iff). -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.ChildLayoutSteps
open TowerField Rows
open CompiledCircuits.MaskedVerifierText (tg)
open BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {α : Type} (N : HF) (p : IOP (List K) Cell (List K) α) (Φ : List (Tab (List K)) → α → Prop)
def HF.KnowA (D : Finset (In × Cell)) : Prop := ¬ N.sig.Col (· ∈ D) ∧ (∀ tr a, N.fmt.Acc (· ∈ D) () (norm p default) [] tr a → Φ (N.fmt.tabs (· ∈ D) () tr) a) ∧
  ∀ a, Ex (prim (· ∈ D)) N p N.fd [] [] a → ∃ tr, N.fmt.Acc (· ∈ D) () (norm p default) [] tr a
variable {N p Φ}
theorem knowA {ε : ℝ} (s : p.Safe ε Φ []) (e0 : 1 / 2 ^ 192 ≤ ε) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 131) (A : OP _ (In × Cell) β) (hQ : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ¬ N.KnowA p Φ (bun.ideal.log ω A ∅)) ≤ ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  have e1 : 0 ≤ ε := le_trans (by positivity) e0
  have r0 := zero_le_one.trans rho1
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r0
  have st := bun.step (R := N.sig.Rb (N.fmt.Bad ε (fun _ => norm p default) fun _ => Φ)) (u := ε) (v := 1 / 2 ^ 256) e1 (by positivity) ro.1 rp.1 rp.2
    (fun D x n => by have := N.wt.fwd (fun B x => N.fmt.bad_density _ _ e1 B x) D x n; rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this; exact this) fun D k y _ n => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun v m => mf.2 ⟨mem_univ _, ?_⟩)) (sl_density.trans (mul_le_mul_of_nonneg_right (e0.trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
      obtain ⟨f, c, -, b⟩ := (mf.1 m).2
      have : Sl (bun.own (k, v)).1 := by
        by_contra g
        refine ((Sig.flip fun u => ?_).1 b).elim n fun ⟨_, _, _, ⟨_, t, _⟩, _⟩ => g t.is.1.1.sl
        simp only [Sig.L1, Sig.forb, if_neg g, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
        obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Sum.inr.inj b); cases u
      dsimp only [bun] at this; unfold own at this; split at this; exacts [⟨_, ‹_›⟩, ⟨_, this.1⟩]
  refine (bun.ideal.bound0 (by positivity) (by positivity) st Sig.not_rb_empty q0 A hQ fun ω c => by_contra fun n => c ⟨fun x => n (.inl x), fun _ _ => N.fmt.readout (fun _ _ => id) n (norm_safe _ s), fun a t => ?_⟩).trans (le_of_eq (by ring))
  have g := bun.ideal.log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim
  exact t.acc (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) [] _ rfl rfl fun _ => .start
end TowerProofs.ChildLayoutSteps
namespace CompiledCircuits.HiddenChild
open TowerField TowerProofs LedgerRules.ChainCircuits.ChildWeights
open CompiledCircuits.MaskedVerifierText (Tb Hy)
variable (pk : LedgerRules.ChainCircuits.W4) (D : Finset (Rows.In × TowerProofs.ChildLayoutSteps.Cell))
/-- tr is an accepted run of the log on the words σ -/
def RunOn (σ : ℕ → K) (tr : (MaskedVerifierText.hf (text (SP pk))).fmt.Tr) : Prop := let t := text (SP pk); ∃ a, (MaskedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.ChildLayoutSteps.norm (MaskedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On σ a
def DownX : Prop := let N := MaskedVerifierText.hf (text (SP pk)); ¬ N.sig.Col (· ∈ D) ∧ ∀ {T cap find pv m p L}, checkAsk (SP pk) T cap find pv m p L = true → ∀ w, Tb (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) T cap w →
  let σ := w ∘ m.c; let x := (pc (text (SP pk))).map σ; pv.map w = shown (SP pk) σ ∧ (∀ j < 55, σ (193 + j) = x.getD j 0) ∧ (∃ tr, RunOn pk D σ tr) ∧ ∀ tr, RunOn pk D σ tr →
    ∃ f, (∀ g, DecW pk σ (N.fmt.tabs (· ∈ D) () tr) g ↔ g = f) ∧ ((∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) → (tabOf 14 pk x ((RH pk).W f)).Holds)
variable {pk}
attribute [local irreducible] text zs MaskedVerifierText.go okS checkAsk MaskedVerifierText.check ChildOpening.okH OmPolyForm.omOk ChildOpening.recOf DecW in
theorem child_extract (k : okAll (chid pk) = true) (o : OmPolyForm.omOk (SP pk) = true) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ DownX pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine (Ideal.Pr_mono _ fun ω => mt fun d => ⟨d.1, fun h w x => ?_⟩).trans (TowerProofs.ChildLayoutSteps.knowA (N := MaskedVerifierText.hf (text (SP pk))) (know_sound k o) (by norm_num) q P hQ)
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := MaskedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  exact ⟨e.2, (fol k o e.1).1, (d.2.2 a z).imp fun _ n => ⟨a, n, y.1⟩, fun tr ⟨b, n, u⟩ => (d.2.1 tr b n _ ⟨u, y.2⟩).imp fun f r => ⟨fun g => ⟨(·.one r.1), (· ▸ r.1)⟩, fun be => holds HiddenChild.gen (fun _ _ => HiddenFolds.cd_ex.choose_spec.1 _ _) be r.2⟩⟩
#print axioms child_extract
end CompiledCircuits.HiddenChild
