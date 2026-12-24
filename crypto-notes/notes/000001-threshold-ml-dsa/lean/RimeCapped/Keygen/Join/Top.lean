import RimeCapped.Keygen.Join.Fit
import RimeCapped.Keygen.Join.Counts
import RimeCapped.Keygen.Join.Numbers
import RimeCapped.Keygen.Join.Ideal
import RimeCapped.Keygen.Join.Wins
import RimeCapped.Keygen.Proof.Top
/-! # The claims on key generation, from their parts -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common

theorem toIdealKey : ToIdealKey := by
  intro ρ S W D h i hi w A q N b
  obtain ⟨bd, gr, pro, -⟩ := Hops.claims
  refine ⟨?_, fun r => stage_counted h hi pro b r⟩
  have v := (tools.meets _ _ _ _ Call.isOra).1 A q b.1
  refine (bd _ _ (winAt S W D w i) _ _ _ A _ N (fit h hi) (pos_counted q) v b.2).trans ?_
  refine (gr _ _ _ _ _ _ A _ N _ (fun r => chance D i w (stage i r A)) (pos_counted q) fun r _ => ?_).trans
    (terms_le hi _ fun _ => ENNReal.toReal_nonneg)
  refine le_trans (le_of_eq ?_) (dealt_le h hi w ((Hops.bottom _ (rest S W i) i).run (runStage i r A)))
  exact congrArg _ (tools.composes ..)

theorem total_mono {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} (w i) (A : Attacker (signer S W D)) (q N) {x x' : ℕ → ℝ}
    (h : ∀ r, x r ≤ x' r) : total w i A q N x ≤ total w i A q N x' :=
  add_le_add le_rfl (sum_le_sum fun r _ => add_le_add le_rfl (h r))

theorem unforgeableWithKeys_of (u : Unforgeable) : UnforgeableWithKeys := fun ρ κ f D n S W h i hi w A q N b =>
  let t := toIdealKey ρ S W D h i hi w A q N b
  t.1.trans (total_mono w i A q N fun r => u ρ κ f D n i w _ _ _ (t.2 r))

theorem continuousWithKeys_of (u : UnforgeableContinuous) : ContinuousWithKeys := fun ρ κ f g D n S W h i hi w A q N b =>
  let t := toIdealKey ρ S W D h i hi w A q N b
  t.1.trans (total_mono w i A q N fun r => u ρ κ f g D n i w _ _ _ (t.2 r))

theorem wins_le {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} (A : Attacker (signer S W D)) {x : RimeCapped.Win → Fin ρ.T → ℝ}
    (one : ∀ w, ∀ i ∉ W.C, (game _ (winAt S W D w i)).chance A ≤ x w i) : (∀ i ∉ W.C, (game _ (weakWin S W D)).chance A ≤ x .approval i) ∧
      ∀ w, (game _ (winAtSome S W D w)).chance A ≤ ∑ i ∈ univ \ W.C, x w i := by
  refine ⟨fun i hi => (chance_mono (fun _ _ _ a => a i hi) A).trans (one .approval i hi), fun w => ?_⟩
  refine (chance_mono (c' := fun l m x => ∃ i ∈ univ \ W.C, winAt S W D w i l m x)
    (fun _ _ _ ⟨i, a, c⟩ => ⟨i, mem_sdiff.2 ⟨mem_univ i, a⟩, c⟩) A).trans ((chance_union _ _ A).trans ?_)
  exact sum_le_sum fun i hi => one w i (mem_sdiff.1 hi).2

theorem corollary_of (u : Unforgeable) : Corollary := fun ρ κ f D n S W h A q N b =>
  wins_le A (x := fun w i => full κ w i A (keyTerm D w) q N) fun w i hi => unforgeableWithKeys_of u ρ κ f D n S W h i hi w A q N b

theorem corollaryContinuous_of (u : UnforgeableContinuous) : CorollaryContinuous := fun ρ κ f g D n S W h A q N b =>
  wins_le A (x := fun w i => full κ w i A (fun B => (1 + 1 / 2 ^ 14) * continuousTerm D w B) q N) fun w i hi =>
    continuousWithKeys_of u ρ κ f g D n S W h i hi w A q N b

theorem shapes : Shapes := ⟨Hops.claims.2.2.2, fun _ _ _ _ h i hi => ⟨fit h hi, work_le i⟩⟩
end RimeCapped.Keygen
