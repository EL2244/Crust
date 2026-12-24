import RimeEarned.Keygen.Proof.Counts
import RimeEarned.Keygen.Proof.Ideal
import RimeCapped.Keygen.Join.Top
/-! # The claims on key generation, from their parts -/
noncomputable section
namespace RimeEarned.Keys
open Classical Finset Function Common RimeCapped RimeCapped.Keygen RimeCapped.Keygen.Hops
variable {ρ : Row} {pr : Price} {cp : ℕ} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {i : Fin ρ.T}

theorem terms_le {w} {A : Keygen.Attacker (form pr S W D)} {q N : ℕ} (hi : i ∉ W.C) (x : ℕ → ℝ) (hx : ∀ r, 0 ≤ x r) :
    Hops.solvers.terms (form pr S W D) (wonAt pr S W D cp w i) (rest S W i) i (stepCalls ρ) A (Gains.counted q) N x ≤ total cp w i A q N x := by
  have m : calls (setting S W) (stepCalls ρ) N ≤ layerCalls ρ * (N + 2) := Nat.mul_le_mul_right _ (work_le i)
  have n : calls (setting S W) (stepCalls ρ) (calls (setting S W) (stepCalls ρ) N) ≤ layerCalls ρ * (layerCalls ρ * (N + 2) + 2) :=
    Nat.mul_le_mul (work_le i) (by omega)
  refine all_le solvers (wonAt pr S W D cp w i) (rest S W i) i A (q := q) (N := N) (w := stepCalls ρ) hx (corrupt_lt hi)
    (U := ((q + layerCalls ρ * (layerCalls ρ * (N + 2) + 2) + layerCalls ρ * (N + 2) + W.qRun * (layerCalls ρ * (N + 2) + W.qRun) + (ρ.T + 1) ^ 4 : ℕ) : ℝ)) ?_
  have := Nat.mul_le_mul_left W.qRun (Nat.add_le_add_right m W.qRun)
  exact_mod_cast (by omega : q + (calls (setting S W) (stepCalls ρ) (calls (setting S W) (stepCalls ρ) N) + calls (setting S W) (stepCalls ρ) N) +
    W.qRun * (calls (setting S W) (stepCalls ρ) N + W.qRun) + (ρ.T + 1) ^ 4 ≤ _)

theorem toIdealKey : ToIdealKey := by
  intro ρ pr cp S W D h i hi w A q N b
  obtain ⟨bd, gr, pro, -⟩ := Hops.claims
  refine ⟨?_, fun r => stage_counted h hi pro b r⟩
  have v := (tools.meets _ _ _ _ Call.isOra).1 A q b.1
  refine (bd _ _ (wonAt pr S W D cp w i) _ _ _ A _ N (fit h hi) (pos_counted q) v b.2).trans ?_
  refine (gr _ _ _ _ _ _ A _ N _ (fun r => RimeEarned.chance pr D i cp w (stage i r A)) (pos_counted q) fun r _ => ?_).trans
    (terms_le hi _ fun _ => ENNReal.toReal_nonneg)
  refine le_trans (le_of_eq ?_) (dealt_le h hi w ((Hops.bottom _ (rest S W i) i).run (runStage i r A)))
  exact congrArg _ (tools.composes ..)

theorem withKeys_of (u : RimeEarned.Unforgeable) : WithKeys := by
  intro ρ κ F pr cp E D n S W h A q N b key hk
  have one (w) (i) (hi : i ∉ W.C) : (game _ (wonAt pr S W D cp w i)).chance A ≤ full cp w i A κ (key w) q N := by
    have t := toIdealKey ρ pr cp S W D h i hi w A q N b
    refine t.1.trans (add_le_add le_rfl (sum_le_sum fun r _ => add_le_add le_rfl ?_))
    have := u ρ κ F pr cp E D n _ i w _ _ _ (t.2 r)
    rcases hk with rfl | ⟨g, rfl⟩
    exacts [this.1, this.2 g]
  refine ⟨one, fun i hi => le_trans (chance_mono (fun _ _ _ a => ⟨a.1, a.2 i hi⟩) A) (one .approval i hi), fun w => ?_⟩
  refine (chance_mono (c' := fun l m x => ∃ i ∈ univ \ W.C, wonAt pr S W D cp w i l m x)
    (fun _ _ _ ⟨i, a, c⟩ => ⟨i, mem_sdiff.2 ⟨mem_univ i, a⟩, c⟩) A).trans ((chance_union _ _ A).trans ?_)
  exact sum_le_sum fun i hi => one w i (mem_sdiff.1 hi).2
theorem noCheckWithKeys_of (u : NoCheck) : NoCheckWithKeys := by
  intro ρ κ U F hp pr cp E D n S W h i hi w A q N b key hk
  have t := toIdealKey _ pr cp S W D h i hi w A q N b
  refine t.1.trans (add_le_add le_rfl (sum_le_sum fun r _ => add_le_add le_rfl ?_))
  have := u ρ κ U F hp pr cp E D n _ i w _ _ _ (t.2 r)
  rcases hk with rfl | ⟨g, rfl⟩
  exacts [this.1, this.2 g]
end RimeEarned.Keys
