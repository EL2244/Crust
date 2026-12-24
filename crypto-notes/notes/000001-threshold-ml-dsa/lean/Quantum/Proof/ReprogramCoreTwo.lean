import Quantum.Proof.ReprogramCoreQuad
import Common.Oracle
/-! # Two runs: the worlds and the part that they share

off sums, over calls of set, the part of the norm that reads the drawn cells. The run proj is the common part of both
worlds, and each bound between the runs is linear in off. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Reset
open Classical Common Joint
open scoped ENNReal
variable {C D Y α : Type} {S : Regs} [Fintype C] [Fintype Y] [Nonempty Y] {T : Tr S C D Y α} {r : ℕ}

def offw (p : PMF (List C × D)) (Ψ : State C Y S) : ℝ≥0∞ := ∑' z, p z * rg z.1.toFinset Ψ
abbrev off (m : Mode) : Tr S C D Y α → State C Y S → ℝ≥0∞ := run m (fun _ => 0) offw

theorem N_near (Ψ Φ : State C Y S) {t : ℝ} (ht : 0 < t) :
    N Ψ ≤ .ofReal (1 + t) * N Φ + .ofReal (1 + 1 / t) * N (Ψ - Φ) := by
  have b := nrm_pos Φ; have c := nrm_pos (Ψ - Φ)
  unfold N
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (nrm_near Ψ Φ ht)
/-- The distance at the leaves grows at a call of set by the part that reads the drawn cells. -/
theorem set_sum (hN : Norms) (p : PMF (List C × D)) (k : List C × D → Tr S C D Y α) (Ψ Φ : State C Y S) :
    ∑' z, p z * (N (Ψ - Joint.avg z.1.toFinset Φ) + off .keep (k z) Ψ) ≤ N (Ψ - Φ) + off .keep (.ask (.set p) k) Ψ := by
  rw [off, run_keep, offw, ← psum_const p (N (Ψ - Φ)), ← wsum_add, ← wsum_add]
  exact wsum_le fun z _ => by rw [← add_assoc]; exact add_le_add_left (N_split hN _ _ _) _
theorem near_runs (hN : Norms) (E : α → Bool) {t : ℝ} (ht : 0 < t) (g : Good T r) : ∀ Ψ Φ,
    ev .keep (ind E) T Ψ ≤ .ofReal (1 + t) * ev .proj (ind E) T Φ + .ofReal (1 + 1 / t) * (N (Ψ - Φ) + off .keep T Ψ) ∧
    ev .proj (ind E) T Φ ≤ .ofReal (1 + t) * ev .keep (ind E) T Ψ + .ofReal (1 + 1 / t) * (N (Ψ - Φ) + off .keep T Ψ) := by
  induction g with
  | ret a r =>
    intro Ψ Φ
    show ind E a * N Ψ ≤ _ * (ind E a * N Φ) + _ * (_ + 0 * _) ∧ ind E a * N Φ ≤ _ * (ind E a * N Ψ) + _ * (_ + 0 * _)
    by_cases e : E a
    · simp only [ind, e, if_true, one_mul, zero_mul, add_zero]
      exact ⟨N_near Ψ Φ ht, N_comm Φ Ψ ▸ N_near Φ Ψ ht⟩
    · simp [ind, e]
  | node T ι w k L c r' r e n _ _ _ _ _ ih =>
    intro Ψ Φ
    simp only [ev, off, e]
    rw [← n (Ψ - Φ), ← wsum_add, ← wsum_mul, ← wsum_mul, ← wsum_mul, ← wsum_add, ← wsum_add]
    exact ⟨wsum_le fun i hi => by rw [map_sub]; exact (ih i hi _ _).1, wsum_le fun i hi => by rw [map_sub]; exact (ih i hi _ _).2⟩
  | set p k r _ ih =>
    intro Ψ Φ
    have s := set_sum hN p k Ψ Φ
    simp only [ev, run_keep (ω := fun _ _ => 0), run_proj, zero_add]
    constructor
    · refine (wsum_le fun z _ => (ih z Ψ (Joint.avg z.1.toFinset Φ)).1).trans ?_
      rw [wsum_add, wsum_mul, wsum_mul]; gcongr
    · refine (wsum_le fun z _ => (ih z Ψ (Joint.avg z.1.toFinset Φ)).2).trans ?_
      rw [wsum_add, wsum_mul, wsum_mul]; gcongr
theorem signed_runs (hN : Norms) (E : α → Bool) {t : ℝ} (ht : 0 < t) (g : Good T r) : ∀ Ψ Φ,
    ev .keep (ind E) T Ψ + ev .proj (ind fun a => !E a) T Φ ≤ ev .proj (ind E) T Φ + ev .keep (ind fun a => !E a) T Ψ +
      (.ofReal t * (N Ψ + N Φ) + .ofReal (1 / (2 * t)) * (N (Ψ - Φ) + off .keep T Ψ)) := by
  induction g with
  | ret a r =>
    exact fun Ψ Φ => (leaf_signed (E a) Ψ Φ ht).trans
      (add_le_add_right (add_le_add_right (mul_le_mul_right (le_self_add (a := N (Ψ - Φ))) _) _) _)
  | node T ι w k L c r' r e n _ _ _ _ _ ih =>
    intro Ψ Φ
    simp only [ev, off, e]
    rw [← n (Ψ - Φ), ← n Ψ, ← n Φ]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun i hi => by rw [map_sub]; exact ih i hi _ _
  | set p k r _ ih =>
    intro Ψ Φ
    have s := set_sum hN p k Ψ Φ
    simp only [ev, run_keep (ω := fun _ _ => 0), run_proj, zero_add]
    rw [← wsum_add]
    refine (wsum_le fun z _ => ih z Ψ (Joint.avg z.1.toFinset Φ)).trans ?_
    rw [wsum_add, wsum_add, wsum_add, wsum_mul, wsum_mul]
    gcongr
    rw [← psum_const p (N Ψ + N Φ)]
    exact wsum_le fun z _ => add_le_add_right (N_avg_le hN _ _) _
/-- World true holds the common part, and at most off more. -/
theorem new_runs (hN : Norms) (E : α → Bool) (g : Good T r) : ∀ Ψ,
    ev .proj (ind E) T Ψ ≤ ev .new (ind E) T Ψ ∧ ev .new (ind E) T Ψ ≤ ev .proj (ind E) T Ψ + off .proj T Ψ := by
  induction g with
  | ret a r => exact fun Ψ => ⟨le_rfl, le_self_add⟩
  | node T ι w k L c r' r e n _ _ _ _ _ ih =>
    intro Ψ
    simp only [ev, off, e, ← wsum_add]
    exact ⟨wsum_le fun i hi => (ih i hi _).1, wsum_le fun i hi => (ih i hi _).2⟩
  | set p k r gk ih =>
    intro Ψ
    have q (z) := quad_run hN E (gk z) .new nofun
    simp only [ev, off, run_new, run_proj, zero_add, offw, ← wsum_add]
    refine ⟨wsum_le fun z _ => ?_, wsum_le fun z _ => ?_⟩
    · rw [(q z).fresh]; exact (ih z _).1.trans le_self_add
    · rw [(q z).fresh]
      refine (add_le_add (ih z _).2 ((q z).rest hN _ _)).trans (le_of_eq ?_)
      ring
theorem loss_step (hN : Norms) (L : Finset C) (Ψ Φ : State C Y S) :
    rg L Φ + 2 * N (Ψ - Joint.avg L Φ) ≤ 2 * N (Ψ - Φ) + 4 * rg L Ψ := by
  have a := nrm_split hN L Ψ Φ
  have b := nrm_parts hN L (Ψ - Φ)
  have c := nrm_sub_le (Ψ - Joint.avg L Ψ) (Ψ - Φ - Joint.avg L (Ψ - Φ))
  have e : Ψ - Joint.avg L Ψ - (Ψ - Φ - Joint.avg L (Ψ - Φ)) = Φ - Joint.avg L Φ := by
    rw [show Joint.avg L (Ψ - Φ) = Joint.avg L Ψ - Joint.avg L Φ from map_sub (avgHom L) Ψ Φ]; abel
  rw [e] at c
  have p1 := nrm_pos (Φ - Joint.avg L Φ); have p2 := nrm_pos (Ψ - Joint.avg L Φ); have p3 := nrm_pos (Ψ - Φ); have p4 := nrm_pos (Ψ - Joint.avg L Ψ)
  unfold rg N rough at *
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add p1 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem loss_runs (hN : Norms) (g : Good T r) : ∀ Ψ Φ, off .proj T Φ ≤ 2 * N (Ψ - Φ) + 4 * off .keep T Ψ := by
  induction g with
  | ret a r => exact fun Ψ Φ => (zero_mul _).le.trans zero_le
  | node T ι w k L c r' r e n _ _ _ _ _ ih =>
    intro Ψ Φ
    simp only [off, e]
    rw [← n (Ψ - Φ)]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun i hi => by rw [map_sub]; exact ih i hi _ _
  | set p k r _ ih =>
    intro Ψ Φ
    simp only [off, run_keep, run_proj, offw]
    rw [← psum_const p (N (Ψ - Φ))]
    simp only [← wsum_add, ← wsum_mul]
    refine wsum_le fun z _ => (add_le_add_right (ih z Ψ _) _).trans ?_
    rw [← add_assoc, mul_add 4, ← add_assoc]
    exact add_le_add_left (loss_step hN _ _ _) _
/-- The hybrid over at most m calls of set. -/
theorem many_runs (hN : Norms) (E : α → Bool) {t : ℝ} (ht : 0 < t) (g : Good T r) : ∀ (m : ℕ) Ψ, Law.Calls isSet T.skel m →
    ev .keep (ind E) T Ψ ≤ ev .new (ind E) T Ψ +
      (m * .ofReal (t / 2) * N Ψ + .ofReal (1 / (2 * t) + 1 / 2) * off .keep T Ψ) := by
  induction g with
  | ret a r => exact fun _ _ _ => le_self_add
  | node T ι w k L c r' r e n _ _ hc _ _ ih =>
    intro m Ψ hm
    simp only [ev, off, e]
    rw [← n Ψ]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun i hi => ih i hi _ _ (hc m hm i hi)
  | set p k r gk ih =>
    intro m Ψ hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from hm.1)
    simp only [ev, off, run_keep, run_new, zero_add, offw]
    rw [← psum_const p (N Ψ), ← wsum_add, ← wsum_mul p, ← wsum_mul p, ← wsum_add, ← wsum_add]
    refine wsum_le fun z _ => (ih z m Ψ (hm.2 z)).trans ?_
    have o := one_set hN (quad_run hN E (gk z) .new nofun) (by simpa using quad_run hN (fun a => !E a) (gk z) .new nofun)
      z.1.toFinset Ψ ht
    refine (add_le_add_left o _).trans (le_of_eq ?_)
    push_cast; ring
end Quantum.Reset
