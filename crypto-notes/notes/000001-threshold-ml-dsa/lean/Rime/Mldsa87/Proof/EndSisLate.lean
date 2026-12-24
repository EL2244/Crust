import Rime.Mldsa87.Proof.EndBase
import Rime.Proof.Box.GuardMix
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Sis
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (F : Tabs ρ T)

abbrev fix (s : State ρ T) (a : Vec 8 Fq → Vec 8 Fq) (u : State ρ T) : State ρ T := { u with star := a, A := s.A, dealt := s.dealt }
omit [Fintype Cn] [Nonempty Cn] in
theorem step_fix (x : Call ρ T) (s : State ρ T) (a) (h : s.dealt ≠ none ∨ ∀ r, x ≠ .deal r) :
    step O F x (fix s a s) = (step O F x s).map fun r => (r.1, fix s a r.2) := by
  cases x with
  | deal rest =>
    have e : s.dealt ≠ none := h.elim id fun h => (h rest rfl).elim
    simp only [step, State.deal, if_neg e, PMF.pure_map]
  | plant tk b =>
    simp only [step, State.plant, PMF.pure_map]
    refine congrArg PMF.pure ?_
    split
    · split_ifs <;> rfl
    · rfl
  | peek tk mu i =>
    simp only [step]
    cases s.slots tk with
    | none => dsimp only; rw [PMF.pure_map]
    | some d =>
      dsimp only
      rw [apply_ite (PMF.map _)]
      refine if_congr Iff.rfl ?_ (by rw [PMF.pure_map])
      rw [PMF.map_bind]
      refine congrArg _ (funext fun b => ?_)
      rw [apply_ite (PMF.map _), apply_ite (PMF.map _), PMF.pure_map, PMF.pure_map, PMF.map_comp]
      rfl
  | _ => simp only [step, PMF.pure_map]
variable {O F} {fin : Dig × Bytes → State ρ T → ℝ≥0∞} {fin' : Vec 8 Fq → Dig × Bytes → State ρ T → ℝ≥0∞} {A : Mat}
omit [Fintype Cn] [Nonempty Cn] in
theorem dealt_le (last : ∀ t o s a u, s.A = A → s.dealt = some (u, t) → fin o s ≤ fin' t o (fix s a s))
    (p : Prog (Call ρ T) Call.Reply (Dig × Bytes)) (t u s a) (hA : s.A = A) (hd : s.dealt = some (u, t)) :
    Hop.val (step O F) fin p s ≤ Hop.val (step O F) (fin' t) p (fix s a s) := by
  refine val_le_rel (fun s s' => s.A = A ∧ s.dealt = some (u, t) ∧ s' = fix s a s) ?_ ?_ p s _ ⟨hA, hd, rfl⟩
  · rintro o s _ ⟨h, h', rfl⟩; exact last t o s a u h h'
  · rintro x s _ G G' ⟨h, h', rfl⟩ e
    have ne : s.dealt ≠ none := by rw [h']; nofun
    rw [step_fix O F x s a (.inl ne), avg_map]
    refine (congrArg (avg · G) (step_fix O F x s s.star (.inl ne))).trans_le ?_
    rw [avg_map]
    exact Core.Mix.avg_mono _ fun r => e r.1 _ _ ⟨h, h', rfl⟩
theorem unif_shift (a : Vec 8 Fq) : (unif (Vec 8 Fq)).map (· - a) = unif _ := unif_map_equiv (Equiv.subRight a)
omit [Fintype Cn] [Nonempty Cn] in
theorem late_le (none' : ∀ o s, s.dealt = none → fin o s = 0)
    (last : ∀ t o s a u, s.A = A → s.dealt = some (u, t) → fin o s ≤ fin' t o (fix s a s))
    (p : Prog (Call ρ T) Call.Reply (Dig × Bytes)) (s : State ρ T) (hA : s.A = A) (hd : s.dealt = none) :
    (avg (unif (Vec 8 Fq)) fun t => Hop.val (step O F) fin p (fix s (fun _ => t) s)) ≤
      avg (unif (Vec 8 Fq)) fun t => Hop.val (step O F) (fin' t) p (fix s (t - ·) s) := by
  induction p generalizing s with
  | ret o => exact Core.Mix.avg_mono _ fun t => by rw [val_ret, none' o (fix s (fun _ => t) s) hd]; exact zero_le
  | draw q k ih =>
    simp only [val_draw]
    rw [Core.Mix.avg_comm, Core.Mix.avg_comm (unif (Vec 8 Fq))]
    exact Core.Mix.avg_mono _ fun b => ih b s hA hd
  | ask x k ih =>
    simp only [val_ask]
    by_cases h : ∀ r, x ≠ .deal r
    · have e (a) (G : x.Reply × State ρ T → ℝ≥0∞) : avg (step O F x (fix s a s)) G =
          avg (step O F x s) fun r => G (r.1, fix s a r.2) := by rw [step_fix O F x s a (.inr h), avg_map]; rfl
      refine le_of_eq_of_le (congrArg (avg _) (funext fun t => e (fun _ => t) fun r => Hop.val (step O F) fin (k r.1) r.2))
        (le_of_le_of_eq ?_ (congrArg (avg _) (funext fun t => e (t - ·) fun r => Hop.val (step O F) (fin' t) (k r.1) r.2)).symm)
      rw [Core.Mix.avg_comm, Core.Mix.avg_comm (unif (Vec 8 Fq))]
      exact Core.Mix.avg_mono _ fun r => ih r.1 (fix s s.star r.2) hA hd
    · obtain ⟨rest, rfl⟩ : ∃ r, x = .deal r := by simpa using h
      simp only [step, State.deal, if_pos hd, avg_pure]
      refine (congrArg (avg · _) (unif_shift rest).symm).trans_le ?_
      rw [avg_map]
      refine Core.Mix.avg_mono _ fun t => ?_
      exact dealt_le last _ t (t - rest) { s with star := fun _ => t - rest, dealt := some (t - rest, t - rest + rest) } (t - ·) hA
        (by rw [sub_add_cancel])
end Rime.Mldsa87.Ideal.Sis
