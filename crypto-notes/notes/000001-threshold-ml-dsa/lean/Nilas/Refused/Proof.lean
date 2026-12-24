import Nilas.Refused.Statement
import Nilas.Main
import Common.Threshold.Refused.Proof.Marks
/-! # Nilas meets the condition on refused commands -/
noncomputable section
namespace Nilas.Shared.Refused.Proof
open Common Common.Threshold.Refused
theorem calls_map {Q α β : Type} {R : Q → Type} {o : Q → Bool} {f : α → β} {p : Prog Q R α} {n : ℕ} :
    (f <$> p).Calls o n ↔ p.Calls o n := by
  induction p generalizing n with
  | ret a => exact Iff.rfl
  | draw q k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem leaves_map {Q α β : Type} {R : Q → Type} {P : β → Prop} {f : α → β} (p : Prog Q R α) (h : ∀ a, P (f a)) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem never (P I) [Inhabited I.PK] (n) : (scheme P I n).NeverReshares .nothing := fun _ _ _ _ _ _ _ => rfl
theorem levelsAtRows : LevelsAtRows := fun w r T L n q qS U M C A a c t m o b u =>
  ⟨⟨never _ _ _, (plain _ _ Unit _ _ _ _ C (never _ _ _)).1 a c⟩, fun l => (plain_exact (never _ _ _) a c C _ _ A).trans_le
    (Shared.levelsAtRows w r T L n q qS U M C _ t (fun i => ⟨calls_map.2 (sieve_prog (calls_map.1 (m i).1)),
      calls_map.2 (sieve_prog (calls_map.1 (m i).2.1)), leaves_map _ fun _ => le_rfl⟩)
      (fun i => calls_map.2 (sieve_prog (calls_map.1 (o i)))) b u l)⟩
section
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Common.Threshold.Refused.Proof
variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n : ℕ} (M : Threshold.Model (scheme P I n))
theorem short_heeded (c) (g : Threshold.Config (scheme P I n)) : short M c { g with log := g.log.heeded .nothing } = short M c g := by
  have e (i run) : Revealed (g.log.heeded .nothing) i run ↔ Revealed g.log i run := by
    simp only [Revealed, Common.Threshold.Refused.Proof.mem_heeded, Threshold.Event.Refused, not_false_eq_true, and_true]
  simp only [short, approvals, honest_heeded, started_sign, e]
  rfl
/-- For each model, with no premise on its rules and no sieve. -/
theorem four_strict (C : Finset (Fin n)) (A : Forger P I n (Threshold.Forgery (types I n))) :
    M.adv (.random Point.law) C ((M.unapproved 4).heeded .nothing) A ≤ M.adv (.random Point.law) C (short M) (single A) := by
  unfold Threshold.Model.adv Env.Pr
  rw [Ladder.law_random, Ladder.law_random]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := le_sum_of_fixed Point.law {()} (M.game C ((M.unapproved 4).heeded .nothing) A) (fun _ => M.game C (short M) (single A)) fun γ => by
    have e : M.play C (single A) =
        (fun y => ((⟨y.1.origin, y.1.msg, y.1.sig.1, [y.1.sig.2]⟩ : Claim I n), y.2)) <$> M.play C A := by
      simp only [Threshold.Model.play, single, serve_mapped]
      exact map_after ..
    rw [Finset.sum_singleton, ← mean_ind_true, ← mean_ind_true]
    simp only [Threshold.Model.game, e, bind_map_left, Split.fixed_seq, mean_bind]
    simp only [mean_ind_true]
    refine mean_mono _ fun y hy => ?_
    rw [← short_heeded M _ y.2]
    refine last_le M γ y.1 { y.2 with log := y.2.log.heeded .nothing } fun i run k m => ?_
    rw [noted_heeded] at m
    exact fixed_leaves γ (play_noKey M C A) y hy i run k m
  simpa using this
end
theorem atItself : AtItself := fun w hw T L n q qS U M C A hA hq hN hU l t => by
  refine le_trans ?_ ((four_strict M C A).trans (Shared.atRows w hw T L n q qS U 1 M C (single A) hA hq hN hU).1)
  rcases t with rfl | t
  · exact le_rfl
  refine Threshold.Refused.Proof.adv_le (fun f g => ?_) ..
  exact Threshold.Model.forged_le M (fun w f p n => ⟨Threshold.Model.Protects.up M w t (Fin.le_last l) p,
    Threshold.Model.New.up M w t (Fin.le_last l) (fun _ _ => .inl rfl) p n⟩) f _
end Nilas.Shared.Refused.Proof
