import Common.Threshold.Proof.SessionsTools
/-! # Proofs for the positive goal and for live sessions -/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
noncomputable section
namespace Common.Threshold.Sessions
open Classical Finset Function Common Witness
attribute [local simp] after at' tell note tick ask opening session signs held making moving wire Wire.Relays Wire.sent Log.got Log.Clean
  Log.Corrupt party started_step started_corrupt started_nil noted_step noted_corrupt noted_nil first_cons first_nil signed_eq ret_bind
  leaves_pure Model.delivered Model.stalled Model.unexplained Model.framed Model.slandered Model.Live Log.Ready Log.Serves Log.Holds
  Model.Fitting Model.Fit Model.Honest Log.Born Log.Approved Log.Echoed Log.notes Wire.Over Wire.ticks protects_iff line_refl line_ne leaves_ret' bears fixedly
  filter_insert filter_singleton passes insert_subset_iff or_imp forall_and

theorem delivered : Delivered := ⟨won (by simp), won (by simp), lost (by simp), lost (by simp), lost (by simp)⟩
theorem half : Half := fun ε => by
  have a : chance relay.delivered (opening ++ [signs]) session = 1 := delivered.1
  have b : chance relay.delivered (opening ++ []) session = 0 := lost (by simp)
  have key : ∀ k : Bool → Prog Empty (fun _ => Unit) Prop, Env.closed.Pr (k true) = 1 → Env.closed.Pr (k false) = 0 →
      Env.closed.Pr (.draw (unif Bool) k) = 1 / 2 := fun k a b => by
    simp only [Env.closed, Env.Pr_fixed, ENNReal.toReal_eq_one_iff, ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top, or_false] at a b ⊢
    simp [fixed, PMF.bind_apply, tsum_fintype, a, b]
  have := key (fun c => relay.game {3} relay.delivered fun _ =>
    (opening ++ if c then [signs] else []).foldr (fun x k => .ask x fun _ => k) (.ret session)) a b
  exact ⟨fun h => by have := h.trans_eq this; linarith, fun h => le_of_le_of_eq (by linarith) this.symm⟩
theorem not_live : NotLive := by
  simp only [NotLive, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  have a : chance relay.delivered (opening ++ [signs, .corrupt 9]) session = 0 := lost (by simp)
  have b : chance relay.delivered (opening ++ [signs, .corrupt 2]) session = 0 := lost (by simp)
  refine ⟨⟨?_, a, b⟩, ⟨?_, a, b⟩, ⟨?_, a, b⟩, ⟨?_, a, b⟩, ⟨?_, a, b⟩, ⟨?_, a, b⟩, ⟨?_, a, b⟩, ?_, a, b⟩ <;> exact lost (by simp [(by decide : ({1, 2, 3} : Finset ℕ) ≠ {1, 2})])
/-- After the refresh the key is protected, and the new holding lies on its line. -/
theorem moved {w : Log parrot} (c : ∀ i, w.Corrupt i ↔ i = 3) (a : w.Started 1 2 (.reshare (held 0) (held 0 1).com none))
    (b : w.Noted 1 2 (.key 0)) (n : ∀ i run h new x, w.Started i run (.reshare h new x) → new = (held 0 1).com) :
    relay.Protects w false (held 0) ∧ relay.Line w true (held 0) (held 0 1) := by
  simp only [Log.Corrupt] at c
  refine ⟨⟨.inl (.inl rfl), fun h r => ?_⟩, .next (h := held 0) (c' := 1) .first ⟨none, ?_⟩ (by simp) ⟨1, rfl, 2, none, a, b⟩⟩
  · have : h = held 0 ∨ h = held 0 1 := by
      induction r with
      | first => exact .inl rfl
      | next _ q ih => obtain ⟨_, _, _, i, _, run, q⟩ := q; rw [n _ _ _ _ _ q]; rcases ih with rfl | rfl <;> exact .inr rfl
    rcases this with rfl | rfl <;> simp [c]
  · refine le_trans (by decide : 2 ≤ #({1, 3} : Finset ℕ)) (card_le_card fun x hx => mem_filter.2 ?_)
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨by simp, .inl ⟨1, rfl, 2, a⟩⟩
    · obtain rfl := mem_singleton.1 hx
      exact ⟨by simp, .inr (by simp [c])⟩
theorem stays_live : StaysLive := by
  simp only [StaysLive, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨⟨won ?_, won ?_⟩, ⟨won ?_, won ?_⟩, ⟨won ?_, won ?_⟩, won ?_, won ?_⟩, lost ?_, lost ?_⟩ <;> simp
  all_goals exact moved (by simp) (by simp) (by simp) (by simp +contextual)
theorem fallen : Fallen := by
  unfold Fallen
  intro M w
  have f : M.Fit w (held 0) := by simp [M, w, Model.roaming, Model.adaptive, Model.static]
  exact ⟨protects_of M w (.inl (.inl rfl)) f (not_agreed_of_fit M w (fun _ _ h => h.1) f (by simp [w]) _), by simp [w],
    by simp [M, w, Model.roaming, Model.adaptive, Model.static]⟩
end Common.Threshold.Sessions
