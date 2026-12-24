import Common.Threshold.Proof.SessionsTools
/-! # Proofs for stalls, blame and the relay -/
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

theorem stalls : Stalls := ⟨won (by simp), lost (by simp), lost (by simp), won (by simp), lost (by simp), won (by simp), lost (by simp),
  won (by simp)⟩
theorem explains : Explains := ⟨won (by simp), lost (by simp), won (by simp), won (by simp), won (by simp)⟩
theorem frames : Frames := ⟨won (by simp), won (by simp), lost (by simp), lost (by simp), lost (by simp), won (by simp), lost (by simp)⟩
theorem carries : Carries := ⟨won (by simp), won (by simp), lost (by simp), lost (by simp), won (by simp), won (by simp), lost (by simp)⟩
theorem ticks : Ticks := by
  refine ⟨lost ?_, won (by simp +contextual), won (by simp +contextual), won (by simp +contextual), lost ?_⟩ <;>
    (simp [-or_imp, -forall_and]; rw [if_neg fun h => by simpa using h 9 0]; simp)
theorem side_conditions : SideConditions := by
  intro τ O RO S M W E C ε
  have f : ∀ (w : Log S) i run, w.first (fun v => W.Over v 0 i run) = some ⟨w.pub, []⟩ := fun ⟨pub, l⟩ i run => by
    induction l with
    | nil => simp
    | cons e l ih => rw [first_cons, ih]; rfl
  refine ⟨fun ⟨p, r⟩ g => ?_, fun h => absurd h.1 (lt_irrefl 0), fun h => absurd h.1 (lt_irrefl 0),
    fun B => ⟨fun ⟨w, i, run, y, n⟩ => ⟨fun h => n (h.2.1 ..), fun h => n (h.2.1 ..)⟩, fun h => h.2.2, fun h A A' => ⟨h.2.2.1 A, h.2.2.2 A'⟩, fun _ h => h⟩⟩
  simp only [Model.stalled, Model.unexplained, f]
  exact ⟨leaves_bind _ _ (leaves_all _ fun _ h => (started_nil ..).1 h.1.2.1), leaves_bind _ _ (leaves_all _ fun _ h => (started_nil ..).1 h.1.2.1)⟩
theorem faithful : Faithful :=
  ⟨by simp +contextual [Wire.Faithful], fun h => by simpa using h 1 5 () (9, 0, some 1, []), fun h => by simpa using h 1 5 () (9, 0, some 1, [])⟩
end Common.Threshold.Sessions
