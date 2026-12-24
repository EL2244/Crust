import Rime.BoundSessions.Proof.Game.End
import Rime.BoundSessions.Proof.Game.Sessions.SessBase
open Common.Hop
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (Counts setting Log)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.End

end Rime.BoundSessions.Model.End
namespace Rime.BoundSessions.Model.Plan

end Rime.BoundSessions.Model.Plan
namespace Rime.BoundSessions.Model.Sess

end Rime.BoundSessions.Model.Sess
noncomputable section
namespace Rime.BoundSessions.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Masked Rime.BoundSessions.Model.End
open Function (update update_self update_of_ne)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O Z β : Type} {Rep : O → Type} {g : Table ρ W}

abbrev notes (P : Group (setting ρ W) × Held (setting ρ W)) (n : List (Note (setting ρ W))) : Log ρ W := n.map (P.1.gid, P.2.i, ·)
theorem allows {k : Counts} (rm : Rooms k ρ W) {l l' : Log ρ W} (e : Logs l l') (P : Group (setting ρ W) × Held (setting ρ W))
    (n : List (Note (setting ρ W))) (w : Fits k (notes P n ++ l)) : Allows (room (G := setting ρ W) l' P.1.gid) n := by
  have r := rm l l' P.1.gid e
  refine ⟨fun _ => r.1 _ w, fun m => ⟨r.1 _ w, r.2.1 _ P.2.i (List.mem_map.2 ⟨_, m, rfl⟩) w⟩, fun S ct msg m => r.2.2 P.2.i S ct msg ?_⟩
  refine Fits.sublist ?_ w
  exact ((List.singleton_sublist (a := (P.1.gid, P.2.i, .bind S ct msg))).2 (List.mem_map_of_mem (f := fun x : Note (setting ρ W) => (P.1.gid, P.2.i, x)) m)).append (List.Sublist.refl l)

theorem still_answer (a : Held (setting ρ W)) (x) : NoDraw (a.answer (T := signer ρ W) x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_pure _
theorem fixed_via' {Z' α : Type} {V' : Z' → Type} {r : (z : Z') → Prog (Ora (signer ρ W)) Ora.Ans (V' z)} (hr : ∀ z, NoDraw (r z))
    (p : Prog Z' V' α) : fixed g (p.via r) = fixed (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _)
theorem request (lg : Plan.Logged) {k : Counts} (fits : ∀ s : State ρ W, ¬ Over k s → Fits k s.log) (rm : Rooms k ρ W)
    (m : ℕ) (y : Masked.Req ρ W) : Moves g k (.request m y) := by
  intro O Rep γ s L b F F' h hF dead
  simp only [relay]
  rw [avg_send γ (.request m 0 y) (·, L) b F']
  cases hP : s.processes[m]? with
  | none =>
    have hb : b.signers[m]? = none := h.procs ▸ hP
    simp only [answer, hP, Send.call, BoundSessions.answer, hb, avg_pure']
    exact hF _ _ _ _ h
  | some P =>
    have hb : b.signers[m]? = some P := h.procs ▸ hP
    simp only [answer, hP, Send.call, BoundSessions.answer, hb, avg_map', session]
    rw [fixed_via' (still_answer P.2), fixed_via' (still_answer P.2), h.kept m]
    refine step_le _ P.1 P.2.toShare _ y _ _ _ (fun r => ?_) fun r na => dead _ _ (by_contra fun live => na ?_)
    · by_cases ov : Over k { s with kept := update s.kept m r.2.1, log := r.2.2.map (P.1.gid, P.2.i, ·) ++ s.log }
      · rw [dead _ _ ov]; exact zero_le
      · refine hF _ _ _ _ { h with kept := fun m' => ?_, logs := (lg _ _ _ _ h.logs).1 _ }
        by_cases e : m' = m
        · subst e; simp only [update_self]
        · simp only [update_of_ne (show (m', 0) ≠ (m, 0) by simp [e]), update_of_ne e, h.kept m']
    · exact allows rm h.logs P r.2.2 (fits _ live)
end Rime.BoundSessions.Model.Sess
