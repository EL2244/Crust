import Common.Tools.Prog
import Shared.Games.Base.Mean
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Box.KeyPlan
import MoulinUnaided.Proof.Box.KeyRealTwin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
namespace KeyReal
variable {G : Setup} {O : Table} {s : State G}

theorem fixed_records (l : List (Party G × StoredShare)) : fixed O (l.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho) : X _) =
    PMF.pure (l.map fun x => (x.2, O (.a x.2.rho))) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih]; rfl
theorem fixed_broken (s : State G) : fixed O (broken () s) true = if s.Broken O then 1 else 0 := by
  rw [broken, fixed_bind, fixed_records, PMF.pure_bind, fixed_pure, PMF.pure_apply]
  simp only [State.Broken, List.forall_mem_map, true_eq_decide_iff]
  congr

def Bare (s : State G) : Prop := s.runs = [] ∧ s.stored = [] ∧ s.reports = []
theorem bare_inRun (h : Bare s) (r f) : Sure O (s.inRun r f) fun o => Bare o.2 := by
  rw [State.inRun, h.1]; exact sure_map (sure_pure h)
theorem bare_inWave (h : Bare s) (c f) : Sure O (s.inRequest c f) fun o => Bare o.2 := by
  rw [State.inRequest]
  cases s.requests[c]? with
  | none => exact sure_pure h
  | some a => exact bare_inRun h _ _
theorem bare_kept (z : G.R + G.Rh = 0) (h : Bare s) (x : Call G) : Sure O (answer x s) fun o => Bare o.2 := by
  cases x with
  | ora z => exact sure_map fun _ _ => h
  | look => exact sure_pure h
  | toss ρ v =>
    rw [answer, State.toss]
    split_ifs
    · intro o ho
      rw [fixed_map] at ho
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      exact h
    · exact sure_pure h
  | net => exact bare_inRun h _ _
  | relay => exact bare_inRun h _ _
  | turn => exact bare_inWave h _ _
  | unpad => exact bare_inWave h _ _
  | keygen N =>
    rw [answer]
    split
    · next hc =>
      simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hc
      obtain ⟨_, -, _, -, ⟨lt, -⟩, -⟩ := hc
      omega
    · exact sure_pure h
  | reshare P key N =>
    rw [answer]
    split
    · next hc =>
      simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hc
      obtain ⟨_, -, _, -, ⟨lt, -⟩, -⟩ := hc
      omega
    · exact sure_pure h
  | batch P key nb y =>
    rw [answer]
    split
    · next hc =>
      simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hc
      obtain ⟨j, l, _, -, ⟨-, t, -⟩, -⟩ := hc
      exact absurd (h.2.1 ▸ t.2.2 j (lead_mem l)) List.not_mem_nil
    · exact sure_pure h
end KeyReal

end MoulinUnaided.Box
