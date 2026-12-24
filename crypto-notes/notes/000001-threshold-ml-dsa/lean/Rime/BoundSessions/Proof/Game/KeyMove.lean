import Rime.BoundSessions.Proof.Game.Caps
import Rime.BoundSessions.Proof.Game.KeyB
import Rime.BoundSessions.Proof.Game.Sessions.KeyMove
import Rime.Witness.Live.KeyRun
namespace Rime.BoundSessions.Live
export Rime.Live (fixed_of_noDraw honest low)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Key

end Rime.BoundSessions.Model.Key
noncomputable section
namespace Rime
namespace BoundSessions
section
namespace Model
namespace Key
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Control
open Common.Hop (avg_map avg_le_avg avg_const)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β O : Type} {Rep : O → Type} {g : Table ρ W}

theorem avg_agree {u : Y (signer ρ W) (_root_.Rime.BoundSessions.Model.Message ρ W × β)} {l : Y (signer ρ W) (BoundSessions.Message (setting ρ W) × β)} (h : Agree g u l)
    {F : Option (_root_.Rime.BoundSessions.Model.Message ρ W × β) → ℝ≥0∞} (Φ : Option (Option (_root_.Rime.BoundSessions.Model.Message ρ W) × β) → ℝ≥0∞)
    (le : ∀ o ∈ (fixed g u.run).support, F o ≤ Φ (o.map up)) :
    avg (fixed g u.run) F ≤ avg (fixed g l.run) fun o => Φ (o.map dn) :=
  (avg_le_avg le).trans_eq ((avg_map _ _ Φ).symm.trans ((congrArg (avg · Φ) h).trans (avg_map _ _ Φ)))
theorem avg_send (γ : (o : O) → Rep o) (y : Send ρ W) (f : y.Reply → α) (b) (F : α × Low ρ W → ℝ≥0∞) :
    avg (lawWith (low g γ) (f <$> send y) b) F = avg (fixed g (BoundSessions.answer y.call b)) fun r => F (f r.1, r.2) :=
  (avg_bind ..).trans (congrArg (avg (fixed g (BoundSessions.answer y.call b))) (funext fun r => avg_pure (f r.1, r.2) F))
theorem rel_runs {s L b} (h : Rel g s L b) (l : List (Fin ρ.n × Option (Run (setting ρ W))))
    (hl : ∀ y ∈ l, y ∈ s.runs ∨ y.1 ∉ W.C ∧ ∀ a ∈ y.2, Signed g (s.seed y.1) y.1 a) :
    Rel g { s with runs := l } L { b with runs := l } :=
  { h with
    runs := rfl
    seats := fun y hy => (hl y hy).elim (h.seats y) (·.1)
    signed := fun y hy => (hl y hy).elim (h.signed y) (·.2) }
theorem same {α α' : Type} {a : α} {a' : α'} {F F'} (h : F a ≤ F' a') :
    avg (fixed g (pure a : X (signer ρ W) α)) F ≤ avg (fixed g (pure a' : X (signer ρ W) α')) F' :=
  (avg_pure ..).trans_le (h.trans_eq (avg_pure a' F').symm)
end Key
namespace Plan
open Rime.BoundSessions.Model.Key Rime.BoundSessions.Live Rime.BoundSessions.Control Classical Shared.Games Shared.GamesRime Common
open Common.Hop (avg_le_avg avg_const)
theorem start : Start := fun ρ hρ W g k hs hu j O Rep γ s L b F F' h le out => by
  refine le_of_le_of_eq ?_ (avg_send (g := g) γ (.start j) (fun r : Option (BoundSessions.Message (setting ρ W)) => (r.bind _root_.Rime.BoundSessions.Model.seen, L)) b F').symm
  obtain ⟨sd, vk, pa, ru, pr, ke, lg⟩ := s; obtain ⟨sd', vk', pa', aw, ru', pr', lk, lg'⟩ := b
  obtain rfl : sd' = sd := h.seed
  obtain rfl : pa' = pa := h.params
  obtain rfl : ru' = ru := h.runs
  cases pa' with
  | none => exact same (le _ _ _ _ h)
  | some p =>
    simp only [answer, BoundSessions.answer]
    by_cases hj : j ∈ W.C
    · rw [if_neg (not_not.2 hj), if_neg fun c => c.1 hj]; exact same (le _ _ _ _ h)
    rw [if_pos hj, avg_fixed_bind]
    split
    · rw [avg_fixed_map]
      obtain ⟨ag, sg⟩ := round1 ρ hρ W g k hs hu p (sd' j) j
      refine (avg_agree ag (fun o => F' ((o.bind (·.1), L), ⟨sd', vk', some p, aw, ru' ++ [(j, o.map (·.2))], pr', lk, lg'⟩))
        fun o ho => ?_).trans_eq (congrArg _ (funext fun o => by cases o <;> rfl))
      refine (avg_pure ..).trans_le ((le _ _ _ _ (rel_runs h _ fun y hy => ?_)).trans_eq (by cases o <;> rfl))
      refine (List.mem_append.1 hy).imp_right fun e => ?_
      cases List.mem_singleton.1 e
      refine ⟨hj, fun a ha => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact sg o ho y hy
    · rename_i c
      refine ((avg_le_avg fun o _ => (avg_pure ..).trans_le (out _ _ ?_).le).trans_eq (avg_const _ 0)).trans zero_le
      by_contra n
      exact c ⟨hj, (room' ρ hρ W g k hs hu).2.1 ⟨sd', vk, some p, ru', pr, ke, lg⟩ j _ n⟩
theorem deliver : Deliver := fun ρ hρ W g k hs hu m r O Rep γ s L b F F' h le out => by
  refine le_of_le_of_eq ?_ (avg_send (g := g) γ (.step m r) (fun r : Option (BoundSessions.Message (setting ρ W)) => (r.bind _root_.Rime.BoundSessions.Model.seen, L)) b F').symm
  obtain ⟨sd, vk, pa, ru, pr, ke, lg⟩ := s; obtain ⟨sd', vk', pa', aw, ru', pr', lk, lg'⟩ := b
  obtain rfl : sd' = sd := h.seed
  obtain rfl : pa' = pa := h.params
  obtain rfl : ru' = ru := h.runs
  simp only [answer, BoundSessions.answer]
  cases pa' with
  | none => exact same (le _ _ _ _ h)
  | some p =>
    rcases e : ru'[m]? with _ | ⟨j, _ | a⟩
    · exact same (le _ _ _ _ h)
    · exact same (le _ _ _ _ h)
    have mem := List.mem_of_getElem? e
    have hj := h.seats _ mem
    have hk : p.keys j = hostKey g (sd' j) := Option.some.inj ((h.named p rfl j hj).symm.trans (h.hosts j hj))
    obtain ⟨ag, sg⟩ := steps g hs r p (sd' j) j a hk (h.signed _ mem a rfl)
    dsimp only
    rw [avg_fixed_bind, avg_fixed_bind]
    refine (avg_agree ag (fun o => F' ((o.bind (·.1), L), ⟨sd', vk', some p, aw, ru'.set m (j, o.bind (·.2)), pr', lk, lg'⟩))
      fun o ho => ?_).trans_eq (congrArg _ (funext fun o => ?_))
    · refine (avg_pure ..).trans_le ((le _ _ _ _ (rel_runs h _ fun y hy => ?_)).trans_eq (by cases o <;> rfl))
      refine (List.mem_or_eq_of_mem_set hy).imp_right fun e => ?_
      subst e
      refine ⟨hj, fun a ha => ?_⟩
      obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.1 ha
      exact sg o ho y hy a ha
    · rw [avg_fixed_map]
      cases o with
      | some y => rw [Option.elim_some, avg_fixed_pure]; rfl
      | none =>
        obtain ⟨ks, x, ps, v⟩ := val_spill (T := signer ρ W) g j a r
        rw [Option.elim_none, fixed_of_noDraw g (sure_spill (T := signer ρ W) j a r), avg_pure]
        exact congrArg (fun z : Option (BoundSessions.Message (setting ρ W)) => F' ((z.bind _root_.Rime.BoundSessions.Model.seen, L), _)) v ▸ rfl
end Plan
end Model
end
end BoundSessions
end Rime
