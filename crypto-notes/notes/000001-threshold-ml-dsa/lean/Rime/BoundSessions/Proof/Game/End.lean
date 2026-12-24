import Rime.BoundSessions.Proof.Game.Caps
import Rime.BoundSessions.Proof.Game.Sessions.End
open Common.Hop
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting Sound)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Caps

end Rime.BoundSessions.Model.Caps
namespace Rime.BoundSessions.Model.End

end Rime.BoundSessions.Model.End
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Model.Caps Rime.BoundSessions.Model.End End
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O α β : Type} {Rep : O → Type} {g : Table ρ W}

theorem avg_send (γ : (o : O) → Rep o) (y : Send ρ W) (f : y.Reply → α) (b : Low ρ W) (F : α × Low ρ W → ℝ≥0∞) :
    avg (lawWith (low g γ) (f <$> send y) b) F = avg (fixed g (BoundSessions.answer y.call b)) fun r => F (f r.1, r.2) :=
  (avg_bind (fixed g (BoundSessions.answer y.call b)) _ F).trans (congrArg (avg _) (funext fun r : y.Reply × Low ρ W => avg_pure (f r.1, r.2) F))
theorem fixed_hosts {n : ℕ} (seed : Fin n → Key) (P : Fin n → Prop) (d : ∀ j, Decidable (P j)) :
    fixed g (each n fun j => @ite _ _ (d j) (H (T := signer ρ W) (.identity (seed j))).run (pure none)) =
      .pure fun j => @ite _ (P j) (propDecidable _) (some (g (.h (.identity (seed j))))) none := by
  rw [fixed_eval g (noDraw_each fun j => by split; exacts [fun _ => trivial, trivial]), eval_each]
  congr 1; funext j
  by_cases c : P j
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl
theorem fixed_hostSign (h : Sound W) (seed c m r) :
    fixed g (BoundSessions.identitySign (T := signer ρ W) seed c m r).run = fixed g (identitySign seed c m r).run := by
  show fixed g ((need (T := signer ρ W) (W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r) >>= fun s => do
      test (W.identity.verify (W.identity.gen (g (.h (.identity seed)))).1 (context c) m.bytes s); pure s).run) =
    fixed g (need (T := signer ρ W) (W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r)).run
  cases e : W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r with
  | none => rfl
  | some s =>
    show fixed g ((test (T := signer ρ W) (W.identity.verify (W.identity.gen (g (.h (.identity seed)))).1 (context c) m.bytes s) >>= fun _ => pure s).run) = _
    rw [test, if_pos (h _ _ _ _ _ e)]; rfl
theorem Rel.shape {s L b} (h : Rel g s L b) : ∃ lk l, b = ⟨s.seed, s.vk, s.description, [], s.runs, s.processes, lk, l⟩ :=
  ⟨b.links, b.log, by rw [← h.seed, ← h.vk, ← h.params, ← h.away, ← h.runs, ← h.procs]⟩
namespace Plan
theorem final' : Final := fun _ _ _ g k _ _ weak f n _ _ _ h => final_le g k False weak f n h.params.symm (covers h.logs.quiet)
theorem name : Name := fun ρ _ W g k _ _ p O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [answer, relay, avg_pure']
  by_cases short : p.name.length < 256
  · rw [dif_pos short, avg_send]
    simp only [BoundSessions.answer, avg_pure', short, List.not_mem_nil, true_and, not_false_eq_true, Honest]
    refine hF _ _ _ _ ?_
    split
    · next c => exact { h with params := rfl, named := by rintro _ ⟨rfl⟩; exact c.2.2 }
    · exact h
  · rw [dif_neg short, if_neg fun c => short c.2.1]
    exact (hF _ _ _ _ h).trans_eq (avg_pure _ F').symm
theorem recover' : Recover := fun ρ _ W g k _ _ j r O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  refine le_of_le_of_eq ?_ (avg_send γ (.recover j r) (fun r : Bool × Bytes => (r.1, L)) _ F').symm
  obtain ⟨seed, vk, _ | p, runs, procs, kept, log⟩ := s <;> simp only [answer, BoundSessions.answer]
  · simp only [avg_pure']; exact hF _ _ _ _ h
  by_cases c : j ∉ W.C
  · simp only [if_pos c, if_pos (show Honest (G := setting ρ W) j from c), avg_bind', avg_map', avg_pure']
    refine avg_mono fun o => (avg_const _ _).symm.trans_le (avg_mono fun y => hF _ _ _ _ ?_)
    exact { h with procs := rfl }
  · simp only [if_neg c, if_neg (show ¬ Honest (G := setting ρ W) j from c), avg_pure']; exact hF _ _ _ _ h
theorem ack : Ack := fun ρ _ W g k sound _ j gid O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [relay]
  rw [avg_draw]
  refine le_of_le_of_eq ?_ (congrArg (avg _) (funext fun rnd => avg_send γ (.ack j gid rnd) (·, L) _ F')).symm
  simp only [answer, BoundSessions.answer, Honest, Away.root, Away.answer, ne_eq, reduceCtorEq, not_false_eq_true,
    implies_true, and_true]
  by_cases c : j ∉ W.C
  · simp only [if_pos c, avg_bind', avg_sample, avg_map', fixed_hostSign sound]
    exact avg_mono fun rnd => avg_mono fun o => hF _ _ _ _ h
  · simp only [if_neg c, avg_pure']; exact (hF _ _ _ _ h).trans_eq (avg_const _ _).symm
theorem opening' : Opening := fun ρ _ W g k _ _ c F F' hF => by
  simp only [BoundSessions.game, raise_lower, setup, avg_bind', avg_pure', fixed_hosts, avg_pure]
  refine avg_mono fun seed => hF _ _ _ ?_
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_, nofun, nofun, nofun, fun _ => rfl, rfl, le_rfl⟩
  simp only [if_pos hj]; rfl
end Plan
end Rime.BoundSessions.Model
