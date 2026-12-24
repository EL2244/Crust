import Refine.MoulinMajority.Join.FedLazy
import Refine.MoulinMajority.Join.FedSpec
open MoulinMajority
/-! # From drawn tables to the game on bytes -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {α : Type} {k : Kit G}

theorem distOn_eq {Q σ : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) :
    distOn ans p s = lawWith ans p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => simp only [distOn, lawWith, ih]
  | ask x f ih => simp only [distOn, lawWith, ih]
/-- A world that keeps step with the relay at each drawn table wins no more often than the relay's attacker. -/
theorem carried_of_keeps {win : Tables → World G → α → Prop} {last : α → State G → Box.X Bool} (hl : ∀ a z, NoDraw (last a z))
    (h : ∀ r M, Reach G M → Keeps k r M win last) : Carried k win last := by
  intro r A M hR hM
  refine Fed.upper_le k (relayed k) ({}, []) last r A _ fun d => ?_
  obtain ⟨Rel, h0, hstep, hbroke, hwin⟩ := h r M hR d
  simp only [play, distOn_eq]
  exact Fed.play_le k (relayed k) ({}, []) last (Tables.of k r d) 2 M Call.isOra (World.move k (Tables.of k r d))
    (fun s => { seeds := s }) (fun a w => w.broke ∨ win (Tables.of k r d) w a) Rel hl h0 hstep
    (fun a n w t s hr hb => hwin a n w t s hr (hb.resolve_left (by simp [hbroke n w t s hr]))) A hM
theorem verdict_noDraw (b a) (z : State G) : NoDraw (adversaryWins b a z) := by
  have hh (y : Bytes) : NoDraw (MoulinMajority.hash y) := .call' _
  have hd (pk m) : NoDraw (digest MoulinMajority.hash pk m) := (hh _).bind fun _ => (hh _).bind fun _ => .ret _
  rcases a with ⟨no, m, σ⟩ | ⟨no, s⟩ | ⟨no, x⟩ | ⟨no, x⟩ <;> simp only [adversaryWins]
  · rcases z.stored[no]? with _ | ⟨_, key, _⟩
    · exact .ret _
    · exact (NoDraw.call' _).bind fun _ => NoDraw.bind (NoDraw.bind ((hd _ _).bind fun _ => (hh _).bind fun _ => .ret _)
        fun _ => (hh _).bind fun _ => .ret _) fun _ => (hd _ _).bind fun _ => .ret _
  · rcases z.stored[no]? with _ | ⟨_, key, _⟩
    · exact .ret _
    · exact (NoDraw.call' _).map _
  · exact .ret _
  · exact .ret _
theorem broken_noDraw (a) (z : State G) : NoDraw (inconsistent a z) := by
  refine NoDraw.bind ?_ fun _ => .ret _
  induction z.reports with
  | nil => exact .ret _
  | cons x l ih => rw [List.mapM_cons]; exact ((NoDraw.call' _).map _).bind fun _ => ih.bind fun _ => .ret _
end Refine.Moulin
