import Rime.BoundSessions.Proof.Agreement.KeyNameMove
import Rime.BoundSessions.Proof.KeyGeneration.PairGive
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' Fit Hop atop box_atop calls keyed_atop serve_still serve_via)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller Cell Cell.law Op Op.isOra act answer route)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.Keygen.NP (card_bytes initial on_move serve_unit)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.BoundSessions.Keygen.NP (Give.κ answer_move atop_profile atop_steps eqv_bind eqv_got eqv_must eqv_starOf high_via)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP.Give
export Rime.Keygen.NP.Give (may)
end Rime.BoundSessions.Agreement.Keygen.NP.Give
namespace Rime.BoundSessions.Agreement.Keygen.NP.Give
export Rime.BoundSessions.Keygen.NP.Give (back seven six κ)
end Rime.BoundSessions.Agreement.Keygen.NP.Give
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {lv w : ℕ}
namespace Give
def layer (C' : PieceSet G) (ld : Party G) (c : Event) := atop (laws Ora.law Cell.law) (unif _) (initial T)
  (fun x s => (answer C' ld 7 x s).via κ.route) fun a s => (ending T c a s).via κ.route
theorem early (tl : Tools) (c : Event) (B : Caller T) :
    (Keyed.early (may G) fun _ => unif Key).chance ((layer C' ld c).run B) = (boxed C' ld 6 T c).chance B := by
  rw [boxed_eq, ← on_move tl (ν' := laws (laws Ora.law Cell.law) (Keyed.Cell.law fun _ => unif Key)) six back
    (by rintro ((x | _ | _ | _) | x) <;> first | rfl | (cases x <;> rfl))
    (by rintro ((x | _ | _ | _) | x) <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _))]
  refine box_atop (fun _ _ => True) _ _ (fun _ => trivial) (fun x s t _ => ⟨?_, leaves_true _⟩) (fun a s t _ => ⟨?_, leaves_true _⟩) B
  · rw [serve_via, serve_unit]
    refine high_via (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun a j => ?_) x ?_ ?_
    · rintro (x | _ | _ | _) <;> first | rfl | (cases x <;> rfl)
    · intro x k; cases x <;> first | rfl | exact k.elim
    · exact eqv_bind (eqv_got _) fun _ => rfl
    · rintro a j V y rfl
      simp only [act, Nat.reduceLeDiff, if_true]
      refine eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_bind (eqv_got _) fun _ => rfl) fun _ =>
        eqv_bind (eqv_must _) fun _ => eqv_bind rfl fun _ => rfl
    · rintro a j V rfl
      simp only [act, Nat.reduceLeDiff, if_true]
      exact eqv_bind (eqv_must _) fun _ => eqv_bind (eqv_got _) fun _ => rfl
  · rw [serve_via, serve_unit]; exact ending_via (fun _ => by rfl) ..
theorem late (tl : Tools) (c : Event) (B : Caller T) :
    (Keyed.late (may G) fun _ => unif Key).chance ((layer C' ld c).run B) = (boxed C' ld 7 T c).chance B := by
  rw [boxed_eq, ← on_move tl (ν' := laws (laws Ora.law Cell.law) (Keyed.Cell.law fun _ => unif Key)) seven back
    (by rintro ((x | _ | _ | _) | x) <;> first | rfl | (cases x <;> rfl))
    (by rintro ((x | _ | _ | _) | x) <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _))]
  refine box_atop (fun _ t => t = []) _ _ (fun _ => rfl) ?_ ?_ B <;> rintro x s _ rfl <;>
    rw [serve_via, serve_still (e := seven.route) (by rintro ((x | _ | _ | _) | x) <;> first | rfl | (cases x <;> rfl))]
  · exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => rfl⟩
  · exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
end Give
theorem gives (tl : Tools) {c : Event} {B : Caller T} {v : Gains} {M : ℕ} (fit : Fit T C' ld w) (hv : v.Bounds Op.isOra B)
    (hM : Sends Op.isOra B M) :
    Hop v (calls G w M) ((boxed C' ld 6 T c).chance B) ((boxed C' ld 7 T c).chance B) (G.n ^ 2) (G.n ^ 2) 512 := by
  have : Nonempty (Give.layer (T := T) C' ld c).σ := ⟨initial T 0⟩
  have := keyed_atop tl (fun _ => unif Key) (G.n ^ 2) (fun _ => (Finset.card_le_univ _).trans (by simp [sq])) (Give.layer C' ld c)
    (atop_profile (lv := 7) (by decide) (by decide) (fun _ => Give.κ) (fun _ _ => rfl)
      (by rintro s (x | _ | _ | _) y e <;> first | (cases e; done) | (cases x <;> cases e <;> rfl))
      fun _ _ _ => ⟨fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩)
    (atop_steps (answer_move fit _ _) fun a s => ending_calls c (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) a _) hv hM
  rw [Give.early tl, Give.late tl, card_bytes] at this
  simpa [Hop, calls, sq] using this
end Rime.BoundSessions.Agreement.Keygen.NP
