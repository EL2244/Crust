import Rime.Proof.Identity.Game.ShakePlan
import Rime.Proof.Shake.GroundFlat
open Common.Hop Rime.Identity Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Shake.Swing Rime.Shake.Grounding
open Rime.Identity (toFresh slot)
variable {ρ : Row} {σ α VK Z : Type} {V : Z → Type}
section
variable {W : World ρ.n} (C : Whole.Coding (signer ρ W)) (use : Bool)
abbrev restF := (toBytes C true).comp ((Whole.toTyped C true).comp ((recs (signer ρ W) use).comp (toFresh (signer ρ W))))
abbrev chainF := (Model.down ρ W (bytes C true).Rep).comp (restF C use)
def behind (m : ℕ) (K : Swing.Reading (signer ρ W) V) : Swing.Reading (signer ρ W) V := fun c => (Identity.lift (Identity.fresh m) c).via K
variable (g : (c : Shell.Sg (setting ρ W) ⊕ (chainF C use).Z) → Prog Z V (Two (Signing W.identity (HonestParty (setting ρ W))) (chainF C use).V c))
theorem fresh_host {G : Setting} {T : Signer G} (x : Call T) (o : ¬ x.isOra) (s : Shell.Now T) :
    (toFresh T).host x s = (Shell.serve x s).via (Identity.lift (Identity.fresh (Identity.slot s.1 x))) :=
  congrArg (fun τ => (Shell.serve x s).via (Identity.lift τ)) (if_neg o)
theorem stepBy_send {L : ℕ} (K : Swing.Reading (signer ρ W) V) (y : Send ρ W) (s : Rest ρ W) : stepBy (L := L) K (.inl (.inr y)) s =
    (fun r => (r.1, (), (), kept y r.1 s.2.2.1, r.2)) <$> (Shell.serve y.call s.2.2.2).via K := by rw [stepBy]
theorem send_by (y : Send ρ W) (t : Rest ρ W) : ((restF C use).inner Nothing (.inl (.inr y)) t).via g =
    stepBy (L := C.L) (behind (Identity.slot t.2.2.2.1 y.call) (shift (shift (shift (shift g))))) (.inl (.inr y)) t := by
  refine (via_right ..).trans ((via_forward _ _ _ _ _ _ _ rfl).trans ?_)
  refine (congrArg _ ((via_forward _ _ _ _ _ _ _ rfl).trans (congrArg _ (via_forward _ _ _ _ _ y.call
    (fun r => (r, kept y r t.2.2.1)) (by cases y <;> rfl))))).trans ?_
  refine (congrArg _ (Functor.map_map ..)).trans ((Functor.map_map ..).trans (Eq.trans ?_ (stepBy_send ..).symm))
  refine congrArg₂ _ rfl ?_
  exact (congrArg (Prog.via _) (fresh_host y.call (by cases y <;> exact Bool.false_ne_true) t.2.2.2)).trans (Swing.via_via ..)
def Idle {O : Type} (c : (O ⊕ Send ρ W) ⊕ _root_.Empty) : Prop := ∃ y, c = .inl (.inr y) ∧ ∀ s : Rime.State (signer ρ W), Identity.slot s y.call = 0
theorem idle_relay {O : Type} {Rep : O → Type} (y : Model.Move ρ W) (a : ∀ j, y ≠ .start j) (b : ∀ m r, y ≠ .deliver m r) (s) :
    Grounding.Each Idle (Model.relay (Rep := Rep) y s) := by
  have f (m s) : Grounding.Each Idle (Model.fresh (ρ := ρ) (W := W) (Rep := Rep) m s) := ⟨⟨_, rfl, fun _ => rfl⟩, fun _ => trivial⟩
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | _ | _⟩
  · rw [Model.relay]; split_ifs
    exacts [⟨⟨_, rfl, fun _ => rfl⟩, fun _ => trivial⟩, trivial]
  · exact (a j rfl).elim
  · exact (b m r rfl).elim
  · exact ⟨⟨_, rfl, fun _ => rfl⟩, fun _ => trivial⟩
  · exact fun _ => ⟨⟨_, rfl, fun _ => rfl⟩, fun _ => trivial⟩
  · exact f ..
  · rw [Model.relay]; split
    · refine ⟨⟨_, rfl, fun _ => rfl⟩, fun r => ?_⟩
      cases r with
      | none => trivial
      | some y => exact (f ..).bind fun _ => trivial
    · trivial
  all_goals rw [Model.relay]; split; exacts [⟨⟨_, rfl, fun _ => rfl⟩, fun _ => trivial⟩, trivial]
def runAt : Model.Move ρ W → All ρ W → ℕ | .start _, s => s.2.2.2.2.1.runs.length | .deliver m _, _ => m | _, _ => 0
theorem chainF_by (y : Model.Move ρ W) (s : All ρ W) :
    ((chainF C use).host (.inr y) s).via g = flatBy C.L (behind (runAt y s) (shift (shift (shift (shift g))))) y s := by
  refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans ?_))
  by_cases a : ∃ j, y = .start j
  · obtain ⟨j, rfl⟩ := a
    exact congrArg (Prog.bind · _) (send_by C use g (.start j) s.2)
  by_cases b : ∃ m r, y = .deliver m r
  · obtain ⟨m, r, rfl⟩ := b
    exact congrArg (Prog.bind · _) (send_by C use g (.step m r) s.2)
  have z : runAt y s = 0 := by cases y <;> first | rfl | exact (a ⟨_, rfl⟩).elim | exact (b ⟨_, _, rfl⟩).elim
  rw [z]
  refine Grounding.Each.serve ?_ (idle_relay y (fun j e => a ⟨j, e⟩) (fun m r e => b ⟨m, r, e⟩) s.1) _
  rintro _ t ⟨y', rfl, e⟩
  exact (send_by C use g y' t).trans (by rw [e]; rfl)
end
end Rime.Shake.Identity
