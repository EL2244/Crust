import Rime.BoundSessions.Proof.Agreement.KeyNameDefs
import Rime.BoundSessions.Proof.Agreement.KeyPairList
import Rime.BoundSessions.Proof.KeyGeneration.PairRename
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (HonestParty atop begin named via_call via_via)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller Cell Cell.law Op Op.Reply cell read route)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.Keygen.NP (initial on_move on_same)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.BoundSessions.Keygen.NP (count_low fin₅ hostBy hostBy_via send_five through)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP.Pad
export Rime.Keygen.NP.Pad (Good RZ read' rename_eq)
end Rime.BoundSessions.Agreement.Keygen.NP.Pad
namespace Rime.BoundSessions.Agreement.Keygen.NP.Pad
export Rime.BoundSessions.Keygen.NP.Pad (asks_good fin_rho place place_ok rho_place unplace ρ)
end Rime.BoundSessions.Agreement.Keygen.NP.Pad
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP.Pad
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
def named (C' : PieceSet G) (ld : Party G) (c : Event) (b : Bool) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws (laws Ora.law Cell.law) fun _ : RZ G => unif Dig) (begin (unif _) (initial T))
    (hostBy C' ld (fun z => (ρ.route z).via (through (read' b))) 5 fun a j v ct y => ((fin₅ a j v ct y).via ρ.route).via (through (read' b)))
    fun a s => (ending T c a s).via fun z => call (Sum.inl z)
theorem named_eq (c : Event) (b : Bool) (B : Caller T) : (Hop.Rename.game (fun _ => unif Dig) b).chance
    ((atop (laws Ora.law Cell.law) (unif _) (initial T) (hostBy C' ld ρ.route 5 fun a j v ct y => (fin₅ a j v ct y).via ρ.route)
      fun a s => (ending T c a s).via ρ.route).run B) = (named C' ld c b).chance B := by
  rw [rename_eq]
  refine list_atop _ _ _ ρ _ (fun σ l => ∀ y ∈ l, Good σ y) Good nofun (fun σ l k a ha b hb e => ⟨fun _ => ?m, fun _ => Subsingleton.elim ..⟩)
    (fun σ y l g k => List.forall_mem_cons.2 ⟨g, k⟩) asks_good (fun c k => by cases c <;> first | rfl | exact nomatch k) (fun _ => rfl)
    (fun σ a j v ct y l n k => ?s) c B
  case m => have := k a ha; rw [Good, e, k b hb] at this; exact (Option.some.inj this).symm
  case s =>
    have g : Good (update σ a (update (σ a) j (some (ct, 0, v)))) ((a, j), (), v, ct) := by simp [Good]
    rw [fin_rho]
    refine fun _ _ _ _ => List.forall_mem_cons.2 ⟨g, List.forall_mem_cons.2 ⟨g, fun y hy => ?_⟩⟩
    have := k y hy; unfold Good at this ⊢
    by_cases h₁ : y.1.1 = a
    · have h₂ : y.1.2 ≠ j := fun h₂ => by rw [h₁, h₂, n] at this; exact nomatch this
      rwa [h₁, update_self, update_of_ne h₂, ← h₁]
    · rwa [update_of_ne h₁]
theorem five_le (tl : Tools) (count : ∀ x, Countable (T.A x)) (c : Event) (B : Caller T) :
    (boxed C' ld 5 T c).chance B ≤ (named C' ld c true).chance B := by
  have := count_low count
  rw [← named_eq, ← tl.renames.1, named_eq, boxed_eq]
  refine (on_same _ _ _ (h' := hostBy C' ld call 5 fin₅) _ (fun g x _ => send_five g x) B).trans (le_of_eq ?_)
  rw [← on_move tl place unplace (fun z => (place_ok z).1) fun z => (place_ok z).2]
  unfold named; congr 2
  · funext x s; rw [hostBy_via]; simp only [via_call, via_via, rho_place]
  · funext a s; exact ending_via (fun _ => by rfl) ..
end Rime.BoundSessions.Agreement.Keygen.NP.Pad
