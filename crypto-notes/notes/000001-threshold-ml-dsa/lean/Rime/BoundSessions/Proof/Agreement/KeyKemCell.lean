import Rime.BoundSessions.Proof.Agreement.KeyKemSpec
import Rime.BoundSessions.Proof.KeyGeneration.KemCell
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Cell.law Op Op.Reply answer boxFirst kemAnswer)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.Keygen.Kem (Cpl Cpl.graph)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.BoundSessions.Keygen.Kem (Enc Whole count_below encCell fill' fillBoth kemBy mid_step)
end Rime.BoundSessions.Agreement.Keygen.Kem
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
def mid (e : Enc T) (c : Event) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws Ora.law Cell.law) (V := Below T) (boxFirst T) (fun x s => (kemAnswer C' ld x s).via (kemBy e)) (boxLast c)
theorem boxed_eq (lv : ℕ) (c : Event) : boxed C' ld lv T c =
    Game.on (laws Ora.law Cell.law) (V := Below T) (boxFirst T) (answer C' ld lv) (boxLast c) := rfl
variable {g : Whole T} {lv : ℕ} (h : lv = 3 ∨ lv = 4) (s : Box' T)
include h
theorem boxed_mid (n : ∀ x, Countable (T.A x)) (c : Event) (B : Caller T) :
    (boxed C' ld lv T c).chance B = (mid C' ld (encCell lv) c).chance B := by
  have := count_below n
  have first (g : Whole T) : (fixed g (boxFirst T)).map (fillBoth g lv) = fixed g (boxFirst T) := by
    rw [← fixed_map]; rfl
  rw [boxed_eq]
  refine le_antisymm (on_le _ (fun g s t => t = fill' g lv s) (fun g F F' u => ?_) (fun g x s t F F' r u => ?_) (fun g a s t r => r ▸ le_rfl) B)
    (on_le _ (fun g t s => t = fill' g lv s) (fun g F F' u => ?_) (fun g x t s F F' r u => ?_) (fun g a t s r => r ▸ le_rfl) B)
  · conv_rhs => rw [← first]
    exact (Cpl.graph _ _).1 _ _ fun a b e => e ▸ u _ _ _ rfl
  · rw [r, ← mid_step C' ld h]; exact (Cpl.graph _ _).1 _ _ fun a b e => e ▸ u _ _ _ rfl
  · conv_lhs => rw [← first]
    exact (Cpl.graph _ _).2 _ _ fun a b e => e ▸ u _ _ _ rfl
  · rw [r, ← mid_step C' ld h]; exact (Cpl.graph _ _).2 _ _ fun a b e => e ▸ u _ _ _ rfl
end Rime.BoundSessions.Agreement.Keygen.Kem
