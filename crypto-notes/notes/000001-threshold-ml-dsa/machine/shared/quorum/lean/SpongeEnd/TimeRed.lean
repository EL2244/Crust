import SpongeEnd.Red
import SpongeKem.TimeDef
/-! The reductions over the permutation, for the game with the clock. -/
namespace Threshold.Moulin.Perm
open Skel Processor Sponge

variable {ι : Type} (tr : ι → Entry → Processor.Place → List Nat → Tr)
noncomputable def simT (l : Nat) (A : AdvP (Adaptive (TimedOn ι)) (Ans ⊕ Loot Lang.Store)) : AdvA (Timed XQ) Forgery :=
  Five.joined (depth l) (.base <| .base <| .xof ·) chunk1 pinned (wrapP On.bare (On.answerL fun c a => (On.answerT tr c a).map mute) A)
noncomputable def reduceT (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (m : Nat) (W : Num → Com) (C : Clock)
    (A : AdvP (Adaptive (TimedOn ι)) (Ans ⊕ Loot Lang.Store)) (z : Size) (l : Nat) : Red OpenAt :=
  Ora.reduceT (text code) room m W C (simT tr l A) z
end Threshold.Moulin.Perm
