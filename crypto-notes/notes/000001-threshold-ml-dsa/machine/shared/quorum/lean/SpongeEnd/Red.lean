import SpongeKem.Def
import SpongeEnd.Keep
import AdaptiveBinary.Wrap
/-! The reductions over the permutation: those over oracles, on the adversary that turns the leakage of the program into that of the machine
and runs the simulator. -/
namespace Threshold.Moulin.Perm
open Skel Processor Sponge
open E2E (Y)

/-- As wrap and wrapL. Calls of the permutation pass on. -/
def wrapP {C C' R : Type} (f : C → C') (an : C → R → Option R) : AdvP C R → AdvP C' R
  | .ret o => .ret o
  | .ask (.inl c) k => .ask (.inl (f c)) fun
    | .inl a => (an c a).elim (.ret default) fun a => wrapP f an (k (.inl a))
    | .inr a => wrapP f an (k (.inr a))
  | .ask (.inr p) k => .ask (.inr p) fun a => wrapP f an (k a)
  | .coin d k => .coin d fun b => wrapP f an (k b)
def mute : Ans → Ans | .seen l => .seen (unhash l) | a => a
def chunk0 : Ans → Option Y | .y y => some y | _ => none
def chunk1 {L : Type} : Ans ⊕ L → Option Y | .inl a => chunk0 a | _ => none
/-- The simulator follows paths of this many blocks at most. -/
def depth (l : Nat) : Nat := 2 ^ 26 + l / 136
variable {ι : Type} (tr : ι → Entry → Processor.Place → List Nat → Tr)
def answerP (c : CmdOn ι) (a : Ans) : Option Ans := (On.answer tr c a).map mute
noncomputable def simS (l : Nat) (A : AdvP (CmdOn ι) Ans) : Adv XQ := Five.joined (depth l) .xof chunk0 pinned (wrapP (·.1) (answerP tr) A)
noncomputable def simA (l : Nat) (A : AdvP (Adaptive (CmdOn ι)) (Ans ⊕ Loot Lang.Store)) : AdvA (Cmd XQ) Forgery :=
  Five.joined (depth l) (.base <| .xof ·) chunk1 pinned (wrapP On.bare (On.answerL (answerP tr)) A)
variable (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (m : Nat) (W : Num → Com)
/-- The program in which ML-KEM asks oracles, with its lengths shown. -/
def text (e : Entry) : Lang.Proc := On.opened (KCode.Ora.asking (code e))
noncomputable def reduce (A : AdvP (CmdOn ι) Ans) (z : Size) (l : Nat) : Red KemAt := Ora.reduce (text code) room m W (simS tr l A) z
noncomputable def reduceA (A : AdvP (Adaptive (CmdOn ι)) (Ans ⊕ Loot Lang.Store)) (z : Size) (l : Nat) : Red OpenAt :=
  Ora.reduceA (text code) room m W (simA tr l A) z
end Threshold.Moulin.Perm
