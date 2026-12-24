import Adaptive.JDef
import Moulin.TDef
import Model.AC.Game
/-! The reduction for the game with a clock and adaptive corruptions. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AX E2E.AC Fields MM Spec Classical
noncomputable section

abbrev CCA (α : Type) := Prog (CCmdA K) (RAnsA K) α
/-- Commands of the model, below its clock. -/
def belowA {α : Type} : RCA α → CCA α
  | .ret x => .ret x
  | .ask q k => .ask (match q with | .c x => .c (.base x) | .corrupt p => .corrupt p) fun a => belowA (k a)
  | .coin d k => .coin d fun b => belowA (k b)
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (C : Clock)
def redTC (E : Env) (pad : Orc.Pad) (x : Shade) (T : Time) (c : Timed XQ) : CCA (Threshold.Ans × Shade × Time) :=
  match inner C x.s.w T c with
  | none => let t := later C x.s.w T x.s.w.procs.length c; .ask (.c (.tick (t.now - T.now))) fun _ => .ret (.seen [], x, t)
  | some q => (belowA (redC code room E pad x q)).map fun r => (r.1, r.2, later C x.s.w T r.2.s.w.procs.length c)
def redTA (E : Env) (pad : Orc.Pad) (s : Shade × Time) : Adaptive (Timed XQ) → CCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade × Time)
  | .base c => if ∀ p ∈ c.cmd.bind s.1.s.w.actor, Honest s.1.W p then (redTC code room C E pad s.1 s.2 c).map fun r => (.inl r.1, r.2)
      else .ret (.inl (.seen []), s)
  | .corrupt p => (belowA (redF code E pad s.1 p)).map fun r => (r.1, r.2, s.2)
/-- The play, with f on its output. -/
def padTA (W : Num → Com) {α β : Type} (A : AdvA (Timed XQ) α) (f : α → Shade → β) (pad : Orc.Pad) : CAdvA K β := fun E =>
  (A.via (redTA code room C E pad) ({ W := W, W0 := W }, {})).map fun r => f r.1 r.2.1
def advLT (W : Num → Com) {α β : Type} (A : AdvA (Timed XQ) α) (f : α → Shade → β) : CAdvA K β := fun E =>
  .coin Orc.padLaw fun pad => padTA code room C W A f pad E
/-- **The forger in the model, before its clock.** -/
def advTA (W : Num → Com) (A : AdvA (Timed XQ) Forgery) : CAdvA K (Key × Bytes × Bytes) := advLT code room C W A fun o x => forgery o x.s
end
end Threshold.Moulin
