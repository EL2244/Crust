import RobustTables.Statement.Batches.Program
import MoulinTables.Proof.Engine.Plan

/-! # The values of a batch: two claims on open places, public values and outputs -/
noncomputable section
namespace RobustTables.Batch
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinTables.Run.Over (nonceX shown kitOf ownOf)
variable {p : Profile} {F : Frame p}

/-- The place is open when its item is in use: a square, a lifted bit or `e_o`. -/
def Shows : F.Spot → Prop | .square _ | .lifted _ | .difference _ => True | _ => False
/-- The element `v` is the value of the output on the streams `t`. -/
def Holds (C' : Sets p.Party p.f) (t : F.Streams) : (s : Sort' p) → F.Made s → (F.kind s).P → Prop
  | .bit, (a, b), v => F.embE v = if (kitOf C' t a).Passes .three b.val then 1 else 0
  | .ring _, (a, .inl i), v => F.down₁ v = (nonceX t a).1 i
  | .ring _, (a, .inr i), v => F.down₂ v = (nonceX t a).2 i
  | .zero, (a, i), v => v = ∑ U, (t U).1.μ a i
  | .lane _, (a, i), v => v = ∑ U, (t U).1.μ a i
  | .wide, (a, _), v => v = F.R.up (kitOf C' t a).mask
  | .key, (a, l, b), v => v = ownOf t l (·.seed a l b)
  | .guard, (a, l, false), v => v = ownOf t l (·.guard a l false)
  | .guard, (a, l, true), v => v = ∑ U, (t U).1.guard a l true
  | .toss, (a, .inr (l, 0)), v => v = ownOf t l (·.toss a (.inr (l, 0)))
  | .toss, (a, x), v => v = ∑ U, (t U).1.toss a x

/-- **Open places and public values.** -/
def ValuesShown : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (L : F.Layout C C') (o : Request F)
  h x named r, F.Ok → let P := o.program L
  (∀ y how, P.Opens y how → P.round y ≤ r + 1 → P.truth h x (P.run h x named r) y = shown h.t 0 y) ∧ (∀ y, ¬ P.Loose y) ∧
  (∀ y, P.pub (P.run h x named r) y = if P.round y ≤ r ∧ ∃ how, P.Opens y how then shown h.t 0 y else 0) ∧
  ∀ y, (∃ how, P.Opens y how) ↔ o.Has y.item ∧ Shows y
/-- **Outputs,** on a whole run. -/
def ValuesOut : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (L : F.Layout C C') (o : Request F)
  h x named r, F.Ok → p.seeds + 1 = Fintype.card (Sets p.Party p.f) → let P := o.program L; P.depth ≤ r →
  ∀ s y u, P.out s y = some u → Holds C' h.t s y (P.wire u.wire none h (P.run h x named r))

end RobustTables.Batch
