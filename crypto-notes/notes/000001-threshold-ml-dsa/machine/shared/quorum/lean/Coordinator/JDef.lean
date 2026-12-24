import Coordinator.Stage
import Moulin.RedDef
/-! Notions for the join: the reduction, results under a fixed oracle, and points whose answers start alike. -/
namespace Threshold.Moulin.Out
open Skel E2E E2E.RO Spec Classical
noncomputable section

section
variable {α β : Type} (tail : (Num → Com) → Setup → α × Shadow → RC β) (ev : Setup → β → RWorld K → Prop)
  (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
def advT (U : Setup) (A : Prog (Cmd XQ) Threshold.Ans α) : RAdv K (α × Shadow) := fun E =>
  .coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map id
def finT (U : Setup) (_ : Env) (o : β) (s : RWorld K) : BP K Bool := .ret (decide (ev U o s))
/-- The play in the model, then the commands tail, and the test fin or the event ev. -/
def reduceG (fin : Setup → Env → β → RWorld K → BP K Bool) (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
    (A : Prog (Cmd XQ) Threshold.Ans α) (n k r g : Nat) : KemAdv :=
  let U := setupOf W
  kemProg codec (rprog U (Lim.cap ⟨n, k, r, g⟩) n false (Borne U) (fun E => (advT code room W U A E).bind (tail W U)) (fin U))
def reduceT := reduceG tail (finT ev) code room
end

/-- All results under the oracle O have the property p. -/
def Always {X A α : Type} (O : X → A) (p : α → Prop) : Prog X A α → Prop
  | .ret a => p a
  | .ask x k => Always O p (k (O x))
  | .coin _ k => ∀ b, Always O p (k b)
/-- The points that a program without coins asks. -/
def asks {X A α : Type} (O : X → A) : Prog X A α → List X
  | .ask x k => x :: asks O (k (O x))
  | _ => []
/-- Sixteen values of a late stream. -/
def tip (b : Big) : List Nat := tab 16 fun n => bigP b (269884 + n)
def Alike (a b : Big) : Prop := a.take 64 = b.take 64 ∨ tip a = tip b
/-- An answer starts with zeros, or two answers are alike. -/
def Clash (Ω : Pt → Big) (l : List Pt) : Prop := ∃ x ∈ l, (Ω x).take 32 = List.replicate 32 0 ∨ ∃ y ∈ l, x ≠ y ∧ Alike (Ω x) (Ω y)
end
end Threshold.Moulin.Out
