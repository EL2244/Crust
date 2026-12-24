import MoulinBinary.OutStmt
import Coordinator.TableStmt
import Coordinator.ListStmt
/-! The statements on tables and batches, on machine code. -/
namespace Threshold.Moulin.Out
open Skel Processor

variable {ι ι' ε : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (D : ι' → Binary ε) (phaseEntry : ε → Lang.Proc)
def TablesOn (red : (Num → Com) → Prog (CmdOn ι) Ans Copies → (n k r g : Nat) → KemAdv) : Prop :=
  BoundedOn B code D phaseEntry red (fun c => c.name :: c.ks.map fun k => c.name ++ k.2.2.1 ++ k.2.2.2) fun m _ => misheld m
def Raw.strings (x : Raw) : List Octets := x.1 :: x.2.1 :: x.2.2.1
def Line.Short (l : Line) : Prop := l.a < 2 ^ 31 ∧ l.b < 2 ^ 31 ∧
  ∀ x ∈ [l.task, l.coins, l.hand, l.tags, l.shut, l.sym, l.fake] ++ l.ys ++ l.xs ++ l.zs ++ l.sums, x.length ≤ 2 ^ 31
/-- As Tables, Agrees, Lines and Lists, if rd gives short strings. All calls run on the binaries. -/
def BatchCoordOn (J : BatchCoord) (red₁ red₂ red₃ red₄) := TablesOn B code D phaseEntry red₁ ∧
  (BoundedOn B code D phaseEntry red₂ (fun c => c.2.req :: c.1.strings) fun _ x W c w P => unsheeted J W c w P x) ∧
  (∀ rd, (∀ y, Line.Short (rd y)) → BoundedOn B code D phaseEntry red₃ (fun _ => []) fun m x W c w P => framed code J rd W c w P (m 0) x) ∧
  ∀ rd, (∀ y k, ((rd y).2 k).1.length ≤ 2 ^ 24) → BoundedOn B code D phaseEntry red₄ (·.raw.strings) fun m x W c w P => misread code J rd W c w P m x
end Threshold.Moulin.Out
