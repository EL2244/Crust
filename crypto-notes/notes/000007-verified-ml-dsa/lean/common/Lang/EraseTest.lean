import Lang.Demo
import Lang.Erase
import Lang.EraseTree
import Lang.StepsErasedDef
/-! Runs that show that erasure is not empty (no theorem rests on this module). -/
namespace MlDsa.Lang.Demo
open MlDsa.Lang.Notation

def testO : Oracle := fun q i => Fin.ofNat 256 ((q.2.1.foldl (fun h b => (h * 31 + b + 7) % 1000003) q.2.2 + 13 * i.val) * 17 / 5)
def code : Ev → List Nat
  | .leak x => 0 :: x | .hash _ l n => 1 :: n :: l | .reveal x => 2 :: x | .reply a b => 3 :: a ++ b
  | .fault => [4]
/-- No fault, and the erased run rebuilds the view of the trace. -/
def rebuilt (p : Proc) (k : Nat) : Bool × Nat × Bool :=
  let t := (trace testO p [[1], [1, 2, 3], .replicate 32 k, .replicate 128 (k + 1)]).map outside
  (t.all (code · != [4]), t.length, ((eraseEntry p [1] [1, 2, 3] 32 128).feedO testO (Seen.marks t)).1.map code == t.map code)

/-- An entry with a branch on a secret. -/
proc leaky (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[128]) {
  local out : pub u8[1];
  if priv[0] == 3 { out[0] := 1; }
  reply(out[0 :+ 0], out[0 :+ 0]);
}
example : tiny.entryChecked = true := by decide +kernel
example : leaky.entryChecked = false := by decide +kernel
#guard (List.range 8).all fun k => (rebuilt tiny k).1 && (rebuilt tiny k).2.2 && (rebuilt tiny k).2.1 > 100
#guard (rebuilt leaky 3).1 && !(rebuilt leaky 3).2.2
/-- Each query counts, on each path. -/
example (q k n) : ¬ (Sim.ask q k).Asks 0 ∧ ((Sim.ask q k).Asks (n + 1) ↔ ∀ y, (k y).Asks n) := by simp [Sim.Asks]
example (e k k' n) : ((Sim.leak e k).Asks n ↔ k.Asks n) ∧ ((Sim.mark k').Asks n ↔ ∀ x, (k' x).Asks n) ∧ Sim.done.Asks n := ⟨.rfl, .rfl, trivial⟩
/-- The work of each statement, counted by hand: e has 10 nodes, the slices x, y, z cost 64, 4, 4, and the frame has 107 words. -/
def costs : List (Stmt × List (List Nat) × Nat) :=
  let e := Expr.sel (.var 0) (.get 0 (.lit 1)) (.bin .add .u8 (.low .u8 (.tab ⟨"", .u8, #[6]⟩ (.lit 0))) (.fit .u8 (.len 0)))
  let (x, y, z) : Slice × Slice × Slice := (⟨1, .lit 0, .lit 62⟩, ⟨0, .lit 1, .lit 2⟩, ⟨1, .lit 0, .lit 2⟩)
  let upTo (a i : Nat) := Stmt.for 1 (.lit 0) (.get a (.lit i)) .skip
  let callee : Head := ⟨"", 1, [⟨"", .u8, .pub⟩], [⟨"", .u8, .pub, none, true⟩], []⟩
  [(.skip, [], 1), (.seq .stop .skip, [], 1), (.set 0 e, [], 11), (.put 1 (.lit 0) e, [], 12), (.ite (.lit 0) (.set 0 e) .skip, [], 3),
    (.ite (.lit 2) (.set 0 e) .skip, [], 13), (.for 1 (.lit 1) (.get 0 (.lit 2)) .skip, [], 8), (.seq (.xof .shake256 x [y]) (upTo 1 70), [], 140),
    (.seq (.xof .shake256 x [y, z]) (upTo 1 61), [], 150), (.seq (.reveals z y) (upTo 1 1), [[2, 3]], 19), (.seq (.reply y x) .skip, [[255]], 70),
    (.seq (.reveal 0 e) (.for 1 (.lit 0) (.var 0) .skip), [[9]], 32), (.seq (.call callee (.put 0 (.lit 0) (.lit 0)) (.var 0) none [e] [y]) (upTo 0 1), [], 27)]
def entry (c : Stmt) : Proc := ⟨⟨"", 0, [⟨"", .u8, .pub⟩, ⟨"", .u8, .pub⟩], [⟨"", .u8, .pub, none, false⟩], [⟨"", .u8, .pub, some 100, false⟩]⟩, c, .lit 0⟩
#guard costs.all fun (c, w, n) => (entry c).work (fun _ _ => 1) [[1, 2, 3]] = 107 + n && (entry c).erasedWork (fun _ _ => 1) [[1, 2, 3]] w = 107 + n
-- The clock stops at a word that does not fit.
#guard ([Stmt.reveal 0 (.lit 0), .reveals ⟨1, .lit 0, .lit 1⟩ ⟨1, .lit 1, .lit 1⟩, .reply ⟨1, .lit 0, .lit 0⟩ ⟨1, .lit 0, .lit 0⟩].map fun c =>
  [255, 256].map fun v => (entry (.seq c .skip)).erasedWork testO [[1, 2, 3]] [[v]] - 107) = [[3, 2], [8, 7], [6, 5]]
end MlDsa.Lang.Demo
