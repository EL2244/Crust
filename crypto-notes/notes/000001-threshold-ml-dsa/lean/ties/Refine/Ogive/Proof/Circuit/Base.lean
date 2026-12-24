import Refine.Ogive.Statement.Circuit
import Refine.Ogive.Statement.Values
import Rust.Std.Spec
/-! # The program and the wires of the code as those of the specification -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed

/-- Two words as a product. -/
def factorsOf (a : Array Usize 2#usize) : ℕ × ℕ := ((a.val[0]!).val, (a.val[1]!).val)
def opOf : circuit.Op → Op
  | .Fresh f => .rand f.val | .One => .one | .Only x g => .only x.val g.val | .Sum x => .sum (nats x.val)
  | .Dot x => .dot (x.val.map factorsOf)
def programOf (x : circuit.Program) : Program :=
  ⟨x.ops.val.map opOf, nats x.layer.val, x.fresh.val, nats x.gates.val, nats x.masks.val, nats x.verdicts.val⟩
def IsProgram (x : circuit.Program) (c : Program) : Prop := programOf x = c ∧ x.layers.val = c.layers ∧ x.none.val = []

/-- What step number i may read. -/
def Program.Reads (c : Program) (i : ℕ) : Op → Prop
  | .rand f => f < c.rands ∧ c.layer[i]! = 0
  | .one => c.layer[i]! = 0
  | .only x _ => x < i ∧ c.layer[x]! ≤ c.layer[i]!
  | .sum x => ∀ y ∈ x, y < i ∧ c.layer[y]! ≤ c.layer[i]!
  | .dot x => x.length ≤ 9 ∧ i ∈ c.gates ∧ ∀ y ∈ x, y.1 < i ∧ y.2 < i ∧ c.layer[y.1]! < c.layer[i]! ∧ c.layer[y.2]! < c.layer[i]!
def Op.isDot : Op → Bool | .dot _ => true | _ => false
/-- The facts on a program that the wires need. -/
structure Program.Sound (c : Program) : Prop where
  sizes : c.layer.length = c.ops.length ∧ c.ops.length ≤ 2048 ∧ c.rands ≤ 2048 ∧ c.gates.length ≤ 2048 ∧ c.slots ≤ 2 ^ 16 ∧
    c.masks.length ≤ 7 ∧ c.verdicts.length ≤ 128 ∧ 1 ≤ c.layers ∧ c.layers ≤ 2048
  reads : ∀ i < c.ops.length, c.Reads i c.ops[i]!
  gates : c.gates.Nodup ∧ ∀ g ∈ c.gates, g < c.ops.length ∧ c.ops[g]!.isDot
  ends : ∀ x ∈ c.masks ++ c.verdicts, x < c.ops.length
  top : ∀ i < c.ops.length, c.layer[i]! ≤ c.layers

/-- x holds W, and the wires of the layers below s that need no message are computed. The others are still zero. -/
structure IsWires (ρ : Row) (x : wires.Wires) (W : Wires) (s : ℕ) : Prop where
  row : ρ ∈ rows ∧ ρ.n ≠ 0 ∧ W.program = ρ.program
  program : IsProgram x.program W.program
  groups : W.p < 3 ∧ nats x.groups.val = [W.p, (W.p + 2) % 3]
  count : 8 * x.w.val = W.J ∧ 16 ∣ W.J ∧ 16 ≤ W.J ∧ W.J ≤ 4096
  rand : ∀ side < 2, bytes (x.fresh.val[side]!).val = W.rand side ∧ (W.rand side).length = W.program.rands * x.w.val
  blind : ∀ side < 2, bytes (x.blinds.val[side]!).val = W.blind side ∧ (W.blind side).length = W.program.gates.length * x.w.val
  size : x.values.val.length = 2 * x.w.val * W.program.ops.length
  values : ∀ i < W.program.ops.length, ∀ side < 2, ∀ n < W.J, bitAt (bytes x.values.val) (W.J * (2 * i + side) + n) =
    ((W.program.ops[i]!.isDot || decide (W.program.layer[i]! < s)) && W.bit side i n)
end Refine.Ogive
