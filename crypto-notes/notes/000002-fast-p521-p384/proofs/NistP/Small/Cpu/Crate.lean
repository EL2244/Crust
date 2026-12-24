import NistP.Small.Cpu.Crated
import NistP.Small.Rust.Lowered
import NistP.Small.Step.Start
/-! # The small functions of the crate -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000

def preferred : Fn := ⟨2, [.op .and (.n 0) (.c 4) (.c 0), .op .mux (.n 2) (.c 0) (.c 26336), .op .or (.n 3) (.c 256) (.c 0), .op (.ext 0 32) (.n 1) (.c 0) (.c 0), .op .and (.n 5) (.n 4) (.c 0),
  .op (.ext 0 32) (.n 0) (.c 0) (.c 0), .op .or (.n 7) (.n 6) (.c 0)], [.n 8]⟩
def masked (o p : Isa.Op) (k : W) : Fn := ⟨2, [.op p (.n 1) (.c k) (.c 0), .op (.ext 0 32) (.n 0) (.c 0) (.c 0), .op (.ext 0 32) (.n 2) (.c 0) (.c 0), .op o (.n 3) (.n 4) (.c 0)], [.n 5]⟩
written masks : List (Program × Program) := both.map fun t => (pairing t "@only", pairing t "@prefer")
/-- STATUS: only keeps the bits of the mask with DIT, SB, AVX512 and SPACED; prefer adds only PAIRS, and without A64 AVX2, PACED, WIDE, SPACED, SHORT, MIXED and NARROW. -/
theorem only_prefer : ∀ t ∈ masks, (Acts t.1 two fun x y => y = [(x.getD 0 0).ext 0 32 &&& (x.getD 1 0 ||| 4632).ext 0 32]) ∧
    Acts t.2 two fun x y => y = [(x.getD 0 0).ext 0 32 ||| (x.getD 1 0).ext 0 32 &&& ((if x.getD 0 0 &&& 4 = 0 then 26336 else 0) ||| 256)] := fun t h =>
  ⟨equals_ways ((show ∀ t ∈ masks, Walks t.1 Text.rules [] two (fans 0 0 (fun _ => true) fun w => w.π.isEmpty && Word.sameFn .nil 0 w.fn (masked .and .or 4632)) by each_way [[[]]] (fun _ => Plot.fan)) t h),
    equals_ways ((show ∀ t ∈ masks, Walks t.2 Text.rules [] two (fans 0 0 (fun _ => true) fun w => w.π.isEmpty && Word.sameFn .nil 0 w.fn preferred) by each_way [[[]]] (fun _ => Plot.fan)) t h)⟩

/-- The field for these bits of cpu -/
def choice (x : List (ℕ × ℕ) × String) : Sets := ⟨x.1.map fun x => (0, 1, x.2, x.1), -1, .ofNat 64 (machine x.2)⟩
def onX86 (b : ℕ) : List Sets := (fieldsX86 b).map choice
def onA64 (b : ℕ) : List Sets := (fieldsA64 b).map choice
/-- The kind of field that is chosen, the machine that runs, and the set of routines -/
def choosers : List (Program × List Sets) := [384, 521].flatMap fun b =>
  [(asking smallX86 "@chosen" b [7, 13], onX86 b), (asking smallA64 "@chosen" b [7, 18], onA64 b), (asking Rust.x86 "@called" b [7, 13], onX86 b), (asking Rust.a64 "@called" b [7, 18], onA64 b),
    (asking smallX86 "@routines" b [7, 13], (fieldsX86 b).flatMap fun f => setsOf f.2 f.1), (asking smallA64 "@routines" b [7, 18], (fieldsA64 b).flatMap fun f => setsOf f.2 f.1)]

/-- Inputs: n bytes, then what the m elements of the object held.  Results: the elements, and the value. -/
def copied (n : ℕ) : Fn := ⟨2 * n, [], (List.range n).map .n ++ [.c (.ofNat 64 n)]⟩
def kept (n m : ℕ) : Fn := ⟨n + m, [], (List.range' n m).map .n ++ [.c 0]⟩
/-- Size, kind, n, m, whether in words, and the function. -/
def smalls : List (ℕ × ℕ × ℕ × ℕ × Bool × Fn) := [48, 66].flatMap fun L =>
  ([0, 1].flatMap fun k => (List.range (3 * L + 2)).map fun n => (L, k, n, 2 * L, false, if n = 2 * L then copied n else kept n (2 * L))) ++
    [(L, 2, 0, L, false, zeros L), (L, 3, 0, L, false, zeros L), (L, 4, 0, 8 * Rust.workSize, true, zeros Rust.workSize), (L, 5, 0, 8 * Rust.workSize, true, zeros Rust.workSize)]
/-- Part i of 16 of these cases, for both machines. -/
def movers (i : ℕ) := (Step.part i 16 (both.flatMap fun t => smalls.map (t, ·))).map fun (t, c) => (c, moving t c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1)

end NistP.Small.Cpu
