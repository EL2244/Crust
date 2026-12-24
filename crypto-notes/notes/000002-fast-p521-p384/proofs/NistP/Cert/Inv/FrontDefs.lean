import NistP.Inversion.InverseAsmDefs
/-!
# The steps and joints that the x86-64 inversions share (definitions)

A group takes `N ≤ 26` steps of any rule on the low 26 bits of `f` and `g`, with a mark in `g` that carries the
second column of the matrix times `2^sc`.  `enc` is the layout of the counter.
-/
namespace NistP.Inversion

/-- The registers between groups stand for the low 26 bits of the state. -/
def Starts (enc : Int → Word) (c : Chain) (s : State) : Prop :=
  c.a = word (64 * (s.f % 2 ^ 26)) ∧ c.h = word (64 * (s.g % 2 ^ 26)) ∧
  ((c.g.toNat : Int) % 256 = 128 * s.g % 256 ∨ (c.g.toNat : Int) % 256 = 128 * s.g % 256 + 1) ∧
  c.y = enc s.y

/-- The state on which a group runs: the low bits with the mark `2^(27 + N + sc)`. -/
def State.marked (N sc : Nat) (s : State) : State := ⟨s.y, s.f % 2 ^ 26, s.g % 2 ^ 26 + 2 ^ (27 + N + sc)⟩

/-- The registers inside a group. -/
def Rep (enc : Int → Word) (w : Regs Word) (s : State) : Prop := ScaledRep w s ∧ w.c = enc s.y

/-- Step number `k` of the rule of period three, with the index word `i` and the halved word `h` apart;
`n` is the turned counter of the step before.  Returns the registers and the turned counter. -/
def threeStep (k : Nat) (a i h c n : Word) : Regs Word × Word :=
  let n := if k % 3 = 1 then n else c.rotateRight 32
  let t := bzhi a i
  let swap := (bzhi (c.setWidth 32) i).msb
  (⟨cmov swap h a, if k % 3 = 2 then h + t else h - t,
    cmov swap n (if k % 3 = 0 then c else c + word (1 - 2 ^ 32))⟩, n)

/-- The registers before step number `k` of the rule of period three. -/
def ThreeRep (k : Nat) (w : Regs Word) (n : Word) (s : State) : Prop :=
  w = publicRegs paired64 s ∧ (k % 3 = 1 → 0 ≤ s.y → n = paired64.enc (-s.y))

/-- The matrix of a group, scaled. -/
def groupMat (r : Rule) (s : State) (N sc : Nat) : Mat := (mat r s N).scale (2 ^ sc)

/-- The kept word `64 f1 + 2^33 V` as an integer. -/
def keptF (r : Rule) (s : State) (N sc : Nat) : Int := 64 * (run r (s.low 26) N).f + 2 ^ 33 * (groupMat r s N sc).v

/-- The kept word `64 g1 + 2^33 R` as an integer. -/
def keptG (r : Rule) (s : State) (N sc : Nat) : Int := 64 * (run r (s.low 26) N).g + 2 ^ 33 * (groupMat r s N sc).r

end NistP.Inversion
