import NistP.Inversion.PackedDefs

/-!
# Further word programs for divsteps (definitions)

The first step of an inner batch with its index word apart, three more layouts of the half-delta counter, and
the clamp that keeps a counter within a byte.  Lean's core library only.
-/
namespace NistP.Inversion

/-- The ten-instruction step when the index word `i` and the halved word `h` come separately, as in
the first step of a group: the step reads the register of `g` only through its low byte and through
its half. -/
def tenStepSplit (a i h c : Word) : Regs Word :=
  let t := bzhi a i
  let n := sar c 63
  let swap := carryCmp n t
  ⟨cmov swap h a, h - (t ^^^ n), cmov swap (-c) (c + 1)⟩

/-- Counter `2^63 + 2 y + ρ` with a stray bit `ρ`; the exchange by `bzhi` on the counter. -/
def doubledSignStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let h := sar w.g 1
  let swap := (bzhi w.c w.g).msb
  ⟨cmov swap h w.a, h + (t ^^^ n) + 1, cmov swap (1 - w.c) (w.c + 2)⟩

/-- The same counter, updated by an exclusive or: nine instructions, and the error never grows. -/
def doubledMaskStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let s := bzhi n w.g
  let h := sar w.g 1
  ⟨cmov s.msb h w.a, h + (t ^^^ n) + 1, (w.c ^^^ s) + 2⟩

/-- The registers of `doubledSignStep` and `doubledMaskStep`. -/
def DoubledRep (w : Regs Word) (s : State) : Prop :=
  ScaledRep w s ∧ (w.c = word (2 ^ 63 + 2 * s.y) ∨ w.c = word (2 ^ 63 + 2 * s.y + 1))

/-- Counter `4 y + 2`; the exchange where `bzhi` on the counter is positive as a signed word. -/
def fourfoldStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let h := sar w.g 1
  let swap := BitVec.slt 0 (bzhi w.c w.g)
  ⟨cmov swap h w.a, h - (t ^^^ n), cmov swap (4 - w.c) (w.c + 4)⟩

/-- The registers of `fourfoldStep`. -/
def FourfoldRep (w : Regs Word) (s : State) : Prop := ScaledRep w s ∧ w.c = word (4 * s.y + 2)

/-- The clamp: of the size of the counter (`y` for `y ≥ 0`, `-y - 1` for `y < 0`)
plus the rest kept aside, at most `L` goes back into the
counter, with its sign, and the remainder is kept aside. -/
def clamp (L : Word) (c rest : Word) : Word × Word :=
  let n := sar c 63
  let a := (c ^^^ n) + rest
  let m := cmov (a.slt L) a L
  (m ^^^ n, a - m)

/-- The short counter `y` and the rest `d` stand for the true counter `Y`; if something is kept aside,
`y` is at least `m` away from changing its sign. -/
def Shadow (m d y Y : Int) : Prop :=
  (d = 0 ∧ y = Y) ∨ (0 < d ∧ ((m ≤ y ∧ Y = y + d) ∨ (y ≤ -m ∧ Y = y - d)))

end NistP.Inversion
