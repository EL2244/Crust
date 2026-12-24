import NistP.Small.Aeneas.Writers.Tactic
/-! # The shadows of the writers (written by tools-aeneas/shadow.py) -/
namespace NistP.Small.Aeneas.Shadow
open _root_.Aeneas _root_.Aeneas.Std ControlFlow fastp
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
variable {E : Env} {w : World}
unseal fastp.machine.SLOT fastp.machine.SLOTS fastp.comb.PIECE fastp.comb.FIRST fastp.machine.N fastp.machine.HALF fastp.windows.TABLES fastp.comb.POINTS fastp.windows.GIVEN fastp.windows.ZERO_AT fastp.windows.ENTER fastp.windows.RESULTS fastp.windows.SPARE fastp.machine.P fastp.comb.FROM_START fastp.machine.END fastp.curve.PUBLIC_KEY fastp.curve.JAC fastp.curve.OPEN_BYTE
attribute [local irreducible] M

def curve.SIGN.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  Shadow.add i1 1
def curve.SIGN : M ℕ := ok 3
unseal M in
theorem curve.SIGN.sim : Sim E w fastp.curve.SIGN curve.SIGN fun _ => w :=
  .use (x := curve.SIGN.steps) (by unfold fastp.curve.SIGN curve.SIGN.steps; sim) rfl fun _ => rfl

def comb.NOUGHT : M Shadow.Run := Shadow.run 0 1
theorem comb.NOUGHT.sim  :
    Sim E w (fastp.comb.NOUGHT ) (comb.NOUGHT ) fun _ => w := by
  unfold fastp.comb.NOUGHT comb.NOUGHT; sim

def machine.ZERO.steps : M ℕ := do
  let i ← Shadow.add 8 1
  let i1 ← Shadow.add i 1
  Shadow.add i1 1
def machine.ZERO : M ℕ := ok 11
unseal M in
theorem machine.ZERO.sim : Sim E w fastp.machine.ZERO machine.ZERO fun _ => w :=
  .use (x := machine.ZERO.steps) (by unfold fastp.machine.ZERO machine.ZERO.steps; sim) rfl fun _ => rfl

def machine.SLOT : ℕ := 10

def machine.SLOTS : ℕ := 25

def machine.DIGITS_AT.steps : M ℕ := Shadow.mul machine.SLOT machine.SLOTS
def machine.DIGITS_AT : M ℕ := ok 250
unseal M in
theorem machine.DIGITS_AT.sim : Sim E w fastp.machine.DIGITS_AT machine.DIGITS_AT fun _ => w :=
  .use (x := machine.DIGITS_AT.steps) (by unfold fastp.machine.DIGITS_AT machine.DIGITS_AT.steps; sim) rfl fun _ => rfl

def machine.FIELD_AT.steps : M ℕ := do
  let i ← machine.DIGITS_AT
  let i1 ← Shadow.add i 54
  Shadow.add i1 200
def machine.FIELD_AT : M ℕ := ok 504
unseal M in
theorem machine.FIELD_AT.sim : Sim E w fastp.machine.FIELD_AT machine.FIELD_AT fun _ => w :=
  .use (x := machine.FIELD_AT.steps) (by unfold fastp.machine.FIELD_AT machine.FIELD_AT.steps; sim) rfl fun _ => rfl

def comb.Program.at
  (self : Shadow.Program) (v : Shadow.Run) : M ℕ := do
  let i ← Shadow.mul v.at self.field.unit
  let i1 ← machine.FIELD_AT
  Shadow.add i1 i
theorem comb.Program.at.sim (self : comb.Program) (v : machine.Run) :
    Sim E w (fastp.comb.Program.at self v) (comb.Program.at (abs self) (abs v)) fun _ => w := by
  unfold fastp.comb.Program.at comb.Program.at; sim

def machine.SET.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  Shadow.add i7 1
def machine.SET : M ℕ := ok 9
unseal M in
theorem machine.SET.sim : Sim E w fastp.machine.SET machine.SET fun _ => w :=
  .use (x := machine.SET.steps) (by unfold fastp.machine.SET machine.SET.steps; sim) rfl fun _ => rfl

def machine.REPEAT.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  Shadow.add i17 1
def machine.REPEAT : M ℕ := ok 19
unseal M in
theorem machine.REPEAT.sim : Sim E w fastp.machine.REPEAT machine.REPEAT fun _ => w :=
  .use (x := machine.REPEAT.steps) (by unfold fastp.machine.REPEAT machine.REPEAT.steps; sim) rfl fun _ => rfl

def comb.PIECE : ℕ := 512

def comb.Program.emit
  (self : Shadow.Program) (code : ℕ) (n : ℕ) (d : ℕ)
  (a : ℕ) (b : ℕ) :
  M Shadow.Program
  := do
  let self1 ←
    if self.live
    then
      do
      let i ← machine.REPEAT
      let i1 ← if code = i
               then ok 128
               else ok 2
      let i2 ← Shadow.sub comb.PIECE i1
      if self.length >= i2
      then Shadow.flush self
      else ok self
    else ok self
  let i ← num n
  let i1 ← Shadow.shlQ i (8 : ℤ)
  let i2 ← num (code ||| i1)
  let i3 ← num d
  let i4 ← Shadow.shlQ i3 (16 : ℤ)
  let i5 ← num (i2 ||| i4)
  let i6 ← num a
  let i7 ← Shadow.shlQ i6 (32 : ℤ)
  let i8 ← num (i5 ||| i7)
  let i9 ← num b
  let i10 ← Shadow.shlQ i9 (48 : ℤ)
  let i11 ← num (i8 ||| i10)
  Shadow.word self1 i11
theorem comb.Program.emit.sim {t₀} {d₀} (self : comb.Program) (code : Std.U64) (n : Std.Usize) (d : Std.Usize) (a : Std.Usize) (b : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.emit self code n d a b) (comb.Program.emit (abs self) (abs code) (abs n) (abs d) (abs a) (abs b)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.emit comb.Program.emit; sim

def comb.Program.set
  (self : Shadow.Program) (d : Shadow.Run) (slot : ℕ) :
  M Shadow.Program
  := do
  let i ← comb.Program.at self d
  let i1 ← Shadow.mul machine.SLOT slot
  let i2 ← machine.SET
  comb.Program.emit self i2 1 i i1 0
theorem comb.Program.set.sim {t₀} {d₀} (self : comb.Program) (d : machine.Run) (slot : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.set self d slot) (comb.Program.set (abs self) (abs d) (abs slot)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.set comb.Program.set; sim

def comb.FIRST : ℕ := 14

def comb.UNITY : M Shadow.Run := Shadow.run 1 1
theorem comb.UNITY.sim  :
    Sim E w (fastp.comb.UNITY ) (comb.UNITY ) fun _ => w := by
  unfold fastp.comb.UNITY comb.UNITY; sim

def machine.ONE.steps : M ℕ := do
  let i ← Shadow.add 8 1
  Shadow.add i 1
def machine.ONE : M ℕ := ok 10
unseal M in
theorem machine.ONE.sim : Sim E w fastp.machine.ONE machine.ONE fun _ => w :=
  .use (x := machine.ONE.steps) (by unfold fastp.machine.ONE machine.ONE.steps; sim) rfl fun _ => rfl

def curve.Program.begin (self : Shadow.Program) : M Shadow.Program := do
  let r ← comb.NOUGHT
  let i ← machine.ZERO
  let self1 ← comb.Program.set { self with top := comb.FIRST } r i
  let r1 ← comb.UNITY
  let i1 ← machine.ONE
  comb.Program.set self1 r1 i1
theorem curve.Program.begin.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.begin self) (curve.Program.begin (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.begin curve.Program.begin; sim

def machine.OFFSET.steps : M ℕ := do
  let i ← Shadow.add 8 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  Shadow.add i3 1
def machine.OFFSET : M ℕ := ok 13
unseal M in
theorem machine.OFFSET.sim : Sim E w fastp.machine.OFFSET machine.OFFSET fun _ => w :=
  .use (x := machine.OFFSET.steps) (by unfold fastp.machine.OFFSET machine.OFFSET.steps; sim) rfl fun _ => rfl

def machine.CONSTANTS.steps : M ℕ := do
  let i ← machine.OFFSET
  let i1 ← Shadow.add i 3
  Shadow.add i1 1
def machine.CONSTANTS : M ℕ := ok 17
unseal M in
theorem machine.CONSTANTS.sim : Sim E w fastp.machine.CONSTANTS machine.CONSTANTS fun _ => w :=
  .use (x := machine.CONSTANTS.steps) (by unfold fastp.machine.CONSTANTS machine.CONSTANTS.steps; sim) rfl fun _ => rfl

def machine.T0.steps : M ℕ := machine.CONSTANTS
def machine.T0 : M ℕ := ok 17
unseal M in
theorem machine.T0.sim : Sim E w fastp.machine.T0 machine.T0 fun _ => w :=
  .use (x := machine.T0.steps) (by unfold fastp.machine.T0 machine.T0.steps; sim) rfl fun _ => rfl

def machine.LOAD.steps : M ℕ := do
  let i ← Shadow.add 0 1
  Shadow.add i 1
def machine.LOAD : M ℕ := ok 2
unseal M in
theorem machine.LOAD.sim : Sim E w fastp.machine.LOAD machine.LOAD fun _ => w :=
  .use (x := machine.LOAD.steps) (by unfold fastp.machine.LOAD machine.LOAD.steps; sim) rfl fun _ => rfl

def machine.CHECK.steps : M ℕ := Shadow.add 0 1
def machine.CHECK : M ℕ := ok 1
unseal M in
theorem machine.CHECK.sim : Sim E w fastp.machine.CHECK machine.CHECK fun _ => w :=
  .use (x := machine.CHECK.steps) (by unfold fastp.machine.CHECK machine.CHECK.steps; sim) rfl fun _ => rfl

def curve.Program.word_op
  (self : Shadow.Program) (code : ℕ) (n : ℕ) (d : ℕ)
  (a : ℕ) (b : ℕ) :
  M Shadow.Program
  := do
  let i ← Shadow.mul machine.SLOT d
  let i1 ← Shadow.mul machine.SLOT a
  let i2 ← Shadow.mul machine.SLOT b
  comb.Program.emit self code n i i1 i2
theorem curve.Program.word_op.sim {t₀} {d₀} (self : comb.Program) (code : Std.U64) (n : Std.Usize) (d : Std.Usize) (a : Std.Usize) (b : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.word_op self code n d a b) (curve.Program.word_op (abs self) (abs code) (abs n) (abs d) (abs a) (abs b)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.word_op curve.Program.word_op; sim

def machine.N : ℕ := 4

def curve.Program.scalar
  (self : Shadow.Program) (slot : ℕ) (input : ℕ) :
  M Shadow.Program
  := do
  let i ← Shadow.divCeil self.field.bits 8
  let i1 ← Shadow.mul machine.SLOT slot
  let i2 ← machine.LOAD
  let self1 ← comb.Program.emit self i2 i i1 input 0
  let i3 ← machine.CHECK
  curve.Program.word_op self1 i3 0 0 slot machine.N
theorem curve.Program.scalar.sim {t₀} {d₀} (self : comb.Program) (slot : Std.Usize) (input : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.scalar self slot input) (curve.Program.scalar (abs self) (abs slot) (abs input)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.scalar curve.Program.scalar; sim

def machine.WMUL.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  Shadow.add i4 1
def machine.WMUL : M ℕ := ok 6
unseal M in
theorem machine.WMUL.sim : Sim E w fastp.machine.WMUL machine.WMUL fun _ => w :=
  .use (x := machine.WMUL.steps) (by unfold fastp.machine.WMUL machine.WMUL.steps; sim) rfl fun _ => rfl

def curve.Program.wmul
  (self : Shadow.Program) (d : ℕ) (a : ℕ) :
  M Shadow.Program
  := do
  let i ← Shadow.divCeil self.field.bits 64
  let i1 ← machine.WMUL
  curve.Program.word_op self i1 i d a machine.N
theorem curve.Program.wmul.sim {t₀} {d₀} (self : comb.Program) (d : Std.Usize) (a : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.wmul self d a) (curve.Program.wmul (abs self) (abs d) (abs a)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.wmul curve.Program.wmul; sim

def machine.HALF : ℕ := 8

def curve.ECDH.steps : M ℕ := Shadow.add 0 1
def curve.ECDH : M ℕ := ok 1
unseal M in
theorem curve.ECDH.sim : Sim E w fastp.curve.ECDH curve.ECDH fun _ => w :=
  .use (x := curve.ECDH.steps) (by unfold fastp.curve.ECDH curve.ECDH.steps; sim) rfl fun _ => rfl

def chains.CHAINS : List (List ℤ) :=
  [
    [
      (1 : ℤ), (6 : ℤ), (1 : ℤ), (1 : ℤ), (5 : ℤ), (5 : ℤ), (0 : ℤ), (0 : ℤ), (25 : ℤ), (0 : ℤ),
      (11 : ℤ), (29 : ℤ), (81 : ℤ), (85 : ℤ)
      ],
    [
      (1 : ℤ), (6 : ℤ), (1 : ℤ), (1 : ℤ), (5 : ℤ), (5 : ℤ), (0 : ℤ), (0 : ℤ), (23 : ℤ), (85 : ℤ),
      (95 : ℤ), (113 : ℤ), (150 : ℤ), (154 : ℤ)
      ],
    [
      (1 : ℤ), (6 : ℤ), (1 : ℤ), (1 : ℤ), (5 : ℤ), (5 : ℤ), (0 : ℤ), (0 : ℤ), (23 : ℤ), (154 : ℤ),
      (164 : ℤ), (179 : ℤ), (216 : ℤ), (220 : ℤ)
      ],
    [
      (1 : ℤ), (6 : ℤ), (4 : ℤ), (4 : ℤ), (2 : ℤ), (2 : ℤ), (0 : ℤ), (0 : ℤ), (26 : ℤ), (220 : ℤ),
      (248 : ℤ), (306 : ℤ), (416 : ℤ), (452 : ℤ)
      ],
    [
      (1 : ℤ), (6 : ℤ), (6 : ℤ), (-18)#i32, (6 : ℤ), (5 : ℤ), (0 : ℤ), (0 : ℤ), (28 : ℤ),
      (452 : ℤ), (496 : ℤ), (528 : ℤ), (597 : ℤ), (620 : ℤ)
      ],
    [
      (2 : ℤ), (5 : ℤ), (1 : ℤ), (1 : ℤ), (9 : ℤ), (9 : ℤ), (0 : ℤ), (0 : ℤ), (39 : ℤ), (620 : ℤ),
      (632 : ℤ), (658 : ℤ), (721 : ℤ), (725 : ℤ)
      ],
    [
      (2 : ℤ), (5 : ℤ), (3 : ℤ), (9 : ℤ), (9 : ℤ), (9 : ℤ), (0 : ℤ), (0 : ℤ), (43 : ℤ), (725 : ℤ),
      (748 : ℤ), (774 : ℤ), (853 : ℤ), (872 : ℤ)
      ],
    [
      (2 : ℤ), (5 : ℤ), (12 : ℤ), (12 : ℤ), (9 : ℤ), (8 : ℤ), (1 : ℤ), (0 : ℤ), (34 : ℤ),
      (872 : ℤ), (953 : ℤ), (984 : ℤ), (1057 : ℤ), (1093 : ℤ)
      ],
    [
      (4 : ℤ), (4 : ℤ), (1 : ℤ), (1 : ℤ), (3 : ℤ), (4 : ℤ), (0 : ℤ), (1 : ℤ), (43 : ℤ), (1093 : ℤ),
      (1104 : ℤ), (1130 : ℤ), (1190 : ℤ), (1239 : ℤ)
      ],
    [
      (4 : ℤ), (4 : ℤ), (4 : ℤ), (4 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (48 : ℤ), (1239 : ℤ),
      (1253 : ℤ), (1253 : ℤ), (1443 : ℤ), (1514 : ℤ)
      ]
    ]

def windows.TABLES : ℕ := 0

def windows.TEETH.steps : M ℕ := Shadow.add 0 1
def windows.TEETH : M ℕ := ok 1
unseal M in
theorem windows.TEETH.sim : Sim E w fastp.windows.TEETH windows.TEETH fun _ => w :=
  .use (x := windows.TEETH.steps) (by unfold fastp.windows.TEETH windows.TEETH.steps; sim) rfl fun _ => rfl

def windows.Windows.new
  (method : ℕ) (bits : ℕ) : M Shadow.Windows := do
  let i ← Shadow.sub method 1
  let chain ← Shadow.index chains.CHAINS i
  let i1 ← Shadow.index chain windows.TABLES
  let tables ← Shadow.nat i1
  let i2 ← windows.TEETH
  let i3 ← Shadow.index chain i2
  let teeth ← Shadow.nat i3
  let i4 ← Shadow.mul tables teeth
  let columns ← Shadow.divCeil bits i4
  let width ← if tables = 2
              then Shadow.mul 2 teeth
              else ok teeth
  if tables = 4
  then
    let teeth1 ← Shadow.mul teeth columns
    ok { chain, tables, teeth, columns, width, gap := teeth1 }
  else ok { chain, tables, teeth, columns, width, gap := teeth }
theorem windows.Windows.new.sim (method : Std.Usize) (bits : Std.Usize) :
    Sim E w (fastp.windows.Windows.new method bits) (windows.Windows.new (abs method) (abs bits)) fun _ => w := by
  unfold fastp.windows.Windows.new windows.Windows.new; sim

def windows.Windows.rows (self : Shadow.Windows) : M ℕ := do
  num (min self.tables 2)
theorem windows.Windows.rows.sim (self : windows.Windows) :
    Sim E w (fastp.windows.Windows.rows self) (windows.Windows.rows (abs self)) fun _ => w := by
  unfold fastp.windows.Windows.rows windows.Windows.rows; sim

def comb.Program.takes_loop.body
   (n : List ℕ)
  (iter : Range ℕ) (self : Shadow.Program)
  (f : ℕ) (v : List Shadow.Run) :
  M (ControlFlow ((Range ℕ) × Shadow.Program ×
    ℕ × (List Shadow.Run)) ((List Shadow.Run) × Shadow.Program ×
    ℕ))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (v, self, f))
  | some i =>
    let i1 ← Shadow.index n i
    let (r, self1, f1) ← Shadow.take self f i1
    let a ← update v i r
    ok (cont (iter1, self1, f1, a))
theorem comb.Program.takes_loop.body.sim {t₀} {d₀} {K : Std.Usize} (n : Std.Array Std.Usize K) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (v : Std.Array machine.Run K) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.takes_loop.body n iter self f v) (comb.Program.takes_loop.body (abs n) (abs iter) (abs self) (abs f) (abs v)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.takes_loop.body comb.Program.takes_loop.body; sim

def comb.Program.takes_loop
   (iter : Range ℕ) (self : Shadow.Program)
  (f : ℕ) (n : List ℕ) (v : List Shadow.Run) :
  M ((List Shadow.Run) × Shadow.Program × ℕ)
  := do
  loop
    (fun (iter1, self1, f1, v1) => comb.Program.takes_loop.body n iter1 self1
      f1 v1)
    (iter.end + 1) (iter, self, f, v)
theorem comb.Program.takes_loop.sim {t₀} {d₀} {K : Std.Usize} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (n : Std.Array Std.Usize K) (v : Std.Array machine.Run K) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.takes_loop iter self f n v) (comb.Program.takes_loop (abs iter) (abs self) (abs f) (abs n) (abs v)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.takes_loop comb.Program.takes_loop; sim

def comb.Program.takes
   (self : Shadow.Program) (f : ℕ)
  (n : List ℕ) :
  M ((List Shadow.Run) × Shadow.Program × ℕ)
  := do
  let r ← Shadow.run 0 0
  let v := List.replicate n.length r
  comb.Program.takes_loop { start := 0, «end» := n.length } self f n v
theorem comb.Program.takes.sim {t₀} {d₀} {K : Std.Usize} (self : comb.Program) (f : comb.Frame) (n : Std.Array Std.Usize K) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.takes self f n) (comb.Program.takes (abs self) (abs f) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.takes comb.Program.takes; sim

def comb.POINTS : ℕ := 16

def machine.WORK.steps : M ℕ := do
  let i ← machine.CONSTANTS
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  Shadow.add i3 1
def machine.WORK : M ℕ := ok 21
unseal M in
theorem machine.WORK.sim : Sim E w fastp.machine.WORK machine.WORK fun _ => w :=
  .use (x := machine.WORK.steps) (by unfold fastp.machine.WORK machine.WORK.steps; sim) rfl fun _ => rfl

def machine.T1.steps : M ℕ := do
  let i ← machine.CONSTANTS
  Shadow.add i 1
def machine.T1 : M ℕ := ok 18
unseal M in
theorem machine.T1.sim : Sim E w fastp.machine.T1 machine.T1 fun _ => w :=
  .use (x := machine.T1.steps) (by unfold fastp.machine.T1 machine.T1.steps; sim) rfl fun _ => rfl

def machine.WADD.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  Shadow.add i2 1
def machine.WADD : M ℕ := ok 4
unseal M in
theorem machine.WADD.sim : Sim E w fastp.machine.WADD machine.WADD fun _ => w :=
  .use (x := machine.WADD.steps) (by unfold fastp.machine.WADD machine.WADD.steps; sim) rfl fun _ => rfl

def machine.DIGITS.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  Shadow.add i6 1
def machine.DIGITS : M ℕ := ok 8
unseal M in
theorem machine.DIGITS.sim : Sim E w fastp.machine.DIGITS machine.DIGITS fun _ => w :=
  .use (x := machine.DIGITS.steps) (by unfold fastp.machine.DIGITS machine.DIGITS.steps; sim) rfl fun _ => rfl

def windows.Program.entries_loop0.body
  (i : ℕ) (i1 : ℕ) (i2 : ℕ) (j : ℕ)
  (k : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i3 =>
    let i4 ← Shadow.div i3 k
    let i5 ← Shadow.mul i2 i4
    let i6 ← Shadow.rem i3 k
    let i7 ← Shadow.add j i6
    let i8 ← Shadow.mul i1 i7
    let place ← Shadow.add i5 i8
    let i9 ← Shadow.mul 4 j
    let i10 ← Shadow.add i9 i3
    let i11 ← machine.WORK
    let i12 ← Shadow.mul machine.SLOT i11
    let i13 ← Shadow.div place 64
    let i14 ← Shadow.add i12 i13
    let i15 ← Shadow.rem place 64
    let i16 ← Shadow.add i15 i
    let i17 ← Shadow.sub i16 1
    let i18 ← Shadow.shlI i17 (8 : ℤ)
    let i19 ← num (i15 ||| i18)
    let i20 ← machine.DIGITS
    let self1 ← comb.Program.emit self i20 1 i10 i14 i19
    ok (cont (iter1, self1))
theorem windows.Program.entries_loop0.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (j : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.entries_loop0.body i i1 i2 j k iter self) (windows.Program.entries_loop0.body (abs i) (abs i1) (abs i2) (abs j) (abs k) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.entries_loop0.body windows.Program.entries_loop0.body; sim

def windows.Program.entries_loop0
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (i1 : ℕ) (i2 : ℕ) (j : ℕ) (k : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.entries_loop0.body i i1 i2 j k iter1
      self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.entries_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (j : Std.Usize) (k : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.entries_loop0 iter self i i1 i2 j k) (windows.Program.entries_loop0 (abs iter) (abs self) (abs i) (abs i1) (abs i2) (abs j) (abs k)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.entries_loop0 windows.Program.entries_loop0; sim

def comb.Run.elem
  (self : Shadow.Run) (i : ℕ) : M Shadow.Run := do
  let i1 ← Shadow.add self.at i
  Shadow.run i1 1
theorem comb.Run.elem.sim (self : machine.Run) (i : Std.Usize) :
    Sim E w (fastp.comb.Run.elem self i) (comb.Run.elem (abs self) (abs i)) fun _ => w := by
  unfold fastp.comb.Run.elem comb.Run.elem; sim

def machine.SCAN.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  Shadow.add i16 1
def machine.SCAN : M ℕ := ok 18
unseal M in
theorem machine.SCAN.sim : Sim E w fastp.machine.SCAN machine.SCAN fun _ => w :=
  .use (x := machine.SCAN.steps) (by unfold fastp.machine.SCAN machine.SCAN.steps; sim) rfl fun _ => rfl

def windows.Program.entries_loop1.body
  (i : ℕ) (i1 : ℕ) (ns : Shadow.Run) (j : ℕ)
  (k : ℕ) (size : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some m =>
    let i2 ← Shadow.mul m k
    let r ← comb.Run.elem { «at» := i, n := i1 } i2
    let i3 ← comb.Program.at self r
    let r1 ← comb.Run.elem ns i2
    let i4 ← comb.Program.at self r1
    let i5 ← Shadow.mul 4 j
    let i6 ← Shadow.add i5 i2
    let i7 ← machine.SCAN
    let self1 ← comb.Program.emit self i7 k i3 i4 i6
    let i8 ← Shadow.mul m size
    let i9 ← Shadow.mul i8 self1.field.entry
    let i10 ← num i9
    let i11 ← num size
    let i12 ← Shadow.shlQ i11 (32 : ℤ)
    let i13 ← num (i10 ||| i12)
    let self2 ← Shadow.word self1 i13
    ok (cont (iter1, self2))
theorem windows.Program.entries_loop1.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (ns : machine.Run) (j : Std.Usize) (k : Std.Usize) (size : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.entries_loop1.body i i1 ns j k size iter self) (windows.Program.entries_loop1.body (abs i) (abs i1) (abs ns) (abs j) (abs k) (abs size) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.entries_loop1.body windows.Program.entries_loop1.body; sim

def windows.Program.entries_loop1
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (i1 : ℕ) (ns : Shadow.Run) (j : ℕ) (k : ℕ)
  (size : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.entries_loop1.body i i1 ns j k size
      iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.entries_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (i1 : Std.Usize) (ns : machine.Run) (j : Std.Usize) (k : Std.Usize) (size : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.entries_loop1 iter self i i1 ns j k size) (windows.Program.entries_loop1 (abs iter) (abs self) (abs i) (abs i1) (abs ns) (abs j) (abs k) (abs size)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.entries_loop1 windows.Program.entries_loop1; sim

def windows.Program.entries
  (self : Shadow.Program) (w : Shadow.Windows) (xs : Shadow.Run)
  (ns : Shadow.Run) (j : ℕ) (k : ℕ) :
  M Shadow.Program
  := do
  let size ← Shadow.div 32 w.tables
  let self1 ←
    windows.Program.entries_loop0 { start := 0, «end» := xs.n } self
      w.teeth w.width w.gap j k
  let i ← Shadow.rem xs.n 4
  let self2 ←
    if i > 0
    then
      do
      let i1 ← Shadow.sub 4 i
      let i2 ← machine.ONE
      let i3 ← Shadow.mul machine.SLOT i2
      let i4 ← machine.DIGITS
      comb.Program.emit self1 i4 i1 xs.n i3 0
    else ok self1
  windows.Program.entries_loop1 { start := 0, «end» := w.tables } self2
    xs.at xs.n ns j k size
theorem windows.Program.entries.sim {t₀} {d₀} (self : comb.Program) (w : windows.Windows) (xs : machine.Run) (ns : machine.Run) (j : Std.Usize) (k : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.entries self w xs ns j k) (windows.Program.entries (abs self) (abs w) (abs xs) (abs ns) (abs j) (abs k)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.entries windows.Program.entries; sim

def comb.Run.slice
  (self : Shadow.Run) («from» : ℕ) («to» : ℕ) :
  M Shadow.Run
  := do
  let i ← Shadow.add self.at «from»
  let i1 ← Shadow.sub «to» «from»
  Shadow.run i i1
theorem comb.Run.slice.sim (self : machine.Run) («from» : Std.Usize) («to» : Std.Usize) :
    Sim E w (fastp.comb.Run.slice self «from» «to») (comb.Run.slice (abs self) (abs «from») (abs «to»)) fun _ => w := by
  unfold fastp.comb.Run.slice comb.Run.slice; sim

def comb.NONE : M Shadow.Run := Shadow.run 0 0
theorem comb.NONE.sim  :
    Sim E w (fastp.comb.NONE ) (comb.NONE ) fun _ => w := by
  unfold fastp.comb.NONE comb.NONE; sim

def machine.CHORDBY.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  let i18 ← Shadow.add i17 1
  let i19 ← Shadow.add i18 1
  let i20 ← Shadow.add i19 1
  let i21 ← Shadow.add i20 1
  let i22 ← Shadow.add i21 1
  Shadow.add i22 1
def machine.CHORDBY : M ℕ := ok 24
unseal M in
theorem machine.CHORDBY.sim : Sim E w fastp.machine.CHORDBY machine.CHORDBY fun _ => w :=
  .use (x := machine.CHORDBY.steps) (by unfold fastp.machine.CHORDBY machine.CHORDBY.steps; sim) rfl fun _ => rfl

def machine.PLUS.steps : M ℕ := do
  let i ← machine.CHORDBY
  Shadow.add i 4
def machine.PLUS : M ℕ := ok 28
unseal M in
theorem machine.PLUS.sim : Sim E w fastp.machine.PLUS machine.PLUS fun _ => w :=
  .use (x := machine.PLUS.steps) (by unfold fastp.machine.PLUS machine.PLUS.steps; sim) rfl fun _ => rfl

def field.Field.knows (self : Shadow.Field) (code : ℕ) : M Bool := do
  if code <= self.last
  then let i ← machine.PLUS
       ok (self.last < i)
  else ok false
theorem field.Field.knows.sim (self : field.Field) (code : Std.U64) :
    Sim E w (fastp.field.Field.knows self code) (field.Field.knows (abs self) (abs code)) fun _ => w := by
  unfold fastp.field.Field.knows field.Field.knows; sim

def comb.Program.has_chord (self : Shadow.Program) : M Bool := do
  let i ← machine.CHORDBY
  field.Field.knows self.field i
theorem comb.Program.has_chord.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.has_chord self) (comb.Program.has_chord (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.has_chord comb.Program.has_chord; sim

def machine.LESS.steps : M ℕ := do
  let i ← machine.CHORDBY
  let i1 ← Shadow.add i 4
  let i2 ← Shadow.add i1 1
  Shadow.add i2 1
def machine.LESS : M ℕ := ok 30
unseal M in
theorem machine.LESS.sim : Sim E w fastp.machine.LESS machine.LESS fun _ => w :=
  .use (x := machine.LESS.steps) (by unfold fastp.machine.LESS machine.LESS.steps; sim) rfl fun _ => rfl

def machine.ADD.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  Shadow.add i12 1
def machine.ADD : M ℕ := ok 14
unseal M in
theorem machine.ADD.sim : Sim E w fastp.machine.ADD machine.ADD fun _ => w :=
  .use (x := machine.ADD.steps) (by unfold fastp.machine.ADD machine.ADD.steps; sim) rfl fun _ => rfl

def comb.Program.linear
  (self : Shadow.Program) (code : ℕ) (d : Shadow.Run) (a : Shadow.Run)
  (b : Shadow.Run) :
  M Shadow.Program
  := do
  let i ← machine.PLUS
  let (self1, code1) ←
    if code >= i
    then
      do
      let i1 ←
        if code > self.field.last
        then
          do
          let i2 ← num (Bool.toNat (code > i))
          let i3 ← machine.ADD
          Shadow.add i3 i2
        else ok code
      ok (self, i1)
    else ok (self, code)
  if d.n > 0
  then
    let i1 ← comb.Program.at self1 d
    let i2 ← comb.Program.at self1 a
    let i3 ← comb.Program.at self1 b
    comb.Program.emit self1 code1 d.n i1 i2 i3
  else ok self1
theorem comb.Program.linear.sim {t₀} {d₀} (self : comb.Program) (code : Std.U64) (d : machine.Run) (a : machine.Run) (b : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.linear self code d a b) (comb.Program.linear (abs self) (abs code) (abs d) (abs a) (abs b)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.linear comb.Program.linear; sim

def machine.MULBY.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  Shadow.add i10 1
def machine.MULBY : M ℕ := ok 12
unseal M in
theorem machine.MULBY.sim : Sim E w fastp.machine.MULBY machine.MULBY fun _ => w :=
  .use (x := machine.MULBY.steps) (by unfold fastp.machine.MULBY machine.MULBY.steps; sim) rfl fun _ => rfl

def machine.MUL.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  Shadow.add i9 1
def machine.MUL : M ℕ := ok 11
unseal M in
theorem machine.MUL.sim : Sim E w fastp.machine.MUL machine.MUL fun _ => w :=
  .use (x := machine.MUL.steps) (by unfold fastp.machine.MUL machine.MUL.steps; sim) rfl fun _ => rfl

def comb.Program.mul_loop.body
  (i : ℕ) (i1 : ℕ) (a : Shadow.Run) (i2 : ℕ)
  (i3 : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i4 ← Shadow.mul j i3
    let i5 ← Shadow.add i4 i3
    let r ← comb.Run.slice { «at» := i, n := i1 } i4 i5
    let r1 ← comb.Run.slice a i4 i5
    let i6 ← machine.MUL
    let self1 ← comb.Program.linear self i6 r r1 { «at» := i2, n := i3 }
    ok (cont (iter1, self1))
theorem comb.Program.mul_loop.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (a : machine.Run) (i2 : Std.Usize) (i3 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.mul_loop.body i i1 a i2 i3 iter self) (comb.Program.mul_loop.body (abs i) (abs i1) (abs a) (abs i2) (abs i3) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.mul_loop.body comb.Program.mul_loop.body; sim

def comb.Program.mul_loop
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (i1 : ℕ) (a : Shadow.Run) (i2 : ℕ) (i3 : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.mul_loop.body i i1 a i2 i3 iter1 self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.mul_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (i1 : Std.Usize) (a : machine.Run) (i2 : Std.Usize) (i3 : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.mul_loop iter self i i1 a i2 i3) (comb.Program.mul_loop (abs iter) (abs self) (abs i) (abs i1) (abs a) (abs i2) (abs i3)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.mul_loop comb.Program.mul_loop; sim

def comb.Program.mul
  (self : Shadow.Program) (d : Shadow.Run) (a : Shadow.Run) (b : Shadow.Run) :
  M Shadow.Program
  := do
  if b.n = 1
  then let i ← machine.MULBY
       comb.Program.linear self i d a b
  else
    let i ← Shadow.div d.n b.n
    comb.Program.mul_loop { start := 0, «end» := i } self d.at 
      d.n a b.at b.n
theorem comb.Program.mul.sim {t₀} {d₀} (self : comb.Program) (d : machine.Run) (a : machine.Run) (b : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.mul self d a b) (comb.Program.mul (abs self) (abs d) (abs a) (abs b)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.mul comb.Program.mul; sim

def comb.Program.add
  (self : Shadow.Program) (d : Shadow.Run) (a : Shadow.Run) (b : Shadow.Run) :
  M Shadow.Program
  := do
  let i ← machine.ADD
  comb.Program.linear self i d a b
theorem comb.Program.add.sim {t₀} {d₀} (self : comb.Program) (d : machine.Run) (a : machine.Run) (b : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.add self d a b) (comb.Program.add (abs self) (abs d) (abs a) (abs b)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.add comb.Program.add; sim

def machine.FILL.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  Shadow.add i15 1
def machine.FILL : M ℕ := ok 17
unseal M in
theorem machine.FILL.sim : Sim E w fastp.machine.FILL machine.FILL fun _ => w :=
  .use (x := machine.FILL.steps) (by unfold fastp.machine.FILL machine.FILL.steps; sim) rfl fun _ => rfl

def machine.MOV.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  Shadow.add i14 1
def machine.MOV : M ℕ := ok 16
unseal M in
theorem machine.MOV.sim : Sim E w fastp.machine.MOV machine.MOV fun _ => w :=
  .use (x := machine.MOV.steps) (by unfold fastp.machine.MOV machine.MOV.steps; sim) rfl fun _ => rfl

def comb.Program.mov_loop.body
  (i : ℕ) (i1 : ℕ) (i2 : ℕ) (i3 : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i4 ← Shadow.mul j i3
    let r ← comb.Run.elem { «at» := i, n := i1 } i4
    let i5 ← comb.Program.at self r
    let i6 ← comb.Program.at self { «at» := i2, n := i3 }
    let i7 ← machine.MOV
    let self1 ← comb.Program.emit self i7 i3 i5 i6 0
    ok (cont (iter1, self1))
theorem comb.Program.mov_loop.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.mov_loop.body i i1 i2 i3 iter self) (comb.Program.mov_loop.body (abs i) (abs i1) (abs i2) (abs i3) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.mov_loop.body comb.Program.mov_loop.body; sim

def comb.Program.mov_loop
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (i1 : ℕ) (i2 : ℕ) (i3 : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.mov_loop.body i i1 i2 i3 iter1 self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.mov_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.mov_loop iter self i i1 i2 i3) (comb.Program.mov_loop (abs iter) (abs self) (abs i) (abs i1) (abs i2) (abs i3)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.mov_loop comb.Program.mov_loop; sim

def comb.Program.mov
  (self : Shadow.Program) (d : Shadow.Run) (a : Shadow.Run) :
  M Shadow.Program
  := do
  if d.n = 0
  then ok self
  else
    if a.n = 1
    then
      let i ← comb.Program.at self d
      let i1 ← comb.Program.at self a
      let i2 ← machine.FILL
      comb.Program.emit self i2 d.n i i1 0
    else
      let i ← Shadow.div d.n a.n
      comb.Program.mov_loop { start := 0, «end» := i } self d.at 
        d.n a.at a.n
theorem comb.Program.mov.sim {t₀} {d₀} (self : comb.Program) (d : machine.Run) (a : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.mov self d a) (comb.Program.mov (abs self) (abs d) (abs a)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.mov comb.Program.mov; sim

def formulas.Program.cofactors.body (again : Program → ℕ → Run → Run → Run → M Program)
  (self : Shadow.Program) (f : ℕ) (l : Shadow.Run) (q : Shadow.Run)
  (h : Shadow.Run) :
  M Shadow.Program
  := do
  let i ← Shadow.mul 2 q.n
  let i1 ← Shadow.div h.n i
  let k ← Shadow.mul i1 q.n
  let rest ← Shadow.sub h.n k
  let lo ← comb.Run.slice h 0 k
  let hi ← comb.Run.slice h rest h.n
  if h.n = i
  then
    let self1 ← comb.Program.mul self q lo hi
    let r ← comb.Run.slice l 0 k
    let self2 ← comb.Program.mov self1 r hi
    let r1 ← comb.Run.slice l k h.n
    comb.Program.mov self2 r1 lo
  else
    let a := List.replicate 2 rest
    let (a1, self1, f1) ← comb.Program.takes self f a
    let pairs ← Shadow.index a1 0
    let others ← Shadow.index a1 1
    let r ← comb.Run.slice pairs 0 k
    let self2 ← comb.Program.mul self1 r lo hi
    let r1 ← comb.Run.slice pairs k rest
    let r2 ← comb.Run.slice h k rest
    let self3 ← comb.Program.mov self2 r1 r2
    let self4 ← again self3 f1 others q pairs
    let r3 ← comb.Run.slice l 0 k
    let r4 ← comb.Run.slice others 0 k
    let self5 ← comb.Program.mul self4 r3 r4 hi
    let r5 ← comb.Run.slice l k rest
    let r6 ← comb.Run.slice others k rest
    let self6 ← comb.Program.mov self5 r5 r6
    let r7 ← comb.Run.slice l rest h.n
    comb.Program.mul self6 r7 r4 lo
def formulas.Program.cofactors.upTo : ℕ → Program → ℕ → Run → Run → Run → M Program
  | 0 => fun _ _ _ _ _ => fail
  | k + 1 => formulas.Program.cofactors.body (formulas.Program.cofactors.upTo k)
theorem formulas.Program.cofactors.upTo.sim {t₀ d₀} (k : ℕ) : ∀ (self : comb.Program) (f : comb.Frame) (l : machine.Run) (q : machine.Run) (h : machine.Run), Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.cofactors self f l q h) (formulas.Program.cofactors.upTo k (abs self) (abs f) (abs l) (abs q) (abs h)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  induction k with
  | zero => exact fun _ _ _ _ _ => .fail
  | succ k ih => intro self f l q h; unfold fastp.formulas.Program.cofactors formulas.Program.cofactors.upTo formulas.Program.cofactors.body; sim
def formulas.Program.cofactors (self : Program) (f : ℕ) (l q h : Run) : M Program := formulas.Program.cofactors.upTo h.n self f l q h
theorem formulas.Program.cofactors.sim {t₀ d₀} (self : comb.Program) (f : comb.Frame) (l : machine.Run) (q : machine.Run) (h : machine.Run) : Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.cofactors self f l q h) (formulas.Program.cofactors (abs self) (abs f) (abs l) (abs q) (abs h)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := formulas.Program.cofactors.upTo.sim _ _ _ _ _ _

def machine.SQR.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  Shadow.add i11 1
def machine.SQR : M ℕ := ok 13
unseal M in
theorem machine.SQR.sim : Sim E w fastp.machine.SQR machine.SQR fun _ => w :=
  .use (x := machine.SQR.steps) (by unfold fastp.machine.SQR machine.SQR.steps; sim) rfl fun _ => rfl

def comb.Program.sqr
  (self : Shadow.Program) (d : Shadow.Run) (a : Shadow.Run) :
  M Shadow.Program
  := do
  let i ← machine.SQR
  comb.Program.linear self i d a a
theorem comb.Program.sqr.sim {t₀} {d₀} (self : comb.Program) (d : machine.Run) (a : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.sqr self d a) (comb.Program.sqr (abs self) (abs d) (abs a)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.sqr comb.Program.sqr; sim

def machine.MINUS.steps : M ℕ := do
  let i ← machine.CHORDBY
  let i1 ← Shadow.add i 4
  Shadow.add i1 1
def machine.MINUS : M ℕ := ok 29
unseal M in
theorem machine.MINUS.sim : Sim E w fastp.machine.MINUS machine.MINUS fun _ => w :=
  .use (x := machine.MINUS.steps) (by unfold fastp.machine.MINUS machine.MINUS.steps; sim) rfl fun _ => rfl

def machine.CHORD.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  let i18 ← Shadow.add i17 1
  let i19 ← Shadow.add i18 1
  let i20 ← Shadow.add i19 1
  let i21 ← Shadow.add i20 1
  Shadow.add i21 1
def machine.CHORD : M ℕ := ok 23
unseal M in
theorem machine.CHORD.sim : Sim E w fastp.machine.CHORD machine.CHORD fun _ => w :=
  .use (x := machine.CHORD.steps) (by unfold fastp.machine.CHORD machine.CHORD.steps; sim) rfl fun _ => rfl

def comb.Program.chord_loop.body
  (m : Shadow.Run) (i : ℕ) (i1 : ℕ) (c : Shadow.Run)
  (i2 : ℕ) (i3 : ℕ) (n1 : Shadow.Run) (x2 : Shadow.Run)
  (n2 : Shadow.Run) (code : ℕ) (n : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i4 ← Shadow.mul j n
    let r ← comb.Run.elem { «at» := i2, n := i3 } i4
    let i5 ← comb.Program.at self r
    let r1 ← comb.Run.elem m i4
    let i6 ← comb.Program.at self r1
    let i7 ← comb.Program.at self { «at» := i, n := i1 }
    let self1 ← comb.Program.emit self code n i5 i6 i7
    let r2 ← comb.Run.elem n1 i4
    let i8 ← comb.Program.at self1 r2
    let i9 ← num i8
    let r3 ← comb.Run.elem x2 i4
    let i10 ← comb.Program.at self1 r3
    let i11 ← num i10
    let i12 ← Shadow.shlQ i11 (16 : ℤ)
    let low ← num (i9 ||| i12)
    let r4 ← comb.Run.elem n2 i4
    let i13 ← comb.Program.at self1 r4
    let i14 ← num i13
    let i15 ← Shadow.shlQ i14 (32 : ℤ)
    let i16 ← num (low ||| i15)
    let i17 ← comb.Program.at self1 c
    let i18 ← num i17
    let i19 ← Shadow.shlQ i18 (48 : ℤ)
    let i20 ← num (i16 ||| i19)
    let self2 ← Shadow.word self1 i20
    ok (cont (iter1, self2))
theorem comb.Program.chord_loop.body.sim {t₀} {d₀} (m : machine.Run) (i : Std.Usize) (i1 : Std.Usize) (c : machine.Run) (i2 : Std.Usize) (i3 : Std.Usize) (n1 : machine.Run) (x2 : machine.Run) (n2 : machine.Run) (code : Std.U64) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.chord_loop.body m i i1 c i2 i3 n1 x2 n2 code n iter self) (comb.Program.chord_loop.body (abs m) (abs i) (abs i1) (abs c) (abs i2) (abs i3) (abs n1) (abs x2) (abs n2) (abs code) (abs n) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.chord_loop.body comb.Program.chord_loop.body; sim

def comb.Program.chord_loop
  (iter : Range ℕ) (self : Shadow.Program)
  (m : Shadow.Run) (i : ℕ) (i1 : ℕ) (c : Shadow.Run)
  (i2 : ℕ) (i3 : ℕ) (n1 : Shadow.Run) (x2 : Shadow.Run)
  (n2 : Shadow.Run) (code : ℕ) (n : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.chord_loop.body m i i1 c i2 i3 n1 x2 n2
      code n iter1 self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.chord_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (m : machine.Run) (i : Std.Usize) (i1 : Std.Usize) (c : machine.Run) (i2 : Std.Usize) (i3 : Std.Usize) (n1 : machine.Run) (x2 : machine.Run) (n2 : machine.Run) (code : Std.U64) (n : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.chord_loop iter self m i i1 c i2 i3 n1 x2 n2 code n) (comb.Program.chord_loop (abs iter) (abs self) (abs m) (abs i) (abs i1) (abs c) (abs i2) (abs i3) (abs n1) (abs x2) (abs n2) (abs code) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.chord_loop comb.Program.chord_loop; sim

def comb.Program.chord
  (self : Shadow.Program) (a : List Shadow.Run) (m : Shadow.Run)
  (w : Shadow.Run) (c : Shadow.Run) :
  M Shadow.Program
  := do
  let x1 ← Shadow.index a 0
  let n1 ← Shadow.index a 1
  let x2 ← Shadow.index a 2
  let n2 ← Shadow.index a 3
  let (x11, code, n) ←
    if w.n > 1
    then do
         let i ← machine.CHORD
         ok (x1, i, w.n)
    else do
         let i ← machine.CHORDBY
         ok (x1, i, x1.n)
  let i ← Shadow.div x11.n n
  comb.Program.chord_loop { start := 0, «end» := i } self m w.at 
    w.n c x11.at x11.n n1 x2 n2 code n
theorem comb.Program.chord.sim {t₀} {d₀} (self : comb.Program) (a : Std.Array machine.Run 4#usize) (m : machine.Run) (w : machine.Run) (c : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.chord self a m w c) (comb.Program.chord (abs self) (abs a) (abs m) (abs w) (abs c)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.chord comb.Program.chord; sim

def machine.SUB.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  Shadow.add i13 1
def machine.SUB : M ℕ := ok 15
unseal M in
theorem machine.SUB.sim : Sim E w fastp.machine.SUB machine.SUB fun _ => w :=
  .use (x := machine.SUB.steps) (by unfold fastp.machine.SUB machine.SUB.steps; sim) rfl fun _ => rfl

def comb.Program.sub
  (self : Shadow.Program) (d : Shadow.Run) (a : Shadow.Run) (b : Shadow.Run) :
  M Shadow.Program
  := do
  let i ← machine.SUB
  comb.Program.linear self i d a b
theorem comb.Program.sub.sim {t₀} {d₀} (self : comb.Program) (d : machine.Run) (a : machine.Run) (b : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.sub self d a b) (comb.Program.sub (abs self) (abs d) (abs a) (abs b)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.sub comb.Program.sub; sim

def formulas.Program.chords_loop.body
  (i : ℕ) (i1 : ℕ) (w : ℕ) (k : ℕ)
  (s : Shadow.Run) (mW : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some half =>
    let «from» ← Shadow.mul half k
    let «to» ← Shadow.add «from» k
    let r ← comb.Run.slice { «at» := i1, n := w } «from» «to»
    let r1 ← comb.Run.slice mW «from» «to»
    let self1 ← comb.Program.sub self r r1 s
    let self2 ← comb.Program.linear self1 i r1 r s
    ok (cont (iter1, self2))
theorem formulas.Program.chords_loop.body.sim {t₀} {d₀} (i : Std.U64) (i1 : Std.Usize) (w : Std.Usize) (k : Std.Usize) (s : machine.Run) (mW : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.chords_loop.body i i1 w k s mW iter self) (formulas.Program.chords_loop.body (abs i) (abs i1) (abs w) (abs k) (abs s) (abs mW) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.chords_loop.body formulas.Program.chords_loop.body; sim

def formulas.Program.chords_loop
  (i : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (i1 : ℕ) (w : ℕ) (k : ℕ) (s : Shadow.Run)
  (mW : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => formulas.Program.chords_loop.body i i1 w k s mW
      iter1 self1)
    (iter.end + 1) (iter, self)
theorem formulas.Program.chords_loop.sim {t₀} {d₀} (i : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i1 : Std.Usize) (w : Std.Usize) (k : Std.Usize) (s : machine.Run) (mW : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.chords_loop i iter self i1 w k s mW) (formulas.Program.chords_loop (abs i) (abs iter) (abs self) (abs i1) (abs w) (abs k) (abs s) (abs mW)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.chords_loop formulas.Program.chords_loop; sim

def formulas.Program.chords
  (self : Shadow.Program) (f : ℕ) (a : List Shadow.Run)
  (a1 : List Shadow.Run) (g : ℕ) (above : Shadow.Run)
  (z : Shadow.Run) :
  M (Shadow.Run × Shadow.Program)
  := do
  let x1 ← Shadow.index a 0
  let n1 ← Shadow.index a 1
  let x2 ← Shadow.index a 2
  let n2 ← Shadow.index a 3
  let zx ← Shadow.index a1 0
  let zn ← Shadow.index a1 1
  let b ← comb.Program.has_chord self
  let fused ←
    if b
    then
      if x1.n = x2.n
      then
        do
        let i ← Shadow.rem x2.n 4
        if i = 0
        then
          if g = 1
          then ok true
          else let i1 ← Shadow.rem g 4
               ok (i1 = 0)
        else ok false
      else ok false
    else ok false
  let i ← Shadow.add x1.n g
  let i1 ← Shadow.add x2.n g
  let i2 ← Shadow.add i1 zx.n
  if fused
  then
    let (a2, self1, f1) ←
      comb.Program.takes self f ([ i, i2, 0 ])
    let mD ← Shadow.index a2 0
    let sQZ ← Shadow.index a2 1
    let rZ ← Shadow.index a2 2
    let m ← comb.Run.slice mD 0 x1.n
    let d ← comb.Run.slice mD x1.n i
    let s ← comb.Run.slice sQZ 0 x2.n
    let q ← comb.Run.slice sQZ x2.n i1
    let r ← Shadow.run rZ.at x1.n
    let h ← comb.Run.slice m 0 x2.n
    let r1 ← comb.Run.slice x1 0 x2.n
    let i3 ← machine.LESS
    let self2 ← comb.Program.linear self1 i3 h r1 x2
    let (self3, f2) ←
      if above.n > 0
      then
        do
        let self4 ← comb.Program.mul self2 above above h
        let self5 ← comb.Program.add self4 above above above
        let r2 ← comb.Run.elem z 1
        let self6 ← formulas.Program.cofactors self5 f1 s r2 above
        let self7 ← comb.Program.mul self6 q h s
        let r3 ← comb.Run.elem z 0
        let self8 ← comb.Program.sqr self7 r3 r2
        let self9 ← comb.Program.mul self8 r2 r2 r3
        ok (self9, f1)
      else
        do
        let p ←
          if x2.n > g
          then formulas.Program.cofactors self2 f1 s q h
          else comb.Program.mov self2 q h
        ok (p, f1)
    let self4 ← comb.Program.add self3 d q q
    let sum ←
      if above.n > 0
      then machine.PLUS
      else if x2.n > g
           then machine.PLUS
           else machine.ADD
    let i4 ← Shadow.add sum 1
    let r2 ← comb.Run.slice n1 0 x2.n
    let self5 ← comb.Program.linear self4 i4 h n2 r2
    let self6 ←
      if x1.n > x2.n
      then
        do
        let r3 ← comb.Run.slice r x2.n x1.n
        let i5 ← machine.MINUS
        let self7 ← comb.Program.linear self5 i5 r3 r2 n2
        let r4 ← comb.Run.slice m x2.n x1.n
        let r5 ← comb.NOUGHT
        let self8 ← comb.Program.mov self7 r4 r5
        let r6 ← comb.Run.slice r 0 x2.n
        comb.Program.linear self8 i4 r4 r4 r6
      else ok self5
    let self7 ←
      if above.n > 0
      then comb.Program.mul self6 m m s
      else if x2.n > g
           then comb.Program.mul self6 m m s
           else ok self6
    let (W, self8, _) ← Shadow.take self7 f2 g
    let self9 ← comb.Program.sqr self8 W d
    let self10 ← comb.Program.mul self9 q q W
    let self11 ← comb.Program.mul self10 zx zx W
    let self12 ← comb.Program.add self11 zn zn zn
    let self13 ← comb.Program.mul self12 zn zn q
    let self14 ←
      comb.Program.chord self13 ([ x1, n1, x2, n2 ]) m W q
    ok (d, self14)
  else
    let i3 ← Shadow.add x1.n zx.n
    let (a2, self1, f1) ←
      comb.Program.takes self f ([ i, i2, i3 ])
    let mD ← Shadow.index a2 0
    let sQZ ← Shadow.index a2 1
    let rZ ← Shadow.index a2 2
    let m ← comb.Run.slice mD 0 x1.n
    let d ← comb.Run.slice mD x1.n i
    let s ← comb.Run.slice sQZ 0 x2.n
    let q ← comb.Run.slice sQZ x2.n i1
    let r ← Shadow.run rZ.at x1.n
    let h ← comb.Run.slice m 0 x2.n
    let r1 ← comb.Run.slice x1 0 x2.n
    let i4 ← machine.LESS
    let self2 ← comb.Program.linear self1 i4 h r1 x2
    let (self3, f2) ←
      if above.n > 0
      then
        do
        let self4 ← comb.Program.mul self2 above above h
        let self5 ← comb.Program.add self4 above above above
        let r2 ← comb.Run.elem z 1
        let self6 ← formulas.Program.cofactors self5 f1 s r2 above
        let self7 ← comb.Program.mul self6 q h s
        let r3 ← comb.Run.elem z 0
        let self8 ← comb.Program.sqr self7 r3 r2
        let self9 ← comb.Program.mul self8 r2 r2 r3
        ok (self9, f1)
      else
        do
        let p ←
          if x2.n > g
          then formulas.Program.cofactors self2 f1 s q h
          else comb.Program.mov self2 q h
        ok (p, f1)
    let self4 ← comb.Program.add self3 d q q
    let sum ←
      if above.n > 0
      then machine.PLUS
      else if x2.n > g
           then machine.PLUS
           else machine.ADD
    let i5 ← Shadow.add sum 1
    let r2 ← comb.Run.slice n1 0 x2.n
    let self5 ← comb.Program.linear self4 i5 h n2 r2
    let r3 ← comb.Run.slice r 0 x2.n
    let self6 ← comb.Program.linear self5 sum r3 r2 n2
    let self7 ←
      if x1.n > x2.n
      then
        do
        let r4 ← comb.Run.slice r x2.n x1.n
        let i6 ← machine.MINUS
        let self8 ← comb.Program.linear self6 i6 r4 r2 n2
        let r5 ← comb.Run.slice m x2.n x1.n
        let r6 ← comb.NOUGHT
        let self9 ← comb.Program.mov self8 r5 r6
        comb.Program.linear self9 i5 r5 r5 r3
      else ok self6
    let self8 ←
      if above.n > 0
      then comb.Program.mul self7 m m s
      else if x2.n > g
           then comb.Program.mul self7 m m s
           else ok self7
    let i6 ← machine.PLUS
    let self9 ← comb.Program.linear self8 i6 s r1 x2
    let i7 ← Shadow.add i1 zx.n
    let r4 ← comb.Run.slice sQZ i1 i7
    let self10 ← comb.Program.mov self9 r4 zx
    let r5 ← comb.Run.slice rZ x1.n i3
    let self11 ← comb.Program.add self10 r5 zn zn
    let (mW, self12, _) ← Shadow.take self11 f2 i
    let self13 ← comb.Program.sqr self12 mW mD
    let r6 ← comb.Run.slice mW x1.n i
    let self14 ← comb.Program.mul self13 sQZ sQZ r6
    let self15 ← comb.Program.mul self14 rZ rZ q
    let i8 ← Shadow.div x1.n x2.n
    let self16 ←
      formulas.Program.chords_loop i4 { start := 0, «end» := i8 } self15
        x1.at x1.n x2.n s mW
    let r7 ← comb.Run.slice mW 0 x1.n
    let self17 ← comb.Program.linear self16 i6 r7 r7 x1
    let self18 ← comb.Program.mul self17 m r7 m
    let self19 ← comb.Program.sub self18 n1 m r
    let i9 ← Shadow.add x2.n g
    let i10 ← Shadow.add i9 zx.n
    let r8 ← comb.Run.slice sQZ i9 i10
    let self20 ← comb.Program.mov self19 zx r8
    let i11 ← Shadow.add x1.n zx.n
    let r9 ← comb.Run.slice rZ x1.n i11
    let self21 ← comb.Program.mov self20 zn r9
    ok (d, self21)
theorem formulas.Program.chords.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (a : Std.Array machine.Run 4#usize) (a1 : Std.Array machine.Run 2#usize) (g : Std.Usize) (above : machine.Run) (z : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.chords self f a a1 g above z) (formulas.Program.chords (abs self) (abs f) (abs a) (abs a1) (abs g) (abs above) (abs z)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.chords formulas.Program.chords; sim

def formulas.Program.level
  (self : Shadow.Program) (f : ℕ) (pairs : List Shadow.Run)
  (further : List Shadow.Run) (g : ℕ) :
  M (Shadow.Run × Shadow.Program)
  := do
  let r ← comb.NONE
  formulas.Program.chords self f pairs further g r r
theorem formulas.Program.level.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (pairs : Std.Array machine.Run 4#usize) (further : Std.Array machine.Run 2#usize) (g : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.level self f pairs further g) (formulas.Program.level (abs self) (abs f) (abs pairs) (abs further) (abs g)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.level formulas.Program.level; sim

def windows.Program.window_points_loop0_loop0.body
  (w : Shadow.Windows) (xs : Shadow.Run) (ns : Shadow.Run) (j : ℕ)
  (k : ℕ) (x : Shadow.Run) (n : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Shadow.mul i w.columns
    let i2 ← Shadow.add i1 j
    let i3 ← Shadow.add i1 j
    let i4 ← Shadow.add i3 k
    let r ← comb.Run.slice xs i2 i4
    let i5 ← Shadow.mul i k
    let i6 ← Shadow.add i5 k
    let r1 ← comb.Run.slice x i5 i6
    let self1 ← comb.Program.mov self r r1
    let i7 ← Shadow.add i1 j
    let i8 ← Shadow.add i1 j
    let i9 ← Shadow.add i8 k
    let r2 ← comb.Run.slice ns i7 i9
    let i10 ← Shadow.add i5 k
    let r3 ← comb.Run.slice n i5 i10
    let self2 ← comb.Program.mov self1 r2 r3
    ok (cont (iter1, self2))
theorem windows.Program.window_points_loop0_loop0.body.sim {t₀} {d₀} (w : windows.Windows) (xs : machine.Run) (ns : machine.Run) (j : Std.Usize) (k : Std.Usize) (x : machine.Run) (n : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points_loop0_loop0.body w xs ns j k x n iter self) (windows.Program.window_points_loop0_loop0.body (abs w) (abs xs) (abs ns) (abs j) (abs k) (abs x) (abs n) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points_loop0_loop0.body windows.Program.window_points_loop0_loop0.body; sim

def windows.Program.window_points_loop0_loop0
  (w : Shadow.Windows) (iter : Range ℕ)
  (self : Shadow.Program) (xs : Shadow.Run) (ns : Shadow.Run) (j : ℕ)
  (k : ℕ) (x : Shadow.Run) (n : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_points_loop0_loop0.body w xs
      ns j k x n iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_points_loop0_loop0.sim {t₀} {d₀} (w : windows.Windows) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (xs : machine.Run) (ns : machine.Run) (j : Std.Usize) (k : Std.Usize) (x : machine.Run) (n : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points_loop0_loop0 w iter self xs ns j k x n) (windows.Program.window_points_loop0_loop0 (abs w) (abs iter) (abs self) (abs xs) (abs ns) (abs j) (abs k) (abs x) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points_loop0_loop0 windows.Program.window_points_loop0_loop0; sim

def windows.Program.window_points_loop0.body
  (w : Shadow.Windows) (a : List ℤ) (i : ℕ)
  (i1 : ℕ) (c : ℕ) (i2 : ℕ) (i3 : ℕ)
  (f : ℕ) (xs : Shadow.Run) (ns : Shadow.Run) (above : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some half =>
    let i4 ← Shadow.div w.columns 2
    let j ← Shadow.mul half i4
    let k ← if half = 0
            then ok i4
            else Shadow.sub w.columns i4
    let i5 ← Shadow.mul 4 k
    let a1 := List.replicate 2 i5
    let (a2, self1, f1) ← comb.Program.takes self f a1
    let x ← Shadow.index a2 0
    let n ← Shadow.index a2 1
    let self2 ←
      windows.Program.entries self1
        {
          chain := a,
          tables := i,
          teeth := i1,
          columns := c,
          width := i2,
          gap := i3
        } x n j k
    let i6 ← Shadow.mul 2 k
    let r ← comb.Run.slice x 0 i6
    let r1 ← comb.Run.slice n 0 i6
    let r2 ← comb.Run.slice x i6 i5
    let r3 ← comb.Run.slice n i6 i5
    let r4 ← comb.NONE
    let a3 := List.replicate 2 r4
    let («by», self3) ←
      formulas.Program.level self2 f1 ([ r, r1, r2, r3 ]) a3
        k
    let i7 ← Shadow.add j k
    let r5 ← comb.Run.slice above j i7
    let self4 ← comb.Program.mov self3 r5 «by»
    let self5 ←
      windows.Program.window_points_loop0_loop0 w
        { start := 0, «end» := 2 } self4 xs ns j k x n
    ok (cont (iter1, self5))
theorem windows.Program.window_points_loop0.body.sim {t₀} {d₀} (w : windows.Windows) (a : Std.Array Std.I32 14#usize) (i : Std.Usize) (i1 : Std.Usize) (c : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (f : comb.Frame) (xs : machine.Run) (ns : machine.Run) (above : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points_loop0.body w a i i1 c i2 i3 f xs ns above iter self) (windows.Program.window_points_loop0.body (abs w) (abs a) (abs i) (abs i1) (abs c) (abs i2) (abs i3) (abs f) (abs xs) (abs ns) (abs above) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points_loop0.body windows.Program.window_points_loop0.body; sim

def windows.Program.window_points_loop0
  (w : Shadow.Windows) (iter : Range ℕ)
  (self : Shadow.Program) (a : List ℤ) (i : ℕ)
  (i1 : ℕ) (c : ℕ) (i2 : ℕ) (i3 : ℕ)
  (f : ℕ) (xs : Shadow.Run) (ns : Shadow.Run) (above : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_points_loop0.body w a i i1 c
      i2 i3 f xs ns above iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_points_loop0.sim {t₀} {d₀} (w : windows.Windows) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (a : Std.Array Std.I32 14#usize) (i : Std.Usize) (i1 : Std.Usize) (c : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (f : comb.Frame) (xs : machine.Run) (ns : machine.Run) (above : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points_loop0 w iter self a i i1 c i2 i3 f xs ns above) (windows.Program.window_points_loop0 (abs w) (abs iter) (abs self) (abs a) (abs i) (abs i1) (abs c) (abs i2) (abs i3) (abs f) (abs xs) (abs ns) (abs above)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points_loop0 windows.Program.window_points_loop0; sim

def windows.Program.window_points_loop1_loop0.body
  (w : Shadow.Windows) (xs : Shadow.Run) (ns : Shadow.Run) (j : ℕ)
  (k : ℕ) (x : Shadow.Run) (n : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Shadow.mul i w.columns
    let i2 ← Shadow.add i1 j
    let i3 ← Shadow.add i1 j
    let i4 ← Shadow.add i3 k
    let r ← comb.Run.slice xs i2 i4
    let i5 ← Shadow.mul i k
    let i6 ← Shadow.add i5 k
    let r1 ← comb.Run.slice x i5 i6
    let self1 ← comb.Program.mov self r r1
    let i7 ← Shadow.add i1 j
    let i8 ← Shadow.add i1 j
    let i9 ← Shadow.add i8 k
    let r2 ← comb.Run.slice ns i7 i9
    let i10 ← Shadow.add i5 k
    let r3 ← comb.Run.slice n i5 i10
    let self2 ← comb.Program.mov self1 r2 r3
    ok (cont (iter1, self2))
theorem windows.Program.window_points_loop1_loop0.body.sim {t₀} {d₀} (w : windows.Windows) (xs : machine.Run) (ns : machine.Run) (j : Std.Usize) (k : Std.Usize) (x : machine.Run) (n : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points_loop1_loop0.body w xs ns j k x n iter self) (windows.Program.window_points_loop1_loop0.body (abs w) (abs xs) (abs ns) (abs j) (abs k) (abs x) (abs n) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points_loop1_loop0.body windows.Program.window_points_loop1_loop0.body; sim

def windows.Program.window_points_loop1_loop0
  (w : Shadow.Windows) (iter : Range ℕ)
  (self : Shadow.Program) (xs : Shadow.Run) (ns : Shadow.Run) (j : ℕ)
  (k : ℕ) (x : Shadow.Run) (n : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_points_loop1_loop0.body w xs
      ns j k x n iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_points_loop1_loop0.sim {t₀} {d₀} (w : windows.Windows) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (xs : machine.Run) (ns : machine.Run) (j : Std.Usize) (k : Std.Usize) (x : machine.Run) (n : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points_loop1_loop0 w iter self xs ns j k x n) (windows.Program.window_points_loop1_loop0 (abs w) (abs iter) (abs self) (abs xs) (abs ns) (abs j) (abs k) (abs x) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points_loop1_loop0 windows.Program.window_points_loop1_loop0; sim

def windows.Program.window_points_loop1.body
  (w : Shadow.Windows) (a : List ℤ) (i : ℕ)
  (i1 : ℕ) (c : ℕ) (i2 : ℕ) (i3 : ℕ)
  (f : ℕ) (xs : Shadow.Run) (ns : Shadow.Run) (above : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some half =>
    let i4 ← Shadow.div w.columns 2
    let j ← Shadow.mul half i4
    let k ← if half = 0
            then ok i4
            else Shadow.sub w.columns i4
    let i5 ← Shadow.mul 4 k
    let a1 := List.replicate 2 i5
    let (a2, self1, f1) ← comb.Program.takes self f a1
    let x ← Shadow.index a2 0
    let n ← Shadow.index a2 1
    let self2 ←
      windows.Program.entries self1
        {
          chain := a,
          tables := i,
          teeth := i1,
          columns := c,
          width := i2,
          gap := i3
        } x n j k
    let i6 ← Shadow.mul 2 k
    let r ← comb.Run.slice x 0 i6
    let r1 ← comb.Run.slice n 0 i6
    let r2 ← comb.Run.slice x i6 i5
    let r3 ← comb.Run.slice n i6 i5
    let r4 ← comb.NONE
    let a3 := List.replicate 2 r4
    let («by», self3) ←
      formulas.Program.level self2 f1 ([ r, r1, r2, r3 ]) a3
        k
    let i7 ← Shadow.add j k
    let r5 ← comb.Run.slice above j i7
    let self4 ← comb.Program.mov self3 r5 «by»
    let self5 ←
      windows.Program.window_points_loop1_loop0 w
        { start := 0, «end» := 2 } self4 xs ns j k x n
    ok (cont (iter1, self5))
theorem windows.Program.window_points_loop1.body.sim {t₀} {d₀} (w : windows.Windows) (a : Std.Array Std.I32 14#usize) (i : Std.Usize) (i1 : Std.Usize) (c : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (f : comb.Frame) (xs : machine.Run) (ns : machine.Run) (above : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points_loop1.body w a i i1 c i2 i3 f xs ns above iter self) (windows.Program.window_points_loop1.body (abs w) (abs a) (abs i) (abs i1) (abs c) (abs i2) (abs i3) (abs f) (abs xs) (abs ns) (abs above) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points_loop1.body windows.Program.window_points_loop1.body; sim

def windows.Program.window_points_loop1
  (w : Shadow.Windows) (iter : Range ℕ)
  (self : Shadow.Program) (a : List ℤ) (i : ℕ)
  (i1 : ℕ) (c : ℕ) (i2 : ℕ) (i3 : ℕ)
  (f : ℕ) (xs : Shadow.Run) (ns : Shadow.Run) (above : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_points_loop1.body w a i i1 c
      i2 i3 f xs ns above iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_points_loop1.sim {t₀} {d₀} (w : windows.Windows) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (a : Std.Array Std.I32 14#usize) (i : Std.Usize) (i1 : Std.Usize) (c : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (f : comb.Frame) (xs : machine.Run) (ns : machine.Run) (above : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points_loop1 w iter self a i i1 c i2 i3 f xs ns above) (windows.Program.window_points_loop1 (abs w) (abs iter) (abs self) (abs a) (abs i) (abs i1) (abs c) (abs i2) (abs i3) (abs f) (abs xs) (abs ns) (abs above)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points_loop1 windows.Program.window_points_loop1; sim

def windows.Program.window_points
  (self : Shadow.Program) (w : Shadow.Windows) : M Shadow.Program := do
  let i ← windows.Windows.rows w
  let i1 ← Shadow.mul i w.columns
  let i2 ← Shadow.mul i w.columns
  if w.tables = 4
  then
    let (a, self1, f) ←
      comb.Program.takes self comb.POINTS
        ([ i1, i2, w.columns ])
    let xs ← Shadow.index a 0
    let ns ← Shadow.index a 1
    let above ← Shadow.index a 2
    let i3 ← machine.WORK
    let i4 ← Shadow.mul machine.SLOT i3
    let i5 ← machine.T0
    let i6 ← Shadow.mul machine.SLOT i5
    let i7 ← machine.T1
    let i8 ← Shadow.mul machine.SLOT i7
    let i9 ← machine.WADD
    let self2 ← comb.Program.emit self1 i9 0 i4 i6 i8
    if w.tables < 4
    then windows.Program.entries self2 w xs ns 0 w.columns
    else
      windows.Program.window_points_loop0 w
        { start := 0, «end» := 2 } self2 w.chain w.tables 
        w.teeth w.columns w.width w.gap f xs ns above
  else
    let (a, self1, f) ←
      comb.Program.takes self comb.POINTS
        ([ i1, i2, 0 ])
    let xs ← Shadow.index a 0
    let ns ← Shadow.index a 1
    let above ← Shadow.index a 2
    let i3 ← machine.WORK
    let i4 ← Shadow.mul machine.SLOT i3
    let i5 ← machine.T0
    let i6 ← Shadow.mul machine.SLOT i5
    let i7 ← machine.T1
    let i8 ← Shadow.mul machine.SLOT i7
    let i9 ← machine.WADD
    let self2 ← comb.Program.emit self1 i9 0 i4 i6 i8
    if w.tables < 4
    then windows.Program.entries self2 w xs ns 0 w.columns
    else
      windows.Program.window_points_loop1 w
        { start := 0, «end» := 2 } self2 w.chain w.tables 
        w.teeth w.columns w.width w.gap f xs ns above
theorem windows.Program.window_points.sim {t₀} {d₀} (self : comb.Program) (w : windows.Windows) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_points self w) (windows.Program.window_points (abs self) (abs w)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_points windows.Program.window_points; sim

def windows.PARTS.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  Shadow.add i4 1
def windows.PARTS : M ℕ := ok 6
unseal M in
theorem windows.PARTS.sim : Sim E w fastp.windows.PARTS windows.PARTS fun _ => w :=
  .use (x := windows.PARTS.steps) (by unfold fastp.windows.PARTS windows.PARTS.steps; sim) rfl fun _ => rfl

def comb.RESULT : M Shadow.Run := Shadow.run 2 4
theorem comb.RESULT.sim  :
    Sim E w (fastp.comb.RESULT ) (comb.RESULT ) fun _ => w := by
  unfold fastp.comb.RESULT comb.RESULT; sim

def windows.Program.window_sum_loop0.body
  (w : Shadow.Windows) (top : ℕ) (xs : Shadow.Run) (ns : Shadow.Run)
  (x : Shadow.Run) (n : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← comb.Run.elem x i
    let i1 ← Shadow.mul i w.columns
    let i2 ← Shadow.add top i1
    let r1 ← comb.Run.elem xs i2
    let self1 ← comb.Program.mov self r r1
    let r2 ← comb.Run.elem n i
    let i3 ← Shadow.add top i1
    let r3 ← comb.Run.elem ns i3
    let self2 ← comb.Program.mov self1 r2 r3
    ok (cont (iter1, self2))
theorem windows.Program.window_sum_loop0.body.sim {t₀} {d₀} (w : windows.Windows) (top : Std.Usize) (xs : machine.Run) (ns : machine.Run) (x : machine.Run) (n : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_sum_loop0.body w top xs ns x n iter self) (windows.Program.window_sum_loop0.body (abs w) (abs top) (abs xs) (abs ns) (abs x) (abs n) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_sum_loop0.body windows.Program.window_sum_loop0.body; sim

def windows.Program.window_sum_loop0
  (w : Shadow.Windows) (iter : Range ℕ)
  (self : Shadow.Program) (top : ℕ) (xs : Shadow.Run) (ns : Shadow.Run)
  (x : Shadow.Run) (n : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_sum_loop0.body w top xs ns x
      n iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_sum_loop0.sim {t₀} {d₀} (w : windows.Windows) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (top : Std.Usize) (xs : machine.Run) (ns : machine.Run) (x : machine.Run) (n : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_sum_loop0 w iter self top xs ns x n) (windows.Program.window_sum_loop0 (abs w) (abs iter) (abs self) (abs top) (abs xs) (abs ns) (abs x) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_sum_loop0 windows.Program.window_sum_loop0; sim

def comb.SCALE : M Shadow.Run := Shadow.run 10 2
theorem comb.SCALE.sim  :
    Sim E w (fastp.comb.SCALE ) (comb.SCALE ) fun _ => w := by
  unfold fastp.comb.SCALE comb.SCALE; sim

def formulas.Program.last_level
  (self : Shadow.Program) (f : ℕ) (pairs : List Shadow.Run)
  (above : Shadow.Run) (z : Shadow.Run) :
  M Shadow.Program
  := do
  let r ← comb.NONE
  let a := List.replicate 2 r
  let (_, self1) ← formulas.Program.chords self f pairs a above.n above z
  ok self1
theorem formulas.Program.last_level.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (pairs : Std.Array machine.Run 4#usize) (above : machine.Run) (z : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.last_level self f pairs above z) (formulas.Program.last_level (abs self) (abs f) (abs pairs) (abs above) (abs z)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.last_level formulas.Program.last_level; sim

def windows.FACTOR_X.steps : M ℕ := do
  let i ← Shadow.add 0 1
  Shadow.add i 1
def windows.FACTOR_X : M ℕ := ok 2
unseal M in
theorem windows.FACTOR_X.sim : Sim E w fastp.windows.FACTOR_X windows.FACTOR_X fun _ => w :=
  .use (x := windows.FACTOR_X.steps) (by unfold fastp.windows.FACTOR_X windows.FACTOR_X.steps; sim) rfl fun _ => rfl

def windows.Program.times_loop.body
  (i : ℕ) (i1 : ℕ) (was : Shadow.Run) (zeros : Shadow.Run)
  (size : ℕ) (top : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i2 =>
    let self1 ←
      comb.Program.add self { «at» := i, n := i1 } { «at» := i, n := i1 }
        { «at» := i, n := i1 }
    let i3 ← Shadow.sub top 1
    let i4 ← Shadow.sub i3 i2
    let i5 ← Shadow.shr size i4
    let i6 ← num (i5 &&& 1)
    let self2 ←
      if i6 = 1
      then
        comb.Program.add self1 { «at» := i, n := i1 } { «at» := i, n := i1 }
          was
      else ok self1
    let self3 ←
      comb.Program.sub self2 { «at» := i, n := i1 } { «at» := i, n := i1 }
        zeros
    ok (cont (iter1, self3))
theorem windows.Program.times_loop.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (was : machine.Run) (zeros : machine.Run) (size : Std.U32) (top : Std.U32) (iter : core.ops.range.Range Std.U32) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.times_loop.body i i1 was zeros size top iter self) (windows.Program.times_loop.body (abs i) (abs i1) (abs was) (abs zeros) (abs size) (abs top) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.times_loop.body windows.Program.times_loop.body; sim

def windows.Program.times_loop
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (i1 : ℕ) (was : Shadow.Run) (zeros : Shadow.Run) (size : ℕ)
  (top : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.times_loop.body i i1 was zeros size
      top iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.times_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.U32) (self : comb.Program) (i : Std.Usize) (i1 : Std.Usize) (was : machine.Run) (zeros : machine.Run) (size : Std.U32) (top : Std.U32) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.times_loop iter self i i1 was zeros size top) (windows.Program.times_loop (abs iter) (abs self) (abs i) (abs i1) (abs was) (abs zeros) (abs size) (abs top)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.times_loop windows.Program.times_loop; sim

def windows.Program.times
  (self : Shadow.Program) (f : ℕ) (v : Shadow.Run) (k : ℤ) :
  M Shadow.Program
  := do
  let a := List.replicate 2 v.n
  let (a1, self1, _) ← comb.Program.takes self f a
  let size ← Shadow.size k
  let was ← Shadow.index a1 0
  let zeros ← Shadow.index a1 1
  if k = (1 : ℤ)
  then ok self1
  else
    let top ← Shadow.log size
    let self2 ← comb.Program.mov self1 was v
    let r ← comb.NOUGHT
    let self3 ← comb.Program.mov self2 zeros r
    let self4 ←
      windows.Program.times_loop { start := 0, «end» := top } self3 
        v.at v.n was zeros size top
    if k < (0 : ℤ)
    then comb.Program.sub self4 v zeros v
    else ok self4
theorem windows.Program.times.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (v : machine.Run) (k : Std.I32) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.times self f v k) (windows.Program.times (abs self) (abs f) (abs v) (abs k)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.times windows.Program.times; sim

def windows.FACTOR_N.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  Shadow.add i1 1
def windows.FACTOR_N : M ℕ := ok 3
unseal M in
theorem windows.FACTOR_N.sim : Sim E w fastp.windows.FACTOR_N windows.FACTOR_N fun _ => w :=
  .use (x := windows.FACTOR_N.steps) (by unfold fastp.windows.FACTOR_N windows.FACTOR_N.steps; sim) rfl fun _ => rfl

def windows.ROOM.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  Shadow.add i6 1
def windows.ROOM : M ℕ := ok 8
unseal M in
theorem windows.ROOM.sim : Sim E w fastp.windows.ROOM windows.ROOM fun _ => w :=
  .use (x := windows.ROOM.steps) (by unfold fastp.windows.ROOM windows.ROOM.steps; sim) rfl fun _ => rfl

def windows.GIVEN : ℕ := 6

def windows.AT.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  Shadow.add i7 1
def windows.AT : M ℕ := ok 9
unseal M in
theorem windows.AT.sim : Sim E w fastp.windows.AT windows.AT fun _ => w :=
  .use (x := windows.AT.steps) (by unfold fastp.windows.AT windows.AT.steps; sim) rfl fun _ => rfl

def windows.ZERO_AT : ℕ := 254

def windows.Program.play_loop.body
  (room : Shadow.Run) («from» : ℕ) (length : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let a ← Shadow.steps
    let i1 ← Shadow.rem i length
    let i2 ← Shadow.add «from» i1
    let p ← Shadow.index a i2
    let (code, _) := p
    let (_, s) := p
    let a1 ←
      ok s
    let n ← Shadow.index a1 0
    let d ← Shadow.index a1 1
    let a2 ← Shadow.index a1 2
    let b ← Shadow.index a1 3
    let a3 ←
      if a2 >= windows.ZERO_AT
      then do
           let i3 ← Shadow.sub a2 windows.ZERO_AT
           Shadow.run i3 1
      else comb.Run.elem room a2
    let b1 ←
      if b >= windows.ZERO_AT
      then do
           let i3 ← Shadow.sub b windows.ZERO_AT
           Shadow.run i3 1
      else comb.Run.elem room b
    let i3 ← machine.FILL
    if code = i3
    then
      let r ← comb.Run.elem room d
      let self1 ← comb.Program.mov self r a3
      ok (cont (iter1, self1))
    else
      let i4 ← Shadow.add d n
      let r ← comb.Run.slice room d i4
      let self1 ← comb.Program.linear self code r a3 b1
      ok (cont (iter1, self1))
theorem windows.Program.play_loop.body.sim {t₀} {d₀} (room : machine.Run) («from» : Std.Usize) (length : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.play_loop.body room «from» length iter self) (windows.Program.play_loop.body (abs room) (abs «from») (abs length) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.play_loop.body windows.Program.play_loop.body; sim

def windows.Program.play_loop
  (iter : Range ℕ) (self : Shadow.Program)
  (room : Shadow.Run) («from» : ℕ) (length : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.play_loop.body room «from» length
      iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.play_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (room : machine.Run) («from» : Std.Usize) (length : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.play_loop iter self room «from» length) (windows.Program.play_loop (abs iter) (abs self) (abs room) (abs «from») (abs length)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.play_loop windows.Program.play_loop; sim

def windows.Program.play
  (self : Shadow.Program) (room : Shadow.Run) (w : Shadow.Windows)
  (part : ℕ) (times : ℕ) :
  M Shadow.Program
  := do
  let i ← windows.AT
  let i1 ← Shadow.add i part
  let «from» ← Shadow.number w i1
  let i2 ← Shadow.add i part
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.number w i3
  let i5 ← Shadow.add i part
  let i6 ← Shadow.number w i5
  let length ← Shadow.sub i4 i6
  let i7 ← Shadow.mul times length
  windows.Program.play_loop { start := 0, «end» := i7 } self room «from»
    length
theorem windows.Program.play.sim {t₀} {d₀} (self : comb.Program) (room : machine.Run) (w : windows.Windows) (part : Std.Usize) (times : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.play self room w part times) (windows.Program.play (abs self) (abs room) (abs w) (abs part) (abs times)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.play windows.Program.play; sim

def windows.ENTER : ℕ := 0

def windows.TURNS.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  Shadow.add i2 1
def windows.TURNS : M ℕ := ok 4
unseal M in
theorem windows.TURNS.sim : Sim E w fastp.windows.TURNS windows.TURNS fun _ => w :=
  .use (x := windows.TURNS.steps) (by unfold fastp.windows.TURNS windows.TURNS.steps; sim) rfl fun _ => rfl

def windows.DOUBLE.steps : M ℕ := Shadow.add 0 1
def windows.DOUBLE : M ℕ := ok 1
unseal M in
theorem windows.DOUBLE.sim : Sim E w fastp.windows.DOUBLE windows.DOUBLE fun _ => w :=
  .use (x := windows.DOUBLE.steps) (by unfold fastp.windows.DOUBLE windows.DOUBLE.steps; sim) rfl fun _ => rfl

def windows.SEAM.steps : M ℕ := do
  let i ← Shadow.add 0 1
  Shadow.add i 1
def windows.SEAM : M ℕ := ok 2
unseal M in
theorem windows.SEAM.sim : Sim E w fastp.windows.SEAM windows.SEAM fun _ => w :=
  .use (x := windows.SEAM.steps) (by unfold fastp.windows.SEAM windows.SEAM.steps; sim) rfl fun _ => rfl

def machine.NEXT.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  let i18 ← Shadow.add i17 1
  Shadow.add i18 1
def machine.NEXT : M ℕ := ok 20
unseal M in
theorem machine.NEXT.sim : Sim E w fastp.machine.NEXT machine.NEXT fun _ => w :=
  .use (x := machine.NEXT.steps) (by unfold fastp.machine.NEXT machine.NEXT.steps; sim) rfl fun _ => rfl

def windows.Program.window_sum_loop1.body
  (w : Shadow.Windows) (top : ℕ) (xs : Shadow.Run) (ns : Shadow.Run)
  (x : Shadow.Run) (n : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← comb.Run.elem x i
    let i1 ← Shadow.mul i w.columns
    let i2 ← Shadow.add top i1
    let r1 ← comb.Run.elem xs i2
    let self1 ← comb.Program.mov self r r1
    let r2 ← comb.Run.elem n i
    let i3 ← Shadow.add top i1
    let r3 ← comb.Run.elem ns i3
    let self2 ← comb.Program.mov self1 r2 r3
    ok (cont (iter1, self2))
theorem windows.Program.window_sum_loop1.body.sim {t₀} {d₀} (w : windows.Windows) (top : Std.Usize) (xs : machine.Run) (ns : machine.Run) (x : machine.Run) (n : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_sum_loop1.body w top xs ns x n iter self) (windows.Program.window_sum_loop1.body (abs w) (abs top) (abs xs) (abs ns) (abs x) (abs n) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_sum_loop1.body windows.Program.window_sum_loop1.body; sim

def windows.Program.window_sum_loop1
  (w : Shadow.Windows) (iter : Range ℕ)
  (self : Shadow.Program) (top : ℕ) (xs : Shadow.Run) (ns : Shadow.Run)
  (x : Shadow.Run) (n : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_sum_loop1.body w top xs ns x
      n iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_sum_loop1.sim {t₀} {d₀} (w : windows.Windows) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (top : Std.Usize) (xs : machine.Run) (ns : machine.Run) (x : machine.Run) (n : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_sum_loop1 w iter self top xs ns x n) (windows.Program.window_sum_loop1 (abs w) (abs iter) (abs self) (abs top) (abs xs) (abs ns) (abs x) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_sum_loop1 windows.Program.window_sum_loop1; sim

def windows.Program.window_sum
  (self : Shadow.Program) (w : Shadow.Windows) : M Shadow.Program := do
  let i ← windows.PARTS
  let parts ← Shadow.number w i
  let r ← comb.RESULT
  let z ← comb.Run.slice r 2 4
  let i1 ← windows.Windows.rows w
  let all ← Shadow.mul i1 w.columns
  let top ← Shadow.sub w.columns 1
  if w.tables = 4
  then
    let (a, self1, f) ←
      comb.Program.takes self comb.POINTS
        ([ all, all, w.columns, 3, 3 ])
    let xs ← Shadow.index a 0
    let ns ← Shadow.index a 1
    let above ← Shadow.index a 2
    let x ← Shadow.index a 3
    let n ← Shadow.index a 4
    if w.tables = 2
    then
      let k ← Shadow.sub w.columns parts
      let i2 ← Shadow.mul 2 parts
      let self2 ←
        windows.Program.window_sum_loop0 w { start := 0, «end» := i2 }
          self1 top xs ns x n
      let r1 ← comb.Run.elem x 2
      let r2 ← comb.SCALE
      let r3 ← comb.Run.elem r2 0
      let self3 ← comb.Program.mov self2 r1 r3
      let r4 ← comb.Run.elem n 2
      let r5 ← comb.Run.elem r2 1
      let self4 ← comb.Program.mov self3 r4 r5
      let r6 ← comb.Run.slice xs 0 k
      let r7 ← comb.Run.slice ns 0 k
      let i3 ← Shadow.add w.columns k
      let r8 ← comb.Run.slice xs w.columns i3
      let r9 ← comb.Run.slice ns w.columns i3
      let i4 ← Shadow.mul 2 parts
      let i5 ← Shadow.sub 2 i4
      let r10 ← comb.Run.slice x i5 3
      let i6 ← Shadow.sub 2 i4
      let r11 ← comb.Run.slice n i6 3
      let (_, self5) ←
        formulas.Program.level self4 f ([ r6, r7, r8, r9 ])
          ([ r10, r11 ]) 1
      let self6 ←
        if parts > 0
        then
          do
          let r12 ← comb.Run.elem xs top
          let r13 ← comb.Run.elem x 0
          let self7 ← comb.Program.mov self5 r12 r13
          let r14 ← comb.Run.elem ns top
          let r15 ← comb.Run.elem n 0
          comb.Program.mov self7 r14 r15
        else ok self5
      let r12 ← comb.Run.elem r2 0
      let self7 ← comb.Program.mov self6 r12 r1
      let self8 ←
        if w.tables = 4
        then
          do
          let r13 ← comb.Run.slice xs 0 w.columns
          let r14 ← comb.Run.slice ns 0 w.columns
          let r15 ← comb.Run.slice xs w.columns all
          let r16 ← comb.Run.slice ns w.columns all
          let self9 ←
            formulas.Program.last_level self7 f
              ([ r13, r14, r15, r16 ]) above z
          let r17 ← comb.Run.elem r2 0
          let r18 ← comb.Run.elem r2 0
          let r19 ← comb.Run.elem z 0
          comb.Program.mul self9 r17 r18 r19
        else ok self7
      let r13 ← comb.Run.slice xs 1 w.columns
      let i7 ← windows.FACTOR_X
      let i8 ← Shadow.index w.chain i7
      let self9 ← windows.Program.times self8 f r13 i8
      let r14 ← comb.Run.slice ns 1 w.columns
      let i9 ← windows.FACTOR_N
      let i10 ← Shadow.index w.chain i9
      let self10 ← windows.Program.times self9 f r14 i10
      let i11 ← windows.ROOM
      let i12 ← Shadow.number w i11
      let (room, self11, _) ← Shadow.take self10 f i12
      let i13 ← Shadow.add windows.GIVEN 5
      let given ← comb.Run.slice room windows.GIVEN i13
      let r15 ← comb.Run.elem given 0
      let r16 ← comb.Run.elem xs top
      let self12 ← comb.Program.mov self11 r15 r16
      let r17 ← comb.Run.elem given 1
      let r18 ← comb.Run.elem ns top
      let self13 ← comb.Program.mov self12 r17 r18
      let self14 ←
        if parts > 0
        then
          do
          let r19 ← comb.Run.elem given 2
          let r20 ← comb.Run.elem x 1
          let self15 ← comb.Program.mov self13 r19 r20
          let r21 ← comb.Run.elem given 3
          let r22 ← comb.Run.elem n 1
          comb.Program.mov self15 r21 r22
        else ok self13
      let r19 ← comb.Run.elem given 4
      let r20 ← comb.Run.elem r2 0
      let self15 ← comb.Program.mov self14 r19 r20
      let self16 ← windows.Program.play self15 room w windows.ENTER 1
      let i14 ← Shadow.sub w.columns 2
      let i15 ← machine.REPEAT
      let self17 ← comb.Program.emit self16 i15 i14 0 0 0
      let i16 ← windows.TURNS
      let i17 ← Shadow.number w i16
      let i18 ← windows.DOUBLE
      let self18 ← windows.Program.play self17 room w i18 i17
      let i19 ← comb.Program.at self18 r15
      let r21 ← comb.Run.elem xs 1
      let i20 ← comb.Program.at self18 r21
      let i21 ← machine.FILL
      let self19 ←
        comb.Program.emit self18 i21 1 i19 i20 self18.field.unit
      let i22 ← comb.Program.at self19 r17
      let r22 ← comb.Run.elem ns 1
      let i23 ← comb.Program.at self19 r22
      let self20 ←
        comb.Program.emit self19 i21 1 i22 i23 self19.field.unit
      let i24 ← windows.SEAM
      let self21 ← windows.Program.play self20 room w i24 1
      let i25 ← machine.NEXT
      comb.Program.emit self21 i25 0 0 0 0
    else
      let self2 ←
        if w.tables = 4
        then
          do
          let r1 ← comb.Run.slice xs 0 w.columns
          let r2 ← comb.Run.slice ns 0 w.columns
          let r3 ← comb.Run.slice xs w.columns all
          let r4 ← comb.Run.slice ns w.columns all
          let self3 ←
            formulas.Program.last_level self1 f
              ([ r1, r2, r3, r4 ]) above z
          let r5 ← comb.SCALE
          let r6 ← comb.Run.elem r5 0
          let r7 ← comb.Run.elem r5 0
          let r8 ← comb.Run.elem z 0
          comb.Program.mul self3 r6 r7 r8
        else ok self1
      let r1 ← comb.Run.slice xs 1 w.columns
      let i2 ← windows.FACTOR_X
      let i3 ← Shadow.index w.chain i2
      let self3 ← windows.Program.times self2 f r1 i3
      let r2 ← comb.Run.slice ns 1 w.columns
      let i4 ← windows.FACTOR_N
      let i5 ← Shadow.index w.chain i4
      let self4 ← windows.Program.times self3 f r2 i5
      let i6 ← windows.ROOM
      let i7 ← Shadow.number w i6
      let (room, self5, _) ← Shadow.take self4 f i7
      let i8 ← Shadow.add windows.GIVEN 5
      let given ← comb.Run.slice room windows.GIVEN i8
      let r3 ← comb.Run.elem given 0
      let r4 ← comb.Run.elem xs top
      let self6 ← comb.Program.mov self5 r3 r4
      let r5 ← comb.Run.elem given 1
      let r6 ← comb.Run.elem ns top
      let self7 ← comb.Program.mov self6 r5 r6
      let self8 ←
        if parts > 0
        then
          do
          let r7 ← comb.Run.elem given 2
          let r8 ← comb.Run.elem x 1
          let self9 ← comb.Program.mov self7 r7 r8
          let r9 ← comb.Run.elem given 3
          let r10 ← comb.Run.elem n 1
          comb.Program.mov self9 r9 r10
        else ok self7
      let r7 ← comb.Run.elem given 4
      let r8 ← comb.SCALE
      let r9 ← comb.Run.elem r8 0
      let self9 ← comb.Program.mov self8 r7 r9
      let self10 ← windows.Program.play self9 room w windows.ENTER 1
      let i9 ← Shadow.sub w.columns 2
      let i10 ← machine.REPEAT
      let self11 ← comb.Program.emit self10 i10 i9 0 0 0
      let i11 ← windows.TURNS
      let i12 ← Shadow.number w i11
      let i13 ← windows.DOUBLE
      let self12 ← windows.Program.play self11 room w i13 i12
      let i14 ← comb.Program.at self12 r3
      let r10 ← comb.Run.elem xs 1
      let i15 ← comb.Program.at self12 r10
      let i16 ← machine.FILL
      let self13 ←
        comb.Program.emit self12 i16 1 i14 i15 self12.field.unit
      let i17 ← comb.Program.at self13 r5
      let r11 ← comb.Run.elem ns 1
      let i18 ← comb.Program.at self13 r11
      let self14 ←
        comb.Program.emit self13 i16 1 i17 i18 self13.field.unit
      let i19 ← windows.SEAM
      let self15 ← windows.Program.play self14 room w i19 1
      let i20 ← machine.NEXT
      comb.Program.emit self15 i20 0 0 0 0
  else
    let (a, self1, f) ←
      comb.Program.takes self comb.POINTS
        ([ all, all, 0, 3, 3 ])
    let xs ← Shadow.index a 0
    let ns ← Shadow.index a 1
    let above ← Shadow.index a 2
    let x ← Shadow.index a 3
    let n ← Shadow.index a 4
    if w.tables = 2
    then
      let k ← Shadow.sub w.columns parts
      let i2 ← Shadow.mul 2 parts
      let self2 ←
        windows.Program.window_sum_loop1 w { start := 0, «end» := i2 }
          self1 top xs ns x n
      let r1 ← comb.Run.elem x 2
      let r2 ← comb.SCALE
      let r3 ← comb.Run.elem r2 0
      let self3 ← comb.Program.mov self2 r1 r3
      let r4 ← comb.Run.elem n 2
      let r5 ← comb.Run.elem r2 1
      let self4 ← comb.Program.mov self3 r4 r5
      let r6 ← comb.Run.slice xs 0 k
      let r7 ← comb.Run.slice ns 0 k
      let i3 ← Shadow.add w.columns k
      let r8 ← comb.Run.slice xs w.columns i3
      let r9 ← comb.Run.slice ns w.columns i3
      let i4 ← Shadow.mul 2 parts
      let i5 ← Shadow.sub 2 i4
      let r10 ← comb.Run.slice x i5 3
      let i6 ← Shadow.sub 2 i4
      let r11 ← comb.Run.slice n i6 3
      let (_, self5) ←
        formulas.Program.level self4 f ([ r6, r7, r8, r9 ])
          ([ r10, r11 ]) 1
      let self6 ←
        if parts > 0
        then
          do
          let r12 ← comb.Run.elem xs top
          let r13 ← comb.Run.elem x 0
          let self7 ← comb.Program.mov self5 r12 r13
          let r14 ← comb.Run.elem ns top
          let r15 ← comb.Run.elem n 0
          comb.Program.mov self7 r14 r15
        else ok self5
      let r12 ← comb.Run.elem r2 0
      let self7 ← comb.Program.mov self6 r12 r1
      let self8 ←
        if w.tables = 4
        then
          do
          let r13 ← comb.Run.slice xs 0 w.columns
          let r14 ← comb.Run.slice ns 0 w.columns
          let r15 ← comb.Run.slice xs w.columns all
          let r16 ← comb.Run.slice ns w.columns all
          let self9 ←
            formulas.Program.last_level self7 f
              ([ r13, r14, r15, r16 ]) above z
          let r17 ← comb.Run.elem r2 0
          let r18 ← comb.Run.elem r2 0
          let r19 ← comb.Run.elem z 0
          comb.Program.mul self9 r17 r18 r19
        else ok self7
      let r13 ← comb.Run.slice xs 1 w.columns
      let i7 ← windows.FACTOR_X
      let i8 ← Shadow.index w.chain i7
      let self9 ← windows.Program.times self8 f r13 i8
      let r14 ← comb.Run.slice ns 1 w.columns
      let i9 ← windows.FACTOR_N
      let i10 ← Shadow.index w.chain i9
      let self10 ← windows.Program.times self9 f r14 i10
      let i11 ← windows.ROOM
      let i12 ← Shadow.number w i11
      let (room, self11, _) ← Shadow.take self10 f i12
      let i13 ← Shadow.add windows.GIVEN 5
      let given ← comb.Run.slice room windows.GIVEN i13
      let r15 ← comb.Run.elem given 0
      let r16 ← comb.Run.elem xs top
      let self12 ← comb.Program.mov self11 r15 r16
      let r17 ← comb.Run.elem given 1
      let r18 ← comb.Run.elem ns top
      let self13 ← comb.Program.mov self12 r17 r18
      let self14 ←
        if parts > 0
        then
          do
          let r19 ← comb.Run.elem given 2
          let r20 ← comb.Run.elem x 1
          let self15 ← comb.Program.mov self13 r19 r20
          let r21 ← comb.Run.elem given 3
          let r22 ← comb.Run.elem n 1
          comb.Program.mov self15 r21 r22
        else ok self13
      let r19 ← comb.Run.elem given 4
      let r20 ← comb.Run.elem r2 0
      let self15 ← comb.Program.mov self14 r19 r20
      let self16 ← windows.Program.play self15 room w windows.ENTER 1
      let i14 ← Shadow.sub w.columns 2
      let i15 ← machine.REPEAT
      let self17 ← comb.Program.emit self16 i15 i14 0 0 0
      let i16 ← windows.TURNS
      let i17 ← Shadow.number w i16
      let i18 ← windows.DOUBLE
      let self18 ← windows.Program.play self17 room w i18 i17
      let i19 ← comb.Program.at self18 r15
      let r21 ← comb.Run.elem xs 1
      let i20 ← comb.Program.at self18 r21
      let i21 ← machine.FILL
      let self19 ←
        comb.Program.emit self18 i21 1 i19 i20 self18.field.unit
      let i22 ← comb.Program.at self19 r17
      let r22 ← comb.Run.elem ns 1
      let i23 ← comb.Program.at self19 r22
      let self20 ←
        comb.Program.emit self19 i21 1 i22 i23 self19.field.unit
      let i24 ← windows.SEAM
      let self21 ← windows.Program.play self20 room w i24 1
      let i25 ← machine.NEXT
      comb.Program.emit self21 i25 0 0 0 0
    else
      let self2 ←
        if w.tables = 4
        then
          do
          let r1 ← comb.Run.slice xs 0 w.columns
          let r2 ← comb.Run.slice ns 0 w.columns
          let r3 ← comb.Run.slice xs w.columns all
          let r4 ← comb.Run.slice ns w.columns all
          let self3 ←
            formulas.Program.last_level self1 f
              ([ r1, r2, r3, r4 ]) above z
          let r5 ← comb.SCALE
          let r6 ← comb.Run.elem r5 0
          let r7 ← comb.Run.elem r5 0
          let r8 ← comb.Run.elem z 0
          comb.Program.mul self3 r6 r7 r8
        else ok self1
      let r1 ← comb.Run.slice xs 1 w.columns
      let i2 ← windows.FACTOR_X
      let i3 ← Shadow.index w.chain i2
      let self3 ← windows.Program.times self2 f r1 i3
      let r2 ← comb.Run.slice ns 1 w.columns
      let i4 ← windows.FACTOR_N
      let i5 ← Shadow.index w.chain i4
      let self4 ← windows.Program.times self3 f r2 i5
      let i6 ← windows.ROOM
      let i7 ← Shadow.number w i6
      let (room, self5, _) ← Shadow.take self4 f i7
      let i8 ← Shadow.add windows.GIVEN 5
      let given ← comb.Run.slice room windows.GIVEN i8
      let r3 ← comb.Run.elem given 0
      let r4 ← comb.Run.elem xs top
      let self6 ← comb.Program.mov self5 r3 r4
      let r5 ← comb.Run.elem given 1
      let r6 ← comb.Run.elem ns top
      let self7 ← comb.Program.mov self6 r5 r6
      let self8 ←
        if parts > 0
        then
          do
          let r7 ← comb.Run.elem given 2
          let r8 ← comb.Run.elem x 1
          let self9 ← comb.Program.mov self7 r7 r8
          let r9 ← comb.Run.elem given 3
          let r10 ← comb.Run.elem n 1
          comb.Program.mov self9 r9 r10
        else ok self7
      let r7 ← comb.Run.elem given 4
      let r8 ← comb.SCALE
      let r9 ← comb.Run.elem r8 0
      let self9 ← comb.Program.mov self8 r7 r9
      let self10 ← windows.Program.play self9 room w windows.ENTER 1
      let i9 ← Shadow.sub w.columns 2
      let i10 ← machine.REPEAT
      let self11 ← comb.Program.emit self10 i10 i9 0 0 0
      let i11 ← windows.TURNS
      let i12 ← Shadow.number w i11
      let i13 ← windows.DOUBLE
      let self12 ← windows.Program.play self11 room w i13 i12
      let i14 ← comb.Program.at self12 r3
      let r10 ← comb.Run.elem xs 1
      let i15 ← comb.Program.at self12 r10
      let i16 ← machine.FILL
      let self13 ←
        comb.Program.emit self12 i16 1 i14 i15 self12.field.unit
      let i17 ← comb.Program.at self13 r5
      let r11 ← comb.Run.elem ns 1
      let i18 ← comb.Program.at self13 r11
      let self14 ←
        comb.Program.emit self13 i16 1 i17 i18 self13.field.unit
      let i19 ← windows.SEAM
      let self15 ← windows.Program.play self14 room w i19 1
      let i20 ← machine.NEXT
      comb.Program.emit self15 i20 0 0 0 0
theorem windows.Program.window_sum.sim {t₀} {d₀} (self : comb.Program) (w : windows.Windows) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_sum self w) (windows.Program.window_sum (abs self) (abs w)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_sum windows.Program.window_sum; sim

def windows.LAST_TURNS.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  Shadow.add i3 1
def windows.LAST_TURNS : M ℕ := ok 5
unseal M in
theorem windows.LAST_TURNS.sim : Sim E w fastp.windows.LAST_TURNS windows.LAST_TURNS fun _ => w :=
  .use (x := windows.LAST_TURNS.steps) (by unfold fastp.windows.LAST_TURNS windows.LAST_TURNS.steps; sim) rfl fun _ => rfl

def windows.LEAVE.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  Shadow.add i1 1
def windows.LEAVE : M ℕ := ok 3
unseal M in
theorem windows.LEAVE.sim : Sim E w fastp.windows.LEAVE windows.LEAVE fun _ => w :=
  .use (x := windows.LEAVE.steps) (by unfold fastp.windows.LEAVE windows.LEAVE.steps; sim) rfl fun _ => rfl

def windows.SELECTED.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  Shadow.add i5 1
def windows.SELECTED : M ℕ := ok 7
unseal M in
theorem windows.SELECTED.sim : Sim E w fastp.windows.SELECTED windows.SELECTED fun _ => w :=
  .use (x := windows.SELECTED.steps) (by unfold fastp.windows.SELECTED windows.SELECTED.steps; sim) rfl fun _ => rfl

def windows.RESULTS : ℕ := 12

def machine.T3.steps : M ℕ := do
  let i ← machine.CONSTANTS
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  Shadow.add i2 1
def machine.T3 : M ℕ := ok 20
unseal M in
theorem machine.T3.sim : Sim E w fastp.machine.T3 machine.T3 fun _ => w :=
  .use (x := machine.T3.steps) (by unfold fastp.machine.T3 machine.T3.steps; sim) rfl fun _ => rfl

def windows.SQUARE.steps : M ℕ := do
  let i ← machine.WORK
  Shadow.add i 2
def windows.SQUARE : M ℕ := ok 23
unseal M in
theorem windows.SQUARE.sim : Sim E w fastp.windows.SQUARE windows.SQUARE fun _ => w :=
  .use (x := windows.SQUARE.steps) (by unfold fastp.windows.SQUARE windows.SQUARE.steps; sim) rfl fun _ => rfl

def machine.REDUCE.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  Shadow.add i3 1
def machine.REDUCE : M ℕ := ok 5
unseal M in
theorem machine.REDUCE.sim : Sim E w fastp.machine.REDUCE machine.REDUCE fun _ => w :=
  .use (x := machine.REDUCE.steps) (by unfold fastp.machine.REDUCE machine.REDUCE.steps; sim) rfl fun _ => rfl

def windows.ONES.steps : M ℕ := do
  let i ← machine.WORK
  Shadow.add i 3
def windows.ONES : M ℕ := ok 24
unseal M in
theorem windows.ONES.sim : Sim E w fastp.windows.ONES windows.ONES fun _ => w :=
  .use (x := windows.ONES.steps) (by unfold fastp.windows.ONES windows.ONES.steps; sim) rfl fun _ => rfl

def windows.SPARE : ℕ := 136

def windows.Program.choose
  (self : Shadow.Program) (f : ℕ) (room : Shadow.Run) :
  M Shadow.Program
  := do
  let a := List.replicate 4 2
  let (a1, self1, _) ← comb.Program.takes self f a
  let i ← Shadow.add windows.RESULTS 2
  let pair ← comb.Run.slice room windows.RESULTS i
  let sum ← Shadow.index a1 0
  let gap ← Shadow.index a1 1
  let x ← Shadow.index a1 2
  let n ← Shadow.index a1 3
  let i1 ← machine.T3
  let i2 ← Shadow.mul machine.SLOT i1
  let i3 ← machine.T0
  let i4 ← Shadow.mul machine.SLOT i3
  let i5 ← machine.ZERO
  let i6 ← Shadow.mul machine.SLOT i5
  let i7 ← machine.WADD
  let self2 ← comb.Program.emit self1 i7 0 i2 i4 i6
  let i8 ← Shadow.divCeil self2.field.bits 64
  let i9 ← Shadow.mul machine.SLOT i1
  let i10 ← Shadow.mul machine.SLOT i3
  let i11 ← Shadow.mul machine.SLOT machine.N
  let i12 ← machine.WMUL
  let self3 ← comb.Program.emit self2 i12 i8 i9 i10 i11
  let i13 ← Shadow.mul machine.SLOT i1
  let i14 ← Shadow.mul machine.SLOT i1
  let i15 ← windows.SQUARE
  let i16 ← Shadow.mul machine.SLOT i15
  let self4 ← comb.Program.emit self3 i7 0 i13 i14 i16
  let i17 ← Shadow.mul machine.SLOT i1
  let i18 ← Shadow.mul machine.SLOT i1
  let i19 ← machine.REDUCE
  let self5 ← comb.Program.emit self4 i19 0 i17 i18 i11
  let i20 ← Shadow.mul machine.SLOT i1
  let i21 ← Shadow.mul machine.SLOT i1
  let i22 ← windows.ONES
  let i23 ← Shadow.mul machine.SLOT i22
  let self6 ← comb.Program.emit self5 i7 0 i20 i21 i23
  let i24 ← Shadow.mul machine.SLOT i1
  let i25 ← Shadow.add i24 8
  let i26 ← Shadow.shlI 28 (8 : ℤ)
  let i27 ← num (28 ||| i26)
  let i28 ← machine.DIGITS
  let self7 ← comb.Program.emit self6 i28 1 windows.SPARE i25 i27
  let i29 ← Shadow.add windows.SPARE 1
  let i30 ← machine.ONE
  let i31 ← Shadow.mul machine.SLOT i30
  let self8 ← comb.Program.emit self7 i28 3 i29 i31 0
  let i32 ← comb.Program.at self8 x
  let i33 ← comb.Program.at self8 n
  let i34 ← machine.SCAN
  let self9 ← comb.Program.emit self8 i34 2 i32 i33 windows.SPARE
  let i35 ← Shadow.shlQ 8 (32 : ℤ)
  let self10 ← Shadow.word self9 i35
  let i36 ← Shadow.add windows.RESULTS 4
  let r ← comb.Run.slice room i i36
  let self11 ← comb.Program.add self10 sum pair r
  let r1 ← comb.Run.slice room i i36
  let self12 ← comb.Program.sub self11 gap pair r1
  let r2 ← comb.Run.elem n 1
  let self13 ← comb.Program.mul self12 sum sum r2
  let r3 ← comb.Run.elem n 0
  let self14 ← comb.Program.mul self13 gap gap r3
  let r4 ← comb.RESULT
  let r5 ← comb.Run.elem r4 0
  let r6 ← comb.Run.elem sum 0
  let r7 ← comb.Run.elem gap 0
  let self15 ← comb.Program.add self14 r5 r6 r7
  let r8 ← comb.Run.elem r4 2
  let r9 ← comb.Run.elem sum 1
  let r10 ← comb.Run.elem gap 1
  comb.Program.add self15 r8 r9 r10
theorem windows.Program.choose.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (room : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.choose self f room) (windows.Program.choose (abs self) (abs f) (abs room)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.choose windows.Program.choose; sim

def machine.STEP.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  let i18 ← Shadow.add i17 1
  let i19 ← Shadow.add i18 1
  let i20 ← Shadow.add i19 1
  Shadow.add i20 1
def machine.STEP : M ℕ := ok 22
unseal M in
theorem machine.STEP.sim : Sim E w fastp.machine.STEP machine.STEP fun _ => w :=
  .use (x := machine.STEP.steps) (by unfold fastp.machine.STEP machine.STEP.steps; sim) rfl fun _ => rfl

def comb.Program.fetch
  (self : Shadow.Program) (d : Shadow.Run) (a : Shadow.Run) (turns : Bool) :
  M Shadow.Program
  := do
  let i ← comb.Program.at self d
  let i1 ← comb.Program.at self a
  if turns
  then
    let i2 ← machine.FILL
    comb.Program.emit self i2 1 i i1 self.field.unit
  else let i2 ← machine.FILL
       comb.Program.emit self i2 1 i i1 0
theorem comb.Program.fetch.sim {t₀} {d₀} (self : comb.Program) (d : machine.Run) (a : machine.Run) (turns : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.fetch self d a turns) (comb.Program.fetch (abs self) (abs d) (abs a) (abs turns)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.fetch comb.Program.fetch; sim

def comb.Program.join_loop.body
  (i : ℕ) (c : ℕ) (ns : Shadow.Run) (before : Shadow.Run)
  (d : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i1 =>
    let r ← comb.Run.elem d i1
    let r1 ← comb.Run.elem { «at» := i, n := c } 0
    let r2 ← comb.Run.elem ns 0
    let r3 ← comb.Run.elem ns 1
    let r4 ← Shadow.index ([ r1, r2, r3, before ]) i1
    let self1 ← comb.Program.fetch self r r4 true
    ok (cont (iter1, self1))
theorem comb.Program.join_loop.body.sim {t₀} {d₀} (i : Std.Usize) (c : Std.Usize) (ns : machine.Run) (before : machine.Run) (d : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.join_loop.body i c ns before d iter self) (comb.Program.join_loop.body (abs i) (abs c) (abs ns) (abs before) (abs d) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.join_loop.body comb.Program.join_loop.body; sim

def comb.Program.join_loop
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (c : ℕ) (ns : Shadow.Run) (before : Shadow.Run) (d : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.join_loop.body i c ns before d iter1
      self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.join_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (c : Std.Usize) (ns : machine.Run) (before : machine.Run) (d : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.join_loop iter self i c ns before d) (comb.Program.join_loop (abs iter) (abs self) (abs i) (abs c) (abs ns) (abs before) (abs d)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.join_loop comb.Program.join_loop; sim

def formulas.Program.step
  (self : Shadow.Program) (f : ℕ) (s : Shadow.Run) (t : Shadow.Run) :
  M Shadow.Program
  := do
  let a ←
    elems 5 s
  let a1 ←
    elems 4 t
  let z ← Shadow.index a 0
  let e ← Shadow.index a 1
  let X ← Shadow.index a 2
  let w ← Shadow.index a 3
  let b ← Shadow.index a 4
  let x ← Shadow.index a1 0
  let n ← Shadow.index a1 1
  let m ← Shadow.index a1 2
  let v ← Shadow.index a1 3
  let a2 := List.replicate 10 1
  let (a3, self1, _) ← comb.Program.takes self f a2
  let h ← Shadow.index a3 0
  let H ← Shadow.index a3 1
  let N ← Shadow.index a3 2
  let r ← Shadow.index a3 3
  let I ← Shadow.index a3 4
  let E ← Shadow.index a3 5
  let EE ← Shadow.index a3 6
  let d ← Shadow.index a3 7
  let j ← Shadow.index a3 8
  let k ← Shadow.index a3 9
  let self2 ← comb.Program.sub self1 h b X
  let self3 ← comb.Program.add self2 H b X
  let self4 ← comb.Program.add self3 H H X
  let self5 ← comb.Program.mul self4 N m e
  let self6 ← comb.Program.mul self5 r n e
  let self7 ← comb.Program.sqr self6 I h
  let self8 ← comb.Program.sub self7 N w N
  let self9 ← comb.Program.sub self8 r r N
  let self10 ← comb.Program.add self9 I I I
  let self11 ← comb.Program.mul self10 H H I
  let self12 ← comb.Program.mul self11 d N h
  let self13 ← comb.Program.sqr self12 E r
  let self14 ← comb.Program.add self13 H H H
  let self15 ← comb.Program.sub self14 E E H
  let self16 ← comb.Program.add self15 d d d
  let self17 ← comb.Program.mul self16 k r E
  let self18 ← comb.Program.mul self17 j d I
  let self19 ← comb.Program.sqr self18 EE E
  let self20 ← comb.Program.add self19 k k j
  let self21 ← comb.Program.add self20 j j k
  let self22 ← comb.Program.add self21 k k k
  let self23 ← comb.Program.mul self22 j j N
  let self24 ← comb.Program.mul self23 z z EE
  let self25 ← comb.Program.add self24 j j j
  let self26 ← comb.Program.add self25 j j EE
  let self27 ← comb.Program.mul self26 w k j
  let self28 ← comb.Program.mul self27 d k d
  let self29 ← comb.Program.mul self28 E E EE
  let self30 ← comb.Program.mul self29 X x z
  let self31 ← comb.Program.mul self30 e e E
  let self32 ← comb.Program.mul self31 b v z
  comb.Program.add self32 X X d
theorem formulas.Program.step.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (s : machine.Run) (t : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.step self f s t) (formulas.Program.step (abs self) (abs f) (abs s) (abs t)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.step formulas.Program.step; sim

def comb.Program.join
  (self : Shadow.Program) (f : ℕ) (r : Shadow.Run) (xs : Shadow.Run)
  (ns : Shadow.Run) (begun : Bool) (both : Bool) :
  M Shadow.Program
  := do
  let i ← Shadow.sub xs.at 1
  let before ← Shadow.run i 1
  let (d, self1, f1) ← Shadow.take self f 28
  let s ← comb.Run.slice d 15 20
  let a ←
    elems 5 s
  let e ← Shadow.index a 1
  let x ← Shadow.index a 2
  let w ← Shadow.index a 3
  let b ← Shadow.index a 4
  let r1 ← comb.NOUGHT
  let self2 ← comb.Program.mov self1 before r1
  let r2 ← comb.Run.elem ns xs.n
  let self3 ← comb.Program.mov self2 r2 r1
  let r3 ← comb.Run.slice s 0 2
  let r4 ← comb.Run.slice r 2 4
  let self4 ← comb.Program.mov self3 r3 r4
  let r5 ← comb.Run.elem r 0
  let self5 ← comb.Program.add self4 x r5 r1
  let r6 ← comb.Run.elem r 1
  let self6 ← comb.Program.add self5 w r6 r1
  let self7 ←
    if begun
    then
      do
      let i1 ← Shadow.sub xs.n 1
      let r7 ← comb.Run.elem xs i1
      let r8 ← comb.Run.elem r 2
      comb.Program.mul self6 b r7 r8
    else
      do
      let i1 ← Shadow.sub xs.n 1
      let r7 ← comb.Run.elem xs i1
      comb.Program.mov self6 b r7
  let i1 ← machine.STEP
  if self7.field.last >= i1
  then
    let i2 ← comb.Program.at self7 d
    let i3 ← comb.Program.at self7 xs
    let i4 ← comb.Program.at self7 ns
    let self8 ← comb.Program.emit self7 i1 xs.n i2 i3 i4
    let self9 ← comb.Program.mov self8 r5 x
    let self10 ←
      if both
      then
        do
        let r7 ← comb.Run.elem ns 0
        let self11 ← comb.Program.mul self9 r6 r7 e
        comb.Program.sub self11 r6 w r6
      else ok self9
    comb.Program.mov self10 r4 r3
  else
    let i2 ← machine.REPEAT
    let self8 ← comb.Program.emit self7 i2 xs.n 0 0 0
    let self9 ←
      comb.Program.join_loop { start := 0, «end» := 4 } self8 
        xs.at xs.n ns before d
    let r7 ← comb.Run.slice d 0 4
    let self10 ← formulas.Program.step self9 f1 s r7
    let i3 ← machine.NEXT
    let self11 ← comb.Program.emit self10 i3 0 0 0 0
    let r8 ← comb.Run.elem r 0
    let self12 ← comb.Program.mov self11 r8 x
    let self13 ←
      if both
      then
        do
        let r9 ← comb.Run.elem r 1
        let r10 ← comb.Run.elem ns 0
        let self14 ← comb.Program.mul self12 r9 r10 e
        comb.Program.sub self14 r9 w r9
      else ok self12
    let r9 ← comb.Run.slice r 2 4
    let r10 ← comb.Run.slice s 0 2
    comb.Program.mov self13 r9 r10
theorem comb.Program.join.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (r : machine.Run) (xs : machine.Run) (ns : machine.Run) (begun : Bool) (both : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.join self f r xs ns begun both) (comb.Program.join (abs self) (abs f) (abs r) (abs xs) (abs ns) (abs begun) (abs both)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.join comb.Program.join; sim

def windows.Program.window_end
  (self : Shadow.Program) (w : Shadow.Windows) : M Shadow.Program := do
  let i ← windows.Windows.rows w
  let i1 ← Shadow.mul i w.columns
  let i2 ← Shadow.mul i w.columns
  if w.tables = 4
  then
    let i3 ← windows.ROOM
    let i4 ← Shadow.number w i3
    let (a, self1, f) ←
      comb.Program.takes self comb.POINTS
        ([ i1, i2, w.columns, 3, 3, i4 ])
    let xs ← Shadow.index a 0
    let ns ← Shadow.index a 1
    let room ← Shadow.index a 5
    let i5 ← windows.LAST_TURNS
    let i6 ← Shadow.number w i5
    let i7 ← windows.DOUBLE
    let self2 ← windows.Program.play self1 room w i7 i6
    let r ← comb.Run.elem room windows.GIVEN
    let r1 ← comb.Run.elem xs 0
    let self3 ← comb.Program.mov self2 r r1
    let i8 ← Shadow.add windows.GIVEN 1
    let r2 ← comb.Run.elem room i8
    let r3 ← comb.Run.elem ns 0
    let self4 ← comb.Program.mov self3 r2 r3
    let i9 ← windows.LEAVE
    let self5 ← windows.Program.play self4 room w i9 1
    let i10 ← windows.SELECTED
    let i11 ← Shadow.number w i10
    let self6 ←
      if i11 > 0
      then windows.Program.choose self5 f room
      else
        do
        let i12 ← Shadow.add windows.RESULTS 4
        let r4 ← comb.Run.slice room windows.RESULTS i12
        let self7 ← comb.Program.join self5 f r4 r1 r3 true false
        let r5 ← comb.RESULT
        let r6 ← comb.Run.elem r5 0
        let r7 ← comb.Run.elem r4 0
        let self8 ← comb.Program.mov self7 r6 r7
        let r8 ← comb.Run.elem r5 2
        let r9 ← comb.Run.elem r4 2
        comb.Program.mov self8 r8 r9
    let r4 ← comb.RESULT
    let r5 ← comb.Run.elem r4 2
    let r6 ← comb.Run.elem r4 2
    let r7 ← comb.SCALE
    let r8 ← comb.Run.elem r7 0
    comb.Program.mul self6 r5 r6 r8
  else
    let i3 ← windows.ROOM
    let i4 ← Shadow.number w i3
    let (a, self1, f) ←
      comb.Program.takes self comb.POINTS
        ([ i1, i2, 0, 3, 3, i4 ])
    let xs ← Shadow.index a 0
    let ns ← Shadow.index a 1
    let room ← Shadow.index a 5
    let i5 ← windows.LAST_TURNS
    let i6 ← Shadow.number w i5
    let i7 ← windows.DOUBLE
    let self2 ← windows.Program.play self1 room w i7 i6
    let r ← comb.Run.elem room windows.GIVEN
    let r1 ← comb.Run.elem xs 0
    let self3 ← comb.Program.mov self2 r r1
    let i8 ← Shadow.add windows.GIVEN 1
    let r2 ← comb.Run.elem room i8
    let r3 ← comb.Run.elem ns 0
    let self4 ← comb.Program.mov self3 r2 r3
    let i9 ← windows.LEAVE
    let self5 ← windows.Program.play self4 room w i9 1
    let i10 ← windows.SELECTED
    let i11 ← Shadow.number w i10
    let self6 ←
      if i11 > 0
      then windows.Program.choose self5 f room
      else
        do
        let i12 ← Shadow.add windows.RESULTS 4
        let r4 ← comb.Run.slice room windows.RESULTS i12
        let self7 ← comb.Program.join self5 f r4 r1 r3 true false
        let r5 ← comb.RESULT
        let r6 ← comb.Run.elem r5 0
        let r7 ← comb.Run.elem r4 0
        let self8 ← comb.Program.mov self7 r6 r7
        let r8 ← comb.Run.elem r5 2
        let r9 ← comb.Run.elem r4 2
        comb.Program.mov self8 r8 r9
    let r4 ← comb.RESULT
    let r5 ← comb.Run.elem r4 2
    let r6 ← comb.Run.elem r4 2
    let r7 ← comb.SCALE
    let r8 ← comb.Run.elem r7 0
    comb.Program.mul self6 r5 r6 r8
theorem windows.Program.window_end.sim {t₀} {d₀} (self : comb.Program) (w : windows.Windows) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_end self w) (windows.Program.window_end (abs self) (abs w)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_end windows.Program.window_end; sim

def machine.T2.steps : M ℕ := do
  let i ← machine.CONSTANTS
  let i1 ← Shadow.add i 1
  Shadow.add i1 1
def machine.T2 : M ℕ := ok 19
unseal M in
theorem machine.T2.sim : Sim E w fastp.machine.T2 machine.T2 fun _ => w :=
  .use (x := machine.T2.steps) (by unfold fastp.machine.T2 machine.T2.steps; sim) rfl fun _ => rfl

def comb.Program.factor (self : Shadow.Program) : M Shadow.Program := do
  let r ← comb.SCALE
  let r1 ← comb.Run.elem r 1
  let i ← machine.T2
  let self1 ← comb.Program.set self r1 i
  let r2 ← comb.Run.elem r 0
  let r3 ← comb.Run.elem r 1
  let self2 ← comb.Program.sqr self1 r2 r3
  let r4 ← comb.Run.elem r 1
  let r5 ← comb.Run.elem r 1
  let r6 ← comb.Run.elem r 0
  comb.Program.mul self2 r4 r5 r6
theorem comb.Program.factor.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.factor self) (comb.Program.factor (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.factor comb.Program.factor; sim

def curve.Program.coordinates_loop.body
  («end» : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← Shadow.mul 248 j
    let i1 ← Shadow.add 8 i
    let i2 ← Shadow.sub «end» i1
    let i3 ← num (min i2 248)
    let r ← Shadow.run i1 i3
    let r1 ← comb.NOUGHT
    let self1 ← comb.Program.mov self r r1
    ok (cont (iter1, self1))
theorem curve.Program.coordinates_loop.body.sim {t₀} {d₀} («end» : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.coordinates_loop.body «end» iter self) (curve.Program.coordinates_loop.body (abs «end») (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.coordinates_loop.body curve.Program.coordinates_loop.body; sim

def curve.Program.coordinates_loop
  (iter : Range ℕ) (self : Shadow.Program)
  («end» : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.Program.coordinates_loop.body «end» iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.Program.coordinates_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) («end» : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.coordinates_loop iter self «end») (curve.Program.coordinates_loop (abs iter) (abs self) (abs «end»)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.coordinates_loop curve.Program.coordinates_loop; sim

def machine.GET.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  Shadow.add i8 1
def machine.GET : M ℕ := ok 10
unseal M in
theorem machine.GET.sim : Sim E w fastp.machine.GET machine.GET fun _ => w :=
  .use (x := machine.GET.steps) (by unfold fastp.machine.GET machine.GET.steps; sim) rfl fun _ => rfl

def comb.Program.get
  (self : Shadow.Program) (slot : ℕ) (a : Shadow.Run) :
  M Shadow.Program
  := do
  let i ← Shadow.mul machine.SLOT slot
  let i1 ← comb.Program.at self a
  let i2 ← machine.GET
  comb.Program.emit self i2 1 i i1 0
theorem comb.Program.get.sim {t₀} {d₀} (self : comb.Program) (slot : Std.Usize) (a : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.get self slot a) (comb.Program.get (abs self) (abs slot) (abs a)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.get comb.Program.get; sim

def machine.P : ℕ := 0

def machine.INVERT.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  Shadow.add i5 1
def machine.INVERT : M ℕ := ok 7
unseal M in
theorem machine.INVERT.sim : Sim E w fastp.machine.INVERT machine.INVERT fun _ => w :=
  .use (x := machine.INVERT.steps) (by unfold fastp.machine.INVERT machine.INVERT.steps; sim) rfl fun _ => rfl

def comb.Program.invert
  (self : Shadow.Program) (d : ℕ) (a : ℕ) (m : ℕ)
  («public» : Bool) :
  M Shadow.Program
  := do
  let i ← num (Bool.toNat «public»)
  let i1 ← Shadow.shlI i (4 : ℤ)
  let i2 ← num (self.field.limbs ||| i1)
  let i3 ← Shadow.mul machine.SLOT d
  let i4 ← Shadow.shlI self.field.passes (11 : ℤ)
  let i5 ← num (i3 ||| i4)
  let i6 ← Shadow.mul machine.SLOT a
  let i7 ← Shadow.mul machine.SLOT m
  let i8 ← machine.INVERT
  comb.Program.emit self i8 i2 i5 i6 i7
theorem comb.Program.invert.sim {t₀} {d₀} (self : comb.Program) (d : Std.Usize) (a : Std.Usize) (m : Std.Usize) («public» : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.invert self d a m «public») (comb.Program.invert (abs self) (abs d) (abs a) (abs m) (abs «public»)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.invert comb.Program.invert; sim

def comb.Program.affine
  (self : Shadow.Program) (x : Shadow.Run) (n : Shadow.Run) (z : Shadow.Run)
  («public» : Bool) :
  M Shadow.Program
  := do
  let r ← comb.Run.elem z 1
  let i ← machine.T3
  let self1 ← comb.Program.get self i r
  let self2 ←
    if «public»
    then ok self1
    else
      do
      let i1 ← Shadow.mul machine.SLOT i
      let i2 ← Shadow.mul machine.SLOT machine.P
      let i3 ← machine.CHECK
      comb.Program.emit self1 i3 0 0 i1 i2
  let self3 ← comb.Program.invert self2 i i machine.P «public»
  let self4 ← comb.Program.set self3 r i
  let i1 ← Shadow.add n.at n.n
  let self5 ←
    if i1 = z.at
    then
      do
      let i2 ← Shadow.add n.n 1
      let r1 ← Shadow.run n.at i2
      let r2 ← Shadow.run n.at i2
      let r3 ← comb.Run.elem z 1
      comb.Program.mul self4 r1 r2 r3
    else
      do
      let r1 ← comb.Run.elem z 1
      let self6 ← comb.Program.mul self4 n n r1
      let r2 ← comb.Run.elem z 0
      comb.Program.mul self6 r2 r2 r1
  let r1 ← comb.Run.elem z 0
  let self6 ← comb.Program.sqr self5 r1 r1
  comb.Program.mul self6 x x r1
theorem comb.Program.affine.sim {t₀} {d₀} (self : comb.Program) (x : machine.Run) (n : machine.Run) (z : machine.Run) («public» : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.affine self x n z «public») (comb.Program.affine (abs self) (abs x) (abs n) (abs z) (abs «public»)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.affine comb.Program.affine; sim

def curve.Program.coordinates
  (self : Shadow.Program) (k : ℕ) (blind : Bool) (both : Bool)
  (nonce : Bool) :
  M Shadow.Program
  := do
  let r ← comb.RESULT
  let z ← comb.Run.slice r 2 4
  let self1 ←
    if blind
    then
      do
      let self2 ← comb.Program.factor self
      let r1 ← comb.SCALE
      comb.Program.mul self2 z z r1
    else ok self
  let i ← Shadow.add self1.top 6
  let «end» ← num (i / 4 * 4)
  let i2 ← Shadow.sub «end» 8
  let i3 ← Shadow.divCeil i2 248
  let self2 ←
    curve.Program.coordinates_loop { start := 0, «end» := i3 } self1
      «end»
  let self3 ←
    if both
    then
      do
      let self4 ← comb.Program.add self2 z z z
      let r1 ← comb.Run.elem r 0
      let r2 ← comb.Run.elem r 1
      let self5 ← comb.Program.affine self4 r1 r2 z false
      let r3 ← comb.Run.elem r 1
      let i4 ← machine.T1
      comb.Program.get self5 i4 r3
    else
      do
      let r1 ← comb.Run.elem z 0
      let i4 ← machine.T3
      let self4 ← comb.Program.get self2 i4 r1
      let i5 ← machine.CHECK
      let self5 ← curve.Program.word_op self4 i5 0 0 i4 machine.P
      let self6 ← comb.Program.invert self5 i4 i4 machine.P false
      let self7 ←
        if nonce
        then comb.Program.invert self6 k k machine.N false
        else ok self6
      let self8 ← comb.Program.set self7 r1 i4
      let r2 ← comb.Run.elem r 0
      let r3 ← comb.Run.elem r 0
      comb.Program.mul self8 r2 r3 r1
  let r1 ← comb.Run.elem r 0
  let i4 ← machine.T0
  let self4 ← comb.Program.get self3 i4 r1
  let r2 ← Shadow.run 1 8
  let r3 ← comb.NOUGHT
  comb.Program.mov self4 r2 r3
theorem curve.Program.coordinates.sim {t₀} {d₀} (self : comb.Program) (k : Std.Usize) (blind : Bool) (both : Bool) (nonce : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.coordinates self k blind both nonce) (curve.Program.coordinates (abs self) (abs k) (abs blind) (abs both) (abs nonce)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.coordinates curve.Program.coordinates; sim

def curve.ECDH_PREPARED.steps : M ℕ := do
  let i ← Shadow.add 0 1
  Shadow.add i 1
def curve.ECDH_PREPARED : M ℕ := ok 2
unseal M in
theorem curve.ECDH_PREPARED.sim : Sim E w fastp.curve.ECDH_PREPARED curve.ECDH_PREPARED fun _ => w :=
  .use (x := curve.ECDH_PREPARED.steps) (by unfold fastp.curve.ECDH_PREPARED curve.ECDH_PREPARED.steps; sim) rfl fun _ => rfl

def comb.Shape.rows (self : Shadow.Shape) : M ℕ := do
  Shadow.mul self.count self.sides
theorem comb.Shape.rows.sim (self : comb.Shape) :
    Sim E w (fastp.comb.Shape.rows self) (comb.Shape.rows (abs self)) fun _ => w := by
  unfold fastp.comb.Shape.rows comb.Shape.rows; sim

def machine.BARE.steps : M ℕ := do
  let i ← machine.OFFSET
  Shadow.add i 3
def machine.BARE : M ℕ := ok 16
unseal M in
theorem machine.BARE.sim : Sim E w fastp.machine.BARE machine.BARE fun _ => w :=
  .use (x := machine.BARE.steps) (by unfold fastp.machine.BARE machine.BARE.steps; sim) rfl fun _ => rfl

def comb.Shape.first
  (self : Shadow.Shape) (m : ℕ) : M ℕ := do
  let i ← num (Bool.toNat (self.shift > 0))
  let i1 ← Shadow.add self.teeth i
  let i2 ← Shadow.mul m i1
  Shadow.div i2 self.count
theorem comb.Shape.first.sim (self : comb.Shape) (m : Std.Usize) :
    Sim E w (fastp.comb.Shape.first self m) (comb.Shape.first (abs self) (abs m)) fun _ => w := by
  unfold fastp.comb.Shape.first comb.Shape.first; sim

def comb.Field.entries
  (self : Shadow.Field) (s : Shadow.Shape) (m : ℕ) :
  M ℕ
  := do
  let i ← Shadow.add m 1
  let i1 ← Shadow.index s.at i
  let i2 ← Shadow.index s.at m
  let i3 ← Shadow.sub i1 i2
  Shadow.div i3 self.entry
theorem comb.Field.entries.sim (self : field.Field) (s : comb.Shape) (m : Std.Usize) :
    Sim E w (fastp.comb.Field.entries self s m) (comb.Field.entries (abs self) (abs s) (abs m)) fun _ => w := by
  unfold fastp.comb.Field.entries comb.Field.entries; sim

def comb.Program.scan
  (self : Shadow.Program) (s : Shadow.Shape) (m : ℕ) (x : Shadow.Run)
  (n : Shadow.Run) (digit : ℕ) :
  M Shadow.Program
  := do
  let i ← comb.Program.at self x
  let i1 ← comb.Program.at self n
  let i2 ← machine.SCAN
  let self1 ← comb.Program.emit self i2 x.n i i1 digit
  let i3 ← Shadow.index s.at m
  let i4 ← num i3
  let i5 ← comb.Field.entries self1.field s m
  let i6 ← num i5
  let i7 ← Shadow.shlQ i6 (32 : ℤ)
  let i8 ← num (i4 ||| i7)
  Shadow.word self1 i8
theorem comb.Program.scan.sim {t₀} {d₀} (self : comb.Program) (s : comb.Shape) (m : Std.Usize) (x : machine.Run) (n : machine.Run) (digit : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.scan self s m x n digit) (comb.Program.scan (abs self) (abs s) (abs m) (abs x) (abs n) (abs digit)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.scan comb.Program.scan; sim

def comb.Program.look_up_loop0.body
  (s : Shadow.Shape) (i : ℕ) (c : ℕ) (i1 : ℕ)
  (i2 : ℕ) (i3 : ℕ) (b : Bool) (i4 : ℕ)
  (a : List ℕ) (i5 : ℕ) (i6 : ℕ)
  (xs : Shadow.Run) (ns : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (b1 : Bool) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × Bool)
    (Shadow.Program × Bool))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, b1))
  | some i7 =>
    let m ← Shadow.rem i7 i2
    let i8 ← Shadow.mul i7 s.columns
    let i9 ← Shadow.div i7 i2
    let i10 ← Shadow.add i i9
    let i11 ← Shadow.mul machine.SLOT i10
    let i12 ←
      comb.Shape.first
        {
          columns := c,
          teeth := i1,
          count := i2,
          secret := b1,
          sides := i3,
          once := b,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } m
    let i13 ← Shadow.add m 1
    let i14 ←
      comb.Shape.first
        {
          columns := c,
          teeth := i1,
          count := i2,
          secret := b1,
          sides := i3,
          once := b,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } i13
    let i15 ← Shadow.sub i14 1
    let i16 ← Shadow.shlI i15 (8 : ℤ)
    let i17 ← num (i12 ||| i16)
    let i18 ← machine.DIGITS
    let self1 ← comb.Program.emit self i18 s.columns i8 i11 i17
    if b1
    then
      let i19 ← Shadow.add i8 s.columns
      let r ← comb.Run.slice xs i8 i19
      let i20 ← Shadow.add i8 s.columns
      let r1 ← comb.Run.slice ns i8 i20
      let self2 ←
        comb.Program.scan self1
          {
            columns := c,
            teeth := i1,
            count := i2,
            secret := true,
            sides := i3,
            once := b,
            offset := i4,
            «at» := a,
            join := i5,
            shift := i6
          } m r r1 i8
      ok (cont (iter1, self2, true))
    else ok (cont (iter1, self1, false))
theorem comb.Program.look_up_loop0.body.sim {t₀} {d₀} (s : comb.Shape) (i : Std.Usize) (c : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (b : Bool) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (xs : machine.Run) (ns : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (b1 : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.look_up_loop0.body s i c i1 i2 i3 b i4 a i5 i6 xs ns iter self b1) (comb.Program.look_up_loop0.body (abs s) (abs i) (abs c) (abs i1) (abs i2) (abs i3) (abs b) (abs i4) (abs a) (abs i5) (abs i6) (abs xs) (abs ns) (abs iter) (abs self) (abs b1)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.look_up_loop0.body comb.Program.look_up_loop0.body; sim

def comb.Program.look_up_loop0
  (s : Shadow.Shape) (i : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) (c : ℕ) (i1 : ℕ) (i2 : ℕ)
  (b : Bool) (i3 : ℕ) (b1 : Bool) (i4 : ℕ)
  (a : List ℕ) (i5 : ℕ) (i6 : ℕ)
  (xs : Shadow.Run) (ns : Shadow.Run) :
  M (Shadow.Program × Bool)
  := do
  loop
    (fun (iter1, self1, b2) => comb.Program.look_up_loop0.body s i c i1 i2 i3
      b1 i4 a i5 i6 xs ns iter1 self1 b2)
    (iter.end + 1) (iter, self, b)
theorem comb.Program.look_up_loop0.sim {t₀} {d₀} (s : comb.Shape) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (c : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (b1 : Bool) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (xs : machine.Run) (ns : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.look_up_loop0 s i iter self c i1 i2 b i3 b1 i4 a i5 i6 xs ns) (comb.Program.look_up_loop0 (abs s) (abs i) (abs iter) (abs self) (abs c) (abs i1) (abs i2) (abs b) (abs i3) (abs b1) (abs i4) (abs a) (abs i5) (abs i6) (abs xs) (abs ns)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.look_up_loop0 comb.Program.look_up_loop0; sim

def comb.FROM_START : ℕ := 0

def comb.Shape.last (self : Shadow.Shape) : M ℕ := do
  let i ← comb.Shape.rows self
  Shadow.mul self.columns i
theorem comb.Shape.last.sim (self : comb.Shape) :
    Sim E w (fastp.comb.Shape.last self) (comb.Shape.last (abs self)) fun _ => w := by
  unfold fastp.comb.Shape.last comb.Shape.last; sim

def comb.Program.look_up_loop1.body
  (s : Shadow.Shape) (i : ℕ) (c : ℕ) (i1 : ℕ)
  (i2 : ℕ) (i3 : ℕ) (b : Bool) (i4 : ℕ)
  (a : List ℕ) (i5 : ℕ) (i6 : ℕ)
  (xs : Shadow.Run) (ns : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (b1 : Bool) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × Bool)
    (Shadow.Program × Bool))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, b1))
  | some i7 =>
    let m ← Shadow.rem i7 i2
    let i8 ← Shadow.mul i7 s.columns
    let i9 ← Shadow.div i7 i2
    let i10 ← Shadow.add i i9
    let i11 ← Shadow.mul machine.SLOT i10
    let i12 ←
      comb.Shape.first
        {
          columns := c,
          teeth := i1,
          count := i2,
          secret := b1,
          sides := i3,
          once := b,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } m
    let i13 ← Shadow.add m 1
    let i14 ←
      comb.Shape.first
        {
          columns := c,
          teeth := i1,
          count := i2,
          secret := b1,
          sides := i3,
          once := b,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } i13
    let i15 ← Shadow.sub i14 1
    let i16 ← Shadow.shlI i15 (8 : ℤ)
    let i17 ← num (i12 ||| i16)
    let i18 ← machine.DIGITS
    let self1 ← comb.Program.emit self i18 s.columns i8 i11 i17
    if b1
    then
      let i19 ← Shadow.add i8 s.columns
      let r ← comb.Run.slice xs i8 i19
      let i20 ← Shadow.add i8 s.columns
      let r1 ← comb.Run.slice ns i8 i20
      let self2 ←
        comb.Program.scan self1
          {
            columns := c,
            teeth := i1,
            count := i2,
            secret := true,
            sides := i3,
            once := b,
            offset := i4,
            «at» := a,
            join := i5,
            shift := i6
          } m r r1 i8
      ok (cont (iter1, self2, true))
    else ok (cont (iter1, self1, false))
theorem comb.Program.look_up_loop1.body.sim {t₀} {d₀} (s : comb.Shape) (i : Std.Usize) (c : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (b : Bool) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (xs : machine.Run) (ns : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (b1 : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.look_up_loop1.body s i c i1 i2 i3 b i4 a i5 i6 xs ns iter self b1) (comb.Program.look_up_loop1.body (abs s) (abs i) (abs c) (abs i1) (abs i2) (abs i3) (abs b) (abs i4) (abs a) (abs i5) (abs i6) (abs xs) (abs ns) (abs iter) (abs self) (abs b1)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.look_up_loop1.body comb.Program.look_up_loop1.body; sim

def comb.Program.look_up_loop1
  (s : Shadow.Shape) (i : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) (c : ℕ) (i1 : ℕ) (i2 : ℕ)
  (b : Bool) (i3 : ℕ) (b1 : Bool) (i4 : ℕ)
  (a : List ℕ) (i5 : ℕ) (i6 : ℕ)
  (xs : Shadow.Run) (ns : Shadow.Run) :
  M (Shadow.Program × Bool)
  := do
  loop
    (fun (iter1, self1, b2) => comb.Program.look_up_loop1.body s i c i1 i2 i3
      b1 i4 a i5 i6 xs ns iter1 self1 b2)
    (iter.end + 1) (iter, self, b)
theorem comb.Program.look_up_loop1.sim {t₀} {d₀} (s : comb.Shape) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (c : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (b1 : Bool) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (xs : machine.Run) (ns : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.look_up_loop1 s i iter self c i1 i2 b i3 b1 i4 a i5 i6 xs ns) (comb.Program.look_up_loop1 (abs s) (abs i) (abs iter) (abs self) (abs c) (abs i1) (abs i2) (abs b) (abs i3) (abs b1) (abs i4) (abs a) (abs i5) (abs i6) (abs xs) (abs ns)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.look_up_loop1 comb.Program.look_up_loop1; sim

def comb.Program.look_up
  (self : Shadow.Program) (s : Shadow.Shape) (u : List ℕ)
  (started : Bool) (xs : Shadow.Run) (ns : Shadow.Run) (r : Shadow.Run) :
  M Shadow.Program
  := do
  let i ← machine.WORK
  let i1 ← Shadow.mul machine.SLOT i
  let i2 ← Shadow.index u 0
  let i3 ← Shadow.mul machine.SLOT i2
  if started
  then
    let i4 ← Shadow.mul machine.SLOT s.offset
    let i5 ← machine.WADD
    let self1 ← comb.Program.emit self i5 0 i1 i3 i4
    let self2 ←
      if s.sides = 2
      then
        do
        let i6 ← Shadow.add i 1
        let i7 ← Shadow.mul machine.SLOT i6
        let i8 ← Shadow.index u 1
        let i9 ← Shadow.mul machine.SLOT i8
        let i10 ← machine.BARE
        let i11 ← Shadow.mul machine.SLOT i10
        comb.Program.emit self1 i5 0 i7 i9 i11
      else ok self1
    let i6 ← comb.Shape.rows s
    let (self3, b) ←
      comb.Program.look_up_loop0 s i { start := 0, «end» := i6 } self2
        s.columns s.teeth s.count s.secret s.sides s.once s.offset s.at 
        s.join s.shift xs ns
    if s.once
    then ok self3
    else
      if s.join != comb.FROM_START
      then ok self3
      else
        let i7 ← comb.Shape.last { s with secret := b }
        let i8 ← machine.ONE
        let i9 ← Shadow.mul machine.SLOT i8
        let i10 ← machine.DIGITS
        let self4 ← comb.Program.emit self3 i10 1 i7 i9 0
        if b
        then
          let r1 ← comb.Run.elem r 0
          let r2 ← comb.Run.elem r 1
          let i11 ← comb.Shape.last { s with secret := true }
          comb.Program.scan self4 { s with secret := true } s.count r1 r2 i11
        else ok self4
  else
    let i4 ← machine.BARE
    let i5 ← Shadow.mul machine.SLOT i4
    let i6 ← machine.WADD
    let self1 ← comb.Program.emit self i6 0 i1 i3 i5
    let self2 ←
      if s.sides = 2
      then
        do
        let i7 ← Shadow.add i 1
        let i8 ← Shadow.mul machine.SLOT i7
        let i9 ← Shadow.index u 1
        let i10 ← Shadow.mul machine.SLOT i9
        let i11 ← Shadow.mul machine.SLOT i4
        comb.Program.emit self1 i6 0 i8 i10 i11
      else ok self1
    let i7 ← comb.Shape.rows s
    let (self3, b) ←
      comb.Program.look_up_loop1 s i { start := 0, «end» := i7 } self2
        s.columns s.teeth s.count s.secret s.sides s.once s.offset s.at 
        s.join s.shift xs ns
    if s.once
    then ok self3
    else
      if s.join != comb.FROM_START
      then ok self3
      else
        let i8 ← comb.Shape.last { s with secret := b }
        let i9 ← machine.ONE
        let i10 ← Shadow.mul machine.SLOT i9
        let i11 ← machine.DIGITS
        let self4 ← comb.Program.emit self3 i11 1 i8 i10 0
        if b
        then
          let r1 ← comb.Run.elem r 0
          let r2 ← comb.Run.elem r 1
          let i12 ← comb.Shape.last { s with secret := true }
          comb.Program.scan self4 { s with secret := true } s.count r1 r2 i12
        else ok self4
theorem comb.Program.look_up.sim {t₀} {d₀} (self : comb.Program) (s : comb.Shape) (u : Std.Array Std.Usize 2#usize) (started : Bool) (xs : machine.Run) (ns : machine.Run) (r : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.look_up self s u started xs ns r) (comb.Program.look_up (abs self) (abs s) (abs u) (abs started) (abs xs) (abs ns) (abs r)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.look_up comb.Program.look_up; sim

def machine.END : ℕ := 0

def comb.TWO_SUMS.steps : M ℕ := do
  let i ← Shadow.add 0 1
  Shadow.add i 1
def comb.TWO_SUMS : M ℕ := ok 2
unseal M in
theorem comb.TWO_SUMS.sim : Sim E w fastp.comb.TWO_SUMS comb.TWO_SUMS fun _ => w :=
  .use (x := comb.TWO_SUMS.steps) (by unfold fastp.comb.TWO_SUMS comb.TWO_SUMS.steps; sim) rfl fun _ => rfl

def comb.Program.levels_loop.body
  (f : ℕ) (xs : Shadow.Run) (ns : Shadow.Run) (c : ℕ)
  (rows : ℕ) (left : ℕ) (above : Shadow.Run)
  (self : Shadow.Program) (n : ℕ) :
  M (ControlFlow (Shadow.Program × ℕ) Shadow.Program)
  := do
  if n > left
  then
    let i ← Shadow.div n 2
    let k ← Shadow.mul i c
    let i1 ← Shadow.mul n c
    let o ← Shadow.sub i1 k
    let r ← comb.Run.slice xs 0 k
    let r1 ← comb.Run.slice ns 0 k
    let i2 ← Shadow.add o k
    let r2 ← comb.Run.slice xs o i2
    let r3 ← comb.Run.slice ns o i2
    let r4 ← comb.Run.slice xs k o
    let r5 ← comb.Run.slice ns k o
    let («by», self1) ←
      formulas.Program.level self f ([ r, r1, r2, r3 ])
        ([ r4, r5 ]) c
    let self2 ←
      if n = rows
      then comb.Program.mov self1 above «by»
      else comb.Program.mul self1 above above «by»
    let n1 ← Shadow.sub n i
    ok (cont (self2, n1))
  else ok (done self)
theorem comb.Program.levels_loop.body.sim {t₀} {d₀} (f : comb.Frame) (xs : machine.Run) (ns : machine.Run) (c : Std.Usize) (rows : Std.Usize) (left : Std.Usize) (above : machine.Run) (self : comb.Program) (n : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.levels_loop.body f xs ns c rows left above self n) (comb.Program.levels_loop.body (abs f) (abs xs) (abs ns) (abs c) (abs rows) (abs left) (abs above) (abs self) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.levels_loop.body comb.Program.levels_loop.body; sim

def comb.Program.levels_loop
  (self : Shadow.Program) (f : ℕ) (xs : Shadow.Run) (ns : Shadow.Run)
  (c : ℕ) (rows : ℕ) (left : ℕ) (above : Shadow.Run)
  (n : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (self1, n1) => comb.Program.levels_loop.body f xs ns c rows left above
      self1 n1)
    (n + 1) (self, n)
theorem comb.Program.levels_loop.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (xs : machine.Run) (ns : machine.Run) (c : Std.Usize) (rows : Std.Usize) (left : Std.Usize) (above : machine.Run) (n : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.levels_loop self f xs ns c rows left above n) (comb.Program.levels_loop (abs self) (abs f) (abs xs) (abs ns) (abs c) (abs rows) (abs left) (abs above) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.levels_loop comb.Program.levels_loop; sim

def comb.Program.levels
  (self : Shadow.Program) (f : ℕ) (xs : Shadow.Run) (ns : Shadow.Run)
  (c : ℕ) (rows : ℕ) (left : ℕ) (above : Shadow.Run) :
  M Shadow.Program
  := do
  comb.Program.levels_loop self f xs ns c rows left above rows
theorem comb.Program.levels.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (xs : machine.Run) (ns : machine.Run) (c : Std.Usize) (rows : Std.Usize) (left : Std.Usize) (above : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.levels self f xs ns c rows left above) (comb.Program.levels (abs self) (abs f) (abs xs) (abs ns) (abs c) (abs rows) (abs left) (abs above)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.levels comb.Program.levels; sim

def layouts.Program.two_sums_loop0_loop0.body
  (c : ℕ) (xs : Shadow.Run) (ns : Shadow.Run) (m : Shadow.Run)
  (first : Shadow.Run) (s : Shadow.Run) (sums : Shadow.Run) (turns : Bool)
  (j : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← comb.Run.elem first i
    let i1 ← Shadow.mul i c
    let i2 ← Shadow.add i1 j
    let r1 ← comb.Run.elem m i2
    let self1 ← comb.Program.fetch self r r1 turns
    let r2 ← comb.Run.elem s i
    let i3 ← Shadow.add i1 j
    let r3 ← comb.Run.elem xs i3
    let self2 ← comb.Program.fetch self1 r2 r3 turns
    let r4 ← comb.Run.elem sums i
    let i4 ← Shadow.add i1 j
    let r5 ← comb.Run.elem ns i4
    let self3 ← comb.Program.fetch self2 r4 r5 turns
    ok (cont (iter1, self3))
theorem layouts.Program.two_sums_loop0_loop0.body.sim {t₀} {d₀} (c : Std.Usize) (xs : machine.Run) (ns : machine.Run) (m : machine.Run) (first : machine.Run) (s : machine.Run) (sums : machine.Run) (turns : Bool) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.layouts.Program.two_sums_loop0_loop0.body c xs ns m first s sums turns j iter self) (layouts.Program.two_sums_loop0_loop0.body (abs c) (abs xs) (abs ns) (abs m) (abs first) (abs s) (abs sums) (abs turns) (abs j) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.layouts.Program.two_sums_loop0_loop0.body layouts.Program.two_sums_loop0_loop0.body; sim

def layouts.Program.two_sums_loop0_loop0
  (iter : Range ℕ) (self : Shadow.Program) (c : ℕ)
  (xs : Shadow.Run) (ns : Shadow.Run) (m : Shadow.Run) (first : Shadow.Run)
  (s : Shadow.Run) (sums : Shadow.Run) (turns : Bool) (j : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => layouts.Program.two_sums_loop0_loop0.body c xs ns m
      first s sums turns j iter1 self1)
    (iter.end + 1) (iter, self)
theorem layouts.Program.two_sums_loop0_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (c : Std.Usize) (xs : machine.Run) (ns : machine.Run) (m : machine.Run) (first : machine.Run) (s : machine.Run) (sums : machine.Run) (turns : Bool) (j : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.layouts.Program.two_sums_loop0_loop0 iter self c xs ns m first s sums turns j) (layouts.Program.two_sums_loop0_loop0 (abs iter) (abs self) (abs c) (abs xs) (abs ns) (abs m) (abs first) (abs s) (abs sums) (abs turns) (abs j)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.layouts.Program.two_sums_loop0_loop0 layouts.Program.two_sums_loop0_loop0; sim

def layouts.Program.meet
  (self : Shadow.Program) (f : ℕ) (x : Shadow.Run) (n : Shadow.Run)
  (slope : Shadow.Run) (s : Shadow.Run) (r : Shadow.Run) :
  M Shadow.Program
  := do
  let i ← Shadow.add x.n 1
  let (squares, self1, _) ← Shadow.take self f i
  let y ← comb.Run.slice squares 0 x.n
  let r1 ← comb.Run.elem slope x.n
  let r2 ← comb.Run.elem s x.n
  let self2 ← comb.Program.add self1 r1 r2 r2
  let self3 ← comb.Program.sqr self2 squares slope
  let s1 ← if n.n = 0
           then comb.Run.slice s 0 x.n
           else ok s
  let r3 ← comb.Run.elem squares x.n
  let self4 ← comb.Program.mul self3 s1 s1 r3
  let r4 ← comb.Run.slice s1 0 x.n
  let self5 ← comb.Program.sub self4 x y r4
  if n.n = 0
  then ok self5
  else
    let r5 ← comb.Run.elem s1 x.n
    let self6 ← comb.Program.mul self5 r r r5
    let self7 ← comb.Program.sub self6 y x r4
    let self8 ← comb.Program.add self7 y y x
    let r6 ← comb.Run.slice slope 0 x.n
    let self9 ← comb.Program.mul self8 y y r6
    comb.Program.sub self9 n y r
theorem layouts.Program.meet.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (x : machine.Run) (n : machine.Run) (slope : machine.Run) (s : machine.Run) (r : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.layouts.Program.meet self f x n slope s r) (layouts.Program.meet (abs self) (abs f) (abs x) (abs n) (abs slope) (abs s) (abs r)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.layouts.Program.meet layouts.Program.meet; sim

def layouts.Program.two_sums_loop0.body
  (f : ℕ) (c : ℕ) (r : Shadow.Run) (both : Bool)
  (xs : Shadow.Run) (ns : Shadow.Run) (m : Shadow.Run) (p : Shadow.Run)
  (g : Shadow.Run) (first : Shadow.Run) (slope : Shadow.Run)
  (s : Shadow.Run) (sums : Shadow.Run) (x : Shadow.Run) (n : Shadow.Run)
  (e : Shadow.Run) (X : Shadow.Run) (Y : Shadow.Run) (last : Shadow.Run)
  (F : Shadow.Run) (z : Shadow.Run) (scaled : Bool)
  (iter : Range ℤ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℤ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    nextI iter
  match o with
  | none => ok (done self)
  | some part =>
    let (top, j) ←
      if part = (0 : ℤ)
      then do
           let j1 ← Shadow.sub c 1
           ok (true, j1)
      else
        do
        let j1 ← num (Bool.toNat (part = (1 : ℤ)))
        ok (false, j1)
    let (self1, turns) ←
      if part = (1 : ℤ)
      then
        do
        let i ← Shadow.sub c 2
        let i1 ← machine.REPEAT
        let self2 ← comb.Program.emit self i1 i 0 0 0
        ok (self2, true)
      else ok (self, false)
    let self2 ←
      layouts.Program.two_sums_loop0_loop0
        { start := 0, «end» := 2 } self1 c xs ns m first s sums
        turns j
    let r1 ← comb.Run.elem first 2
    let r2 ← comb.Run.elem p j
    let self3 ← comb.Program.fetch self2 r1 r2 turns
    let self4 ←
      if scaled
      then do
           let r3 ← comb.Run.elem g j
           comb.Program.fetch self3 F r3 turns
      else ok self3
    let self5 ←
      if top
      then ok self4
      else
        do
        let i ← num (Bool.toNat scaled)
        let i1 ← Shadow.add 3 i
        let r3 ← comb.Run.slice first 0 i1
        let i2 ← num (Bool.toNat scaled)
        let i3 ← Shadow.add 3 i2
        let r4 ← comb.Run.slice first 0 i3
        comb.Program.mul self4 r3 r4 z
    let self6 ← if scaled
                then ok self5
                else comb.Program.add self5 F r1 r1
    let r3 ← comb.Run.elem s 2
    let self7 ← comb.Program.mov self6 r3 r1
    let r4 ← comb.Run.slice first 0 3
    let self8 ← layouts.Program.meet self7 f x n r4 s sums
    let self9 ←
      if top
      then ok self8
      else
        do
        let self10 ← comb.Program.sub self8 e X x
        let r5 ← comb.Run.slice s 0 2
        let self11 ← comb.Program.add self10 r5 X x
        let self12 ← comb.Program.add self11 sums Y n
        let self13 ← comb.Program.sub self12 n n Y
        let self14 ← comb.Program.add self13 F F F
        let r6 ← comb.Run.elem e 0
        let r7 ← comb.Run.elem e 1
        let self15 ← comb.Program.mul self14 r3 r6 r7
        let r8 ← comb.Run.elem slope 0
        let r9 ← comb.Run.elem n 0
        let self16 ← comb.Program.mul self15 r8 r9 r7
        let r10 ← comb.Run.elem slope 1
        let r11 ← comb.Run.elem n 1
        let self17 ← comb.Program.mul self16 r10 r11 r6
        let self18 ← comb.Program.mul self17 F F r3
        layouts.Program.meet self18 f x n slope s sums
    let i ←
      if part = (2 : ℤ)
      then do
           let i1 ← num (Bool.toNat both)
           Shadow.add 1 i1
      else ok 2
    let y ← comb.Run.slice r 1 i
    let r5 ← comb.Run.elem last 0
    let r6 ← comb.Run.elem x 0
    let r7 ← comb.Run.elem x 1
    let self10 ← comb.Program.add self9 r5 r6 r7
    let r8 ← comb.Run.elem last 1
    let self11 ← comb.Program.sub self10 r8 r6 r7
    let r9 ← comb.Run.elem last 2
    let r10 ← comb.Run.elem n 1
    let r11 ← comb.Run.elem n 0
    let self12 ← comb.Program.sub self11 r9 r10 r11
    let self13 ←
      if y.n > 0
      then
        do
        let r12 ← comb.Run.elem sums 0
        comb.Program.add self12 r12 r11 r10
      else ok self12
    let self14 ← comb.Program.add self13 F F F
    let self15 ← comb.Program.mul self14 z F r8
    let self16 ←
      if part = (2 : ℤ)
      then ok self15
      else
        do
        let i1 ← Shadow.sub j 1
        let r12 ← comb.Run.elem g i1
        let self17 ← comb.Program.fetch self15 F r12 turns
        let r13 ← comb.Run.slice last 1 3
        comb.Program.mul self17 r13 r13 F
    let r12 ← comb.Run.elem r 0
    let r13 ← comb.Run.slice last 2 4
    let r14 ← comb.Run.slice last 0 2
    let r15 ← comb.Run.elem sums 0
    let self17 ← layouts.Program.meet self16 f r12 y r13 r14 r15
    let self18 ←
      if part = (2 : ℤ)
      then ok self17
      else
        do
        let self19 ← comb.Program.mov self17 X r12
        let r16 ← comb.Run.elem r 1
        comb.Program.mov self19 Y r16
    if turns
    then
      let i1 ← machine.NEXT
      let self19 ← comb.Program.emit self18 i1 0 0 0 0
      ok (cont (iter1, self19))
    else ok (cont (iter1, self18))
theorem layouts.Program.two_sums_loop0.body.sim {t₀} {d₀} (f : comb.Frame) (c : Std.Usize) (r : machine.Run) (both : Bool) (xs : machine.Run) (ns : machine.Run) (m : machine.Run) (p : machine.Run) (g : machine.Run) (first : machine.Run) (slope : machine.Run) (s : machine.Run) (sums : machine.Run) (x : machine.Run) (n : machine.Run) (e : machine.Run) (X : machine.Run) (Y : machine.Run) (last : machine.Run) (F : machine.Run) (z : machine.Run) (scaled : Bool) (iter : core.ops.range.Range Std.I32) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.layouts.Program.two_sums_loop0.body f c r both xs ns m p g first slope s sums x n e X Y last F z scaled iter self) (layouts.Program.two_sums_loop0.body (abs f) (abs c) (abs r) (abs both) (abs xs) (abs ns) (abs m) (abs p) (abs g) (abs first) (abs slope) (abs s) (abs sums) (abs x) (abs n) (abs e) (abs X) (abs Y) (abs last) (abs F) (abs z) (abs scaled) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.layouts.Program.two_sums_loop0.body layouts.Program.two_sums_loop0.body; sim

def layouts.Program.two_sums_loop0
  (iter : Range ℤ) (self : Shadow.Program) (f : ℕ)
  (c : ℕ) (r : Shadow.Run) (both : Bool) (xs : Shadow.Run)
  (ns : Shadow.Run) (m : Shadow.Run) (p : Shadow.Run) (g : Shadow.Run)
  (first : Shadow.Run) (slope : Shadow.Run) (s : Shadow.Run)
  (sums : Shadow.Run) (x : Shadow.Run) (n : Shadow.Run) (e : Shadow.Run)
  (X : Shadow.Run) (Y : Shadow.Run) (last : Shadow.Run) (F : Shadow.Run)
  (z : Shadow.Run) (scaled : Bool) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => layouts.Program.two_sums_loop0.body f c r both xs ns
      m p g first slope s sums x n e X Y last F z scaled iter1 self1)
    (iter.end.toNat + 1) (iter, self)
theorem layouts.Program.two_sums_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.I32) (self : comb.Program) (f : comb.Frame) (c : Std.Usize) (r : machine.Run) (both : Bool) (xs : machine.Run) (ns : machine.Run) (m : machine.Run) (p : machine.Run) (g : machine.Run) (first : machine.Run) (slope : machine.Run) (s : machine.Run) (sums : machine.Run) (x : machine.Run) (n : machine.Run) (e : machine.Run) (X : machine.Run) (Y : machine.Run) (last : machine.Run) (F : machine.Run) (z : machine.Run) (scaled : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.layouts.Program.two_sums_loop0 iter self f c r both xs ns m p g first slope s sums x n e X Y last F z scaled) (layouts.Program.two_sums_loop0 (abs iter) (abs self) (abs f) (abs c) (abs r) (abs both) (abs xs) (abs ns) (abs m) (abs p) (abs g) (abs first) (abs slope) (abs s) (abs sums) (abs x) (abs n) (abs e) (abs X) (abs Y) (abs last) (abs F) (abs z) (abs scaled)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.layouts.Program.two_sums_loop0 layouts.Program.two_sums_loop0; sim

def layouts.Program.two_sums
  (self : Shadow.Program) (f : ℕ) (a : List Shadow.Run)
  (c : ℕ) (D : Shadow.Run) (r : Shadow.Run) (both : Bool) :
  M Shadow.Program
  := do
  let xs ← Shadow.index a 0
  let ns ← Shadow.index a 1
  let i ← Shadow.mul 2 c
  let (a1, self1, f1) ←
    comb.Program.takes self f ([ i, i, c, c ])
  let h ← Shadow.index a1 0
  let m ← Shadow.index a1 1
  let p ← Shadow.index a1 2
  let g ← Shadow.index a1 3
  let (a2, self2, f2) ←
    comb.Program.takes self1 f1
      ([ 4, 3, 3, 2 ])
  let first ← Shadow.index a2 0
  let slope ← Shadow.index a2 1
  let s ← Shadow.index a2 2
  let sums ← Shadow.index a2 3
  let (a3, self3, f3) ←
    comb.Program.takes self2 f2
      ([
        2, 2, 2, 2, 2, 4
        ])
  let x ← Shadow.index a3 0
  let n ← Shadow.index a3 1
  let e ← Shadow.index a3 2
  let X ← Shadow.index a3 3
  let Y ← Shadow.index a3 4
  let last ← Shadow.index a3 5
  let F ← comb.Run.elem first 3
  let z ← comb.Run.elem r 3
  let r1 ← comb.Run.slice xs 0 i
  let r2 ← comb.Run.slice ns 0 i
  let i1 ← Shadow.mul 4 c
  let r3 ← comb.Run.slice xs i i1
  let r4 ← comb.Run.slice ns i i1
  let r5 ← Shadow.index ([ r1, r2 ]) 0
  let r6 ← Shadow.index ([ r3, r4 ]) 0
  let self4 ← comb.Program.sub self3 h r5 r6
  let r7 ← Shadow.index ([ r3, r4 ]) 1
  let r8 ← Shadow.index ([ r1, r2 ]) 1
  let self5 ← comb.Program.sub self4 m r7 r8
  let self6 ← comb.Program.add self5 r5 r5 r6
  let self7 ← comb.Program.add self6 r8 r8 r7
  let r9 ← comb.Run.slice h 0 c
  let r10 ← comb.Run.slice h c i
  let self8 ← comb.Program.mul self7 p r9 r10
  let r11 ← comb.Run.slice m 0 c
  let r12 ← comb.Run.slice h c i
  let self9 ← comb.Program.mul self8 r11 r11 r12
  let r13 ← comb.Run.slice m c i
  let r14 ← comb.Run.slice m c i
  let self10 ← comb.Program.mul self9 r13 r14 r9
  let self11 ← comb.Program.add self10 g p p
  let (self12, scaled) ←
    if D.n > 0
    then do
         let self13 ← comb.Program.mul self11 g g D
         ok (self13, true)
    else ok (self11, false)
  let self13 ←
    layouts.Program.two_sums_loop0 { start := (0 : ℤ), «end» := (3 : ℤ) } self12 f3
      c r both xs ns m p g first slope s sums x n e X Y last F z scaled
  let r15 ← comb.Run.elem r 2
  let self14 ← comb.Program.sqr self13 r15 z
  comb.Program.mul self14 z z r15
theorem layouts.Program.two_sums.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (a : Std.Array machine.Run 2#usize) (c : Std.Usize) (D : machine.Run) (r : machine.Run) (both : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.layouts.Program.two_sums self f a c D r both) (layouts.Program.two_sums (abs self) (abs f) (abs a) (abs c) (abs D) (abs r) (abs both)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.layouts.Program.two_sums layouts.Program.two_sums; sim

def comb.FROM_TOP.steps : M ℕ := Shadow.add 0 1
def comb.FROM_TOP : M ℕ := ok 1
unseal M in
theorem comb.FROM_TOP.sim : Sim E w fastp.comb.FROM_TOP comb.FROM_TOP fun _ => w :=
  .use (x := comb.FROM_TOP.steps) (by unfold fastp.comb.FROM_TOP comb.FROM_TOP.steps; sim) rfl fun _ => rfl

def comb.Program.tree
  (self : Shadow.Program) (f : ℕ) (xs : Shadow.Run) (ns : Shadow.Run)
  (c : ℕ) (rows : ℕ) (above : Shadow.Run) (z : Shadow.Run) :
  M Shadow.Program
  := do
  let self1 ← comb.Program.levels self f xs ns c rows 2 above
  let r ← comb.Run.slice xs 0 c
  let r1 ← comb.Run.slice ns 0 c
  let i ← Shadow.mul 2 c
  let r2 ← comb.Run.slice xs c i
  let r3 ← comb.Run.slice ns c i
  formulas.Program.last_level self1 f ([ r, r1, r2, r3 ])
    above z
theorem comb.Program.tree.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (xs : machine.Run) (ns : machine.Run) (c : Std.Usize) (rows : Std.Usize) (above : machine.Run) (z : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.tree self f xs ns c rows above z) (comb.Program.tree (abs self) (abs f) (abs xs) (abs ns) (abs c) (abs rows) (abs above) (abs z)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.tree comb.Program.tree; sim

def comb.START : M Shadow.Run := Shadow.run 12 2
theorem comb.START.sim  :
    Sim E w (fastp.comb.START ) (comb.START ) fun _ => w := by
  unfold fastp.comb.START comb.START; sim

def comb.Program.over_scale
  (self : Shadow.Program) (x : Shadow.Run) (n : Shadow.Run) :
  M Shadow.Program
  := do
  let r ← comb.SCALE
  let r1 ← comb.Run.elem r 0
  let self1 ← comb.Program.mul self x x r1
  let r2 ← comb.Run.elem r 1
  comb.Program.mul self1 n n r2
theorem comb.Program.over_scale.sim {t₀} {d₀} (self : comb.Program) (x : machine.Run) (n : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.over_scale self x n) (comb.Program.over_scale (abs self) (abs x) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.over_scale comb.Program.over_scale; sim

def comb.Program.sum
  (self : Shadow.Program) (s : Shadow.Shape) (u : List ℕ)
  (r : Shadow.Run) (both : Bool) (key : Shadow.Shape) (keyed : Bool) :
  M (ℕ × Shadow.Program)
  := do
  let i ← comb.Shape.rows s
  let all ← Shadow.mul s.columns i
  let xs ← Shadow.run comb.POINTS all
  let i1 ← Shadow.add comb.POINTS all
  let ns ← Shadow.run i1 all
  let z ← comb.Run.slice r 2 4
  let i2 ← Shadow.mul 2 all
  let i3 ← num (Bool.toNat s.once)
  let i4 ← Shadow.add i2 i3
  let (_, self1, f) ← Shadow.take self comb.POINTS i4
  if s.once
  then
    let (a, self2, f1) ←
      comb.Program.takes self1 f ([ 0, 4 ])
    let above ← Shadow.index a 0
    let t ← Shadow.index a 1
    if keyed
    then
      let self3 ← comb.Program.look_up self2 s u false xs ns r
      let (self4, b, resume) ←
        if s.secret
        then ok (self3, true, 0)
        else
          do
          let self5 ←
            comb.Program.emit self3 machine.END 0 0 0 0
          ok (self5, false, self5.length)
      let i5 ← comb.TWO_SUMS
      if s.join = i5
      then
        let i6 ← comb.Shape.rows { s with secret := b }
        let self5 ←
          comb.Program.levels self4 f1 xs ns s.columns i6 4 above
        if i6 > 4
        then
          let self6 ←
            layouts.Program.two_sums self5 f1 ([ xs, ns ])
              s.columns above r both
          ok (resume, self6)
        else
          let over1 ← comb.NONE
          let self6 ←
            layouts.Program.two_sums self5 f1 ([ xs, ns ])
              s.columns over1 r both
          ok (resume, self6)
      else
        let i6 ← comb.FROM_TOP
        if s.join = i6
        then
          let i7 ← comb.Shape.rows { s with secret := b }
          let self5 ← comb.Program.tree self4 f1 xs ns s.columns i7 above z
          let r1 ← comb.Run.elem t 0
          let i8 ← Shadow.sub s.columns 1
          let r2 ← comb.Run.elem xs i8
          let self6 ← comb.Program.mov self5 r1 r2
          let r3 ← comb.Run.elem t 1
          let r4 ← comb.Run.elem ns i8
          let self7 ← comb.Program.mov self6 r3 r4
          let r5 ← comb.Run.slice t 2 4
          let r6 ← comb.UNITY
          let self8 ← comb.Program.mov self7 r5 r6
          let r7 ← comb.Run.slice xs 0 i8
          let r8 ← comb.Run.slice ns 0 i8
          let self9 ← comb.Program.join self8 f1 t r7 r8 false both
          let self10 ← comb.Program.mul self9 z z r5
          let r9 ← comb.Run.slice r 0 2
          let r10 ← comb.Run.slice t 0 2
          let self11 ← comb.Program.mov self10 r9 r10
          ok (resume, self11)
        else
          let r1 ← comb.Run.slice t 0 2
          if s.once
          then
            let r2 ← comb.START
            let self5 ← comb.Program.mov self4 r1 r2
            let r3 ← comb.Run.slice t 2 4
            let r4 ← comb.UNITY
            let self6 ← comb.Program.mov self5 r3 r4
            let xs1 ← comb.Run.slice xs 0 s.columns
            let ns1 ← comb.Run.slice ns 0 s.columns
            let i7 ← Shadow.add key.columns 1
            let (a1, self7, f2) ←
              comb.Program.takes self6 f1
                ([ key.columns, i7 ])
            let kx ← Shadow.index a1 0
            let kn ← Shadow.index a1 1
            let i8 ← Shadow.index u 1
            let a2 := List.replicate 2 i8
            let r5 ← comb.NONE
            let self8 ← comb.Program.look_up self7 key a2 true kx kn r5
            let self9 ← comb.Program.over_scale self8 xs1 ns1
            let r6 ← comb.Run.slice kx 0 s.columns
            let r7 ← comb.Run.elem z 0
            let self10 ← comb.Program.mul self9 r6 r6 r7
            let r8 ← comb.Run.slice kn 0 s.columns
            let r9 ← comb.Run.elem z 1
            let self11 ← comb.Program.mul self10 r8 r8 r9
            let (_, self12) ←
              formulas.Program.level self11 f2
                ([ xs1, ns1, r6, r8 ])
                ([ r7, r9 ]) 1
            let r10 ← comb.Run.slice kx s.columns kx.n
            let r11 ← comb.Run.slice kn s.columns kx.n
            let self13 ← comb.Program.join self12 f2 t r10 r11 false true
            let self14 ← comb.Program.join self13 f2 t xs1 ns1 true both
            let r12 ← comb.SCALE
            let self15 ← comb.Program.mul self14 z z r12
            let self16 ← comb.Program.mul self15 z r12 r3
            let r13 ← comb.Run.slice r 0 2
            let self17 ← comb.Program.mov self16 r13 r1
            ok (resume, self17)
          else
            let r2 ← comb.START
            let self5 ← comb.Program.mov self4 r1 r2
            let r3 ← comb.Run.slice t 2 4
            let r4 ← comb.UNITY
            let self6 ← comb.Program.mov self5 r3 r4
            let i7 ← comb.Shape.rows { s with secret := b }
            let self7 ← comb.Program.tree self6 f1 xs ns s.columns i7 above z
            let xs1 ← comb.Run.slice xs 0 s.columns
            let ns1 ← comb.Run.slice ns 0 s.columns
            let i8 ← Shadow.add key.columns 1
            let (a1, self8, f2) ←
              comb.Program.takes self7 f1
                ([ key.columns, i8 ])
            let kx ← Shadow.index a1 0
            let kn ← Shadow.index a1 1
            let i9 ← Shadow.index u 1
            let a2 := List.replicate 2 i9
            let r5 ← comb.NONE
            let self9 ← comb.Program.look_up self8 key a2 true kx kn r5
            let self10 ← comb.Program.over_scale self9 xs1 ns1
            let r6 ← comb.Run.slice kx 0 s.columns
            let r7 ← comb.Run.elem z 0
            let self11 ← comb.Program.mul self10 r6 r6 r7
            let r8 ← comb.Run.slice kn 0 s.columns
            let r9 ← comb.Run.elem z 1
            let self12 ← comb.Program.mul self11 r8 r8 r9
            let (_, self13) ←
              formulas.Program.level self12 f2
                ([ xs1, ns1, r6, r8 ])
                ([ r7, r9 ]) 1
            let r10 ← comb.Run.slice kx s.columns kx.n
            let r11 ← comb.Run.slice kn s.columns kx.n
            let self14 ← comb.Program.join self13 f2 t r10 r11 false true
            let self15 ← comb.Program.mul self14 r1 r1 z
            let self16 ← comb.Program.join self15 f2 t xs1 ns1 true both
            let r12 ← comb.SCALE
            let self17 ← comb.Program.mul self16 z z r12
            let self18 ← comb.Program.mul self17 z z r3
            let r13 ← comb.Run.slice r 0 2
            let self19 ← comb.Program.mov self18 r13 r1
            ok (resume, self19)
    else
      if s.secret
      then
        let self3 ← comb.Program.look_up self2 s u true xs ns r
        let i5 ← comb.TWO_SUMS
        if s.join = i5
        then
          let i6 ← comb.Shape.rows s
          let self4 ←
            comb.Program.levels self3 f1 xs ns s.columns i6 4 above
          if i6 > 4
          then
            let self5 ←
              layouts.Program.two_sums self4 f1 ([ xs, ns ])
                s.columns above r both
            ok (0, self5)
          else
            let over1 ← comb.NONE
            let self5 ←
              layouts.Program.two_sums self4 f1 ([ xs, ns ])
                s.columns over1 r both
            ok (0, self5)
        else
          let i6 ← comb.FROM_TOP
          if s.join = i6
          then
            let i7 ← comb.Shape.rows s
            let self4 ← comb.Program.tree self3 f1 xs ns s.columns i7 above z
            let r1 ← comb.Run.elem t 0
            let i8 ← Shadow.sub s.columns 1
            let r2 ← comb.Run.elem xs i8
            let self5 ← comb.Program.mov self4 r1 r2
            let r3 ← comb.Run.elem t 1
            let r4 ← comb.Run.elem ns i8
            let self6 ← comb.Program.mov self5 r3 r4
            let r5 ← comb.Run.slice t 2 4
            let r6 ← comb.UNITY
            let self7 ← comb.Program.mov self6 r5 r6
            let r7 ← comb.Run.slice xs 0 i8
            let r8 ← comb.Run.slice ns 0 i8
            let self8 ← comb.Program.join self7 f1 t r7 r8 false both
            let self9 ← comb.Program.mul self8 z z r5
            let r9 ← comb.Run.slice r 0 2
            let r10 ← comb.Run.slice t 0 2
            let self10 ← comb.Program.mov self9 r9 r10
            ok (0, self10)
          else
            let r1 ← comb.Run.slice t 0 2
            if s.once
            then
              let r2 ← comb.START
              let self4 ← comb.Program.mov self3 r1 r2
              let r3 ← comb.Run.slice t 2 4
              let r4 ← comb.UNITY
              let self5 ← comb.Program.mov self4 r3 r4
              let xs1 ← comb.Run.slice xs 0 s.columns
              let ns1 ← comb.Run.slice ns 0 s.columns
              let self6 ← comb.Program.join self5 f1 t xs1 ns1 false both
              let z1 ← comb.SCALE
              let self7 ← comb.Program.mul self6 z z1 r3
              let r5 ← comb.Run.slice r 0 2
              let self8 ← comb.Program.mov self7 r5 r1
              ok (0, self8)
            else
              let r2 ← comb.Run.slice r 0 2
              let self4 ← comb.Program.mov self3 r1 r2
              let r3 ← comb.Run.slice t 2 4
              let r4 ← comb.UNITY
              let self5 ← comb.Program.mov self4 r3 r4
              let i7 ← comb.Shape.rows s
              let self6 ← comb.Program.tree self5 f1 xs ns s.columns i7 above z
              let xs1 ← comb.Run.slice xs 0 s.columns
              let ns1 ← comb.Run.slice ns 0 s.columns
              let self7 ← comb.Program.mul self6 r1 r1 z
              let self8 ← comb.Program.join self7 f1 t xs1 ns1 false both
              let self9 ← comb.Program.mul self8 z z r3
              let self10 ← comb.Program.mov self9 r2 r1
              ok (0, self10)
      else
        let self3 ←
          comb.Program.look_up self2 s u (s.join = comb.FROM_START) xs ns r
        let self4 ←
          comb.Program.emit self3 machine.END 0 0 0 0
        let i5 ← comb.TWO_SUMS
        if s.join = i5
        then
          let i6 ← comb.Shape.rows s
          let self5 ←
            comb.Program.levels self4 f1 xs ns s.columns i6 4 above
          if i6 > 4
          then
            let self6 ←
              layouts.Program.two_sums self5 f1 ([ xs, ns ])
                s.columns above r both
            ok (self4.length, self6)
          else
            let over1 ← comb.NONE
            let self6 ←
              layouts.Program.two_sums self5 f1 ([ xs, ns ])
                s.columns over1 r both
            ok (self4.length, self6)
        else
          let i6 ← comb.FROM_TOP
          if s.join = i6
          then
            let i7 ← comb.Shape.rows s
            let self5 ← comb.Program.tree self4 f1 xs ns s.columns i7 above z
            let r1 ← comb.Run.elem t 0
            let i8 ← Shadow.sub s.columns 1
            let r2 ← comb.Run.elem xs i8
            let self6 ← comb.Program.mov self5 r1 r2
            let r3 ← comb.Run.elem t 1
            let r4 ← comb.Run.elem ns i8
            let self7 ← comb.Program.mov self6 r3 r4
            let r5 ← comb.Run.slice t 2 4
            let r6 ← comb.UNITY
            let self8 ← comb.Program.mov self7 r5 r6
            let r7 ← comb.Run.slice xs 0 i8
            let r8 ← comb.Run.slice ns 0 i8
            let self9 ← comb.Program.join self8 f1 t r7 r8 false both
            let self10 ← comb.Program.mul self9 z z r5
            let r9 ← comb.Run.slice r 0 2
            let r10 ← comb.Run.slice t 0 2
            let self11 ← comb.Program.mov self10 r9 r10
            ok (self4.length, self11)
          else
            let r1 ← comb.Run.slice t 0 2
            if s.once
            then
              let r2 ← comb.START
              let self5 ← comb.Program.mov self4 r1 r2
              let r3 ← comb.Run.slice t 2 4
              let r4 ← comb.UNITY
              let self6 ← comb.Program.mov self5 r3 r4
              let xs1 ← comb.Run.slice xs 0 s.columns
              let ns1 ← comb.Run.slice ns 0 s.columns
              let self7 ← comb.Program.join self6 f1 t xs1 ns1 false both
              let z1 ← comb.SCALE
              let self8 ← comb.Program.mul self7 z z1 r3
              let r5 ← comb.Run.slice r 0 2
              let self9 ← comb.Program.mov self8 r5 r1
              ok (self4.length, self9)
            else
              let r2 ← comb.Run.slice r 0 2
              let self5 ← comb.Program.mov self4 r1 r2
              let r3 ← comb.Run.slice t 2 4
              let r4 ← comb.UNITY
              let self6 ← comb.Program.mov self5 r3 r4
              let i7 ← comb.Shape.rows s
              let self7 ← comb.Program.tree self6 f1 xs ns s.columns i7 above z
              let xs1 ← comb.Run.slice xs 0 s.columns
              let ns1 ← comb.Run.slice ns 0 s.columns
              let self8 ← comb.Program.mul self7 r1 r1 z
              let self9 ← comb.Program.join self8 f1 t xs1 ns1 false both
              let self10 ← comb.Program.mul self9 z z r3
              let self11 ← comb.Program.mov self10 r2 r1
              ok (self4.length, self11)
  else
    let (a, self2, f1) ←
      comb.Program.takes self1 f ([ s.columns, 4 ])
    let above ← Shadow.index a 0
    let t ← Shadow.index a 1
    if keyed
    then
      let self3 ← comb.Program.look_up self2 s u false xs ns r
      let (self4, b, resume) ←
        if s.secret
        then ok (self3, true, 0)
        else
          do
          let self5 ←
            comb.Program.emit self3 machine.END 0 0 0 0
          ok (self5, false, self5.length)
      let i5 ← comb.TWO_SUMS
      if s.join = i5
      then
        let i6 ← comb.Shape.rows { s with secret := b }
        let self5 ←
          comb.Program.levels self4 f1 xs ns s.columns i6 4 above
        if i6 > 4
        then
          let self6 ←
            layouts.Program.two_sums self5 f1 ([ xs, ns ])
              s.columns above r both
          ok (resume, self6)
        else
          let over1 ← comb.NONE
          let self6 ←
            layouts.Program.two_sums self5 f1 ([ xs, ns ])
              s.columns over1 r both
          ok (resume, self6)
      else
        let i6 ← comb.FROM_TOP
        if s.join = i6
        then
          let i7 ← comb.Shape.rows { s with secret := b }
          let self5 ← comb.Program.tree self4 f1 xs ns s.columns i7 above z
          let r1 ← comb.Run.elem t 0
          let i8 ← Shadow.sub s.columns 1
          let r2 ← comb.Run.elem xs i8
          let self6 ← comb.Program.mov self5 r1 r2
          let r3 ← comb.Run.elem t 1
          let r4 ← comb.Run.elem ns i8
          let self7 ← comb.Program.mov self6 r3 r4
          let r5 ← comb.Run.slice t 2 4
          let r6 ← comb.UNITY
          let self8 ← comb.Program.mov self7 r5 r6
          let r7 ← comb.Run.slice xs 0 i8
          let r8 ← comb.Run.slice ns 0 i8
          let self9 ← comb.Program.join self8 f1 t r7 r8 false both
          let self10 ← comb.Program.mul self9 z z r5
          let r9 ← comb.Run.slice r 0 2
          let r10 ← comb.Run.slice t 0 2
          let self11 ← comb.Program.mov self10 r9 r10
          ok (resume, self11)
        else
          let r1 ← comb.Run.slice t 0 2
          if s.once
          then
            let r2 ← comb.START
            let self5 ← comb.Program.mov self4 r1 r2
            let r3 ← comb.Run.slice t 2 4
            let r4 ← comb.UNITY
            let self6 ← comb.Program.mov self5 r3 r4
            let xs1 ← comb.Run.slice xs 0 s.columns
            let ns1 ← comb.Run.slice ns 0 s.columns
            let i7 ← Shadow.add key.columns 1
            let (a1, self7, f2) ←
              comb.Program.takes self6 f1
                ([ key.columns, i7 ])
            let kx ← Shadow.index a1 0
            let kn ← Shadow.index a1 1
            let i8 ← Shadow.index u 1
            let a2 := List.replicate 2 i8
            let r5 ← comb.NONE
            let self8 ← comb.Program.look_up self7 key a2 true kx kn r5
            let self9 ← comb.Program.over_scale self8 xs1 ns1
            let r6 ← comb.Run.slice kx 0 s.columns
            let r7 ← comb.Run.elem z 0
            let self10 ← comb.Program.mul self9 r6 r6 r7
            let r8 ← comb.Run.slice kn 0 s.columns
            let r9 ← comb.Run.elem z 1
            let self11 ← comb.Program.mul self10 r8 r8 r9
            let (_, self12) ←
              formulas.Program.level self11 f2
                ([ xs1, ns1, r6, r8 ])
                ([ r7, r9 ]) 1
            let r10 ← comb.Run.slice kx s.columns kx.n
            let r11 ← comb.Run.slice kn s.columns kx.n
            let self13 ← comb.Program.join self12 f2 t r10 r11 false true
            let self14 ← comb.Program.join self13 f2 t xs1 ns1 true both
            let r12 ← comb.SCALE
            let self15 ← comb.Program.mul self14 z z r12
            let self16 ← comb.Program.mul self15 z r12 r3
            let r13 ← comb.Run.slice r 0 2
            let self17 ← comb.Program.mov self16 r13 r1
            ok (resume, self17)
          else
            let r2 ← comb.START
            let self5 ← comb.Program.mov self4 r1 r2
            let r3 ← comb.Run.slice t 2 4
            let r4 ← comb.UNITY
            let self6 ← comb.Program.mov self5 r3 r4
            let i7 ← comb.Shape.rows { s with secret := b }
            let self7 ← comb.Program.tree self6 f1 xs ns s.columns i7 above z
            let xs1 ← comb.Run.slice xs 0 s.columns
            let ns1 ← comb.Run.slice ns 0 s.columns
            let i8 ← Shadow.add key.columns 1
            let (a1, self8, f2) ←
              comb.Program.takes self7 f1
                ([ key.columns, i8 ])
            let kx ← Shadow.index a1 0
            let kn ← Shadow.index a1 1
            let i9 ← Shadow.index u 1
            let a2 := List.replicate 2 i9
            let r5 ← comb.NONE
            let self9 ← comb.Program.look_up self8 key a2 true kx kn r5
            let self10 ← comb.Program.over_scale self9 xs1 ns1
            let r6 ← comb.Run.slice kx 0 s.columns
            let r7 ← comb.Run.elem z 0
            let self11 ← comb.Program.mul self10 r6 r6 r7
            let r8 ← comb.Run.slice kn 0 s.columns
            let r9 ← comb.Run.elem z 1
            let self12 ← comb.Program.mul self11 r8 r8 r9
            let (_, self13) ←
              formulas.Program.level self12 f2
                ([ xs1, ns1, r6, r8 ])
                ([ r7, r9 ]) 1
            let r10 ← comb.Run.slice kx s.columns kx.n
            let r11 ← comb.Run.slice kn s.columns kx.n
            let self14 ← comb.Program.join self13 f2 t r10 r11 false true
            let self15 ← comb.Program.mul self14 r1 r1 z
            let self16 ← comb.Program.join self15 f2 t xs1 ns1 true both
            let r12 ← comb.SCALE
            let self17 ← comb.Program.mul self16 z z r12
            let self18 ← comb.Program.mul self17 z z r3
            let r13 ← comb.Run.slice r 0 2
            let self19 ← comb.Program.mov self18 r13 r1
            ok (resume, self19)
    else
      if s.secret
      then
        let self3 ← comb.Program.look_up self2 s u true xs ns r
        let i5 ← comb.TWO_SUMS
        if s.join = i5
        then
          let i6 ← comb.Shape.rows s
          let self4 ←
            comb.Program.levels self3 f1 xs ns s.columns i6 4 above
          if i6 > 4
          then
            let self5 ←
              layouts.Program.two_sums self4 f1 ([ xs, ns ])
                s.columns above r both
            ok (0, self5)
          else
            let over1 ← comb.NONE
            let self5 ←
              layouts.Program.two_sums self4 f1 ([ xs, ns ])
                s.columns over1 r both
            ok (0, self5)
        else
          let i6 ← comb.FROM_TOP
          if s.join = i6
          then
            let i7 ← comb.Shape.rows s
            let self4 ← comb.Program.tree self3 f1 xs ns s.columns i7 above z
            let r1 ← comb.Run.elem t 0
            let i8 ← Shadow.sub s.columns 1
            let r2 ← comb.Run.elem xs i8
            let self5 ← comb.Program.mov self4 r1 r2
            let r3 ← comb.Run.elem t 1
            let r4 ← comb.Run.elem ns i8
            let self6 ← comb.Program.mov self5 r3 r4
            let r5 ← comb.Run.slice t 2 4
            let r6 ← comb.UNITY
            let self7 ← comb.Program.mov self6 r5 r6
            let r7 ← comb.Run.slice xs 0 i8
            let r8 ← comb.Run.slice ns 0 i8
            let self8 ← comb.Program.join self7 f1 t r7 r8 false both
            let self9 ← comb.Program.mul self8 z z r5
            let r9 ← comb.Run.slice r 0 2
            let r10 ← comb.Run.slice t 0 2
            let self10 ← comb.Program.mov self9 r9 r10
            ok (0, self10)
          else
            let r1 ← comb.Run.slice t 0 2
            if s.once
            then
              let r2 ← comb.START
              let self4 ← comb.Program.mov self3 r1 r2
              let r3 ← comb.Run.slice t 2 4
              let r4 ← comb.UNITY
              let self5 ← comb.Program.mov self4 r3 r4
              let xs1 ← comb.Run.slice xs 0 s.columns
              let ns1 ← comb.Run.slice ns 0 s.columns
              let self6 ← comb.Program.join self5 f1 t xs1 ns1 false both
              let z1 ← comb.SCALE
              let self7 ← comb.Program.mul self6 z z1 r3
              let r5 ← comb.Run.slice r 0 2
              let self8 ← comb.Program.mov self7 r5 r1
              ok (0, self8)
            else
              let r2 ← comb.Run.slice r 0 2
              let self4 ← comb.Program.mov self3 r1 r2
              let r3 ← comb.Run.slice t 2 4
              let r4 ← comb.UNITY
              let self5 ← comb.Program.mov self4 r3 r4
              let i7 ← comb.Shape.rows s
              let self6 ← comb.Program.tree self5 f1 xs ns s.columns i7 above z
              let xs1 ← comb.Run.slice xs 0 s.columns
              let ns1 ← comb.Run.slice ns 0 s.columns
              let self7 ← comb.Program.mul self6 r1 r1 z
              let self8 ← comb.Program.join self7 f1 t xs1 ns1 false both
              let self9 ← comb.Program.mul self8 z z r3
              let self10 ← comb.Program.mov self9 r2 r1
              ok (0, self10)
      else
        let self3 ←
          comb.Program.look_up self2 s u (s.join = comb.FROM_START) xs ns r
        let self4 ←
          comb.Program.emit self3 machine.END 0 0 0 0
        let i5 ← comb.TWO_SUMS
        if s.join = i5
        then
          let i6 ← comb.Shape.rows s
          let self5 ←
            comb.Program.levels self4 f1 xs ns s.columns i6 4 above
          if i6 > 4
          then
            let self6 ←
              layouts.Program.two_sums self5 f1 ([ xs, ns ])
                s.columns above r both
            ok (self4.length, self6)
          else
            let over1 ← comb.NONE
            let self6 ←
              layouts.Program.two_sums self5 f1 ([ xs, ns ])
                s.columns over1 r both
            ok (self4.length, self6)
        else
          let i6 ← comb.FROM_TOP
          if s.join = i6
          then
            let i7 ← comb.Shape.rows s
            let self5 ← comb.Program.tree self4 f1 xs ns s.columns i7 above z
            let r1 ← comb.Run.elem t 0
            let i8 ← Shadow.sub s.columns 1
            let r2 ← comb.Run.elem xs i8
            let self6 ← comb.Program.mov self5 r1 r2
            let r3 ← comb.Run.elem t 1
            let r4 ← comb.Run.elem ns i8
            let self7 ← comb.Program.mov self6 r3 r4
            let r5 ← comb.Run.slice t 2 4
            let r6 ← comb.UNITY
            let self8 ← comb.Program.mov self7 r5 r6
            let r7 ← comb.Run.slice xs 0 i8
            let r8 ← comb.Run.slice ns 0 i8
            let self9 ← comb.Program.join self8 f1 t r7 r8 false both
            let self10 ← comb.Program.mul self9 z z r5
            let r9 ← comb.Run.slice r 0 2
            let r10 ← comb.Run.slice t 0 2
            let self11 ← comb.Program.mov self10 r9 r10
            ok (self4.length, self11)
          else
            let r1 ← comb.Run.slice t 0 2
            if s.once
            then
              let r2 ← comb.START
              let self5 ← comb.Program.mov self4 r1 r2
              let r3 ← comb.Run.slice t 2 4
              let r4 ← comb.UNITY
              let self6 ← comb.Program.mov self5 r3 r4
              let xs1 ← comb.Run.slice xs 0 s.columns
              let ns1 ← comb.Run.slice ns 0 s.columns
              let self7 ← comb.Program.join self6 f1 t xs1 ns1 false both
              let z1 ← comb.SCALE
              let self8 ← comb.Program.mul self7 z z1 r3
              let r5 ← comb.Run.slice r 0 2
              let self9 ← comb.Program.mov self8 r5 r1
              ok (self4.length, self9)
            else
              let r2 ← comb.Run.slice r 0 2
              let self5 ← comb.Program.mov self4 r1 r2
              let r3 ← comb.Run.slice t 2 4
              let r4 ← comb.UNITY
              let self6 ← comb.Program.mov self5 r3 r4
              let i7 ← comb.Shape.rows s
              let self7 ← comb.Program.tree self6 f1 xs ns s.columns i7 above z
              let xs1 ← comb.Run.slice xs 0 s.columns
              let ns1 ← comb.Run.slice ns 0 s.columns
              let self8 ← comb.Program.mul self7 r1 r1 z
              let self9 ← comb.Program.join self8 f1 t xs1 ns1 false both
              let self10 ← comb.Program.mul self9 z z r3
              let self11 ← comb.Program.mov self10 r2 r1
              ok (self4.length, self11)
theorem comb.Program.sum.sim {t₀} {d₀} (self : comb.Program) (s : comb.Shape) (u : Std.Array Std.Usize 2#usize) (r : machine.Run) (both : Bool) (key : comb.Shape) (keyed : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.sum self s u r both key keyed) (comb.Program.sum (abs self) (abs s) (abs u) (abs r) (abs both) (abs key) (abs keyed)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.sum comb.Program.sum; sim

def curve.Program.multiple
  (self : Shadow.Program) (s : Shadow.Shape) (k : ℕ) (blind : Bool)
  (both : Bool) (nonce : Bool) :
  M Shadow.Program
  := do
  let a := List.replicate 2 k
  let r ← comb.RESULT
  let (_, self1) ← comb.Program.sum self s a r both s false
  curve.Program.coordinates self1 k blind both nonce
theorem curve.Program.multiple.sim {t₀} {d₀} (self : comb.Program) (s : comb.Shape) (k : Std.Usize) (blind : Bool) (both : Bool) (nonce : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.multiple self s k blind both nonce) (curve.Program.multiple (abs self) (abs s) (abs k) (abs blind) (abs both) (abs nonce)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.multiple curve.Program.multiple; sim

def curve.PUBLIC_KEY : ℕ := 0

def machine.STORE.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  Shadow.add i1 1
def machine.STORE : M ℕ := ok 3
unseal M in
theorem machine.STORE.sim : Sim E w fastp.machine.STORE machine.STORE fun _ => w :=
  .use (x := machine.STORE.steps) (by unfold fastp.machine.STORE machine.STORE.steps; sim) rfl fun _ => rfl

def curve.Program.store
  (self : Shadow.Program) (both : Bool) («end» : ℕ) :
  M Shadow.Program
  := do
  let size ← Shadow.divCeil self.field.bits 8
  let i ← machine.T0
  let i1 ← Shadow.mul machine.SLOT i
  let i2 ← machine.STORE
  let self1 ← comb.Program.emit self i2 size 0 i1 0
  let self2 ←
    if both
    then
      do
      let i3 ← machine.T1
      let i4 ← Shadow.mul machine.SLOT i3
      comb.Program.emit self1 i2 size size i4 0
    else ok self1
  comb.Program.emit self2 machine.END «end» 0 0 0
theorem curve.Program.store.sim {t₀} {d₀} (self : comb.Program) (both : Bool) («end» : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.store self both «end») (curve.Program.store (abs self) (abs both) (abs «end»)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.store curve.Program.store; sim

def curve.Program.write_programs_loop0.body
  (i : ℕ) (secret : Shadow.Shape) (once : Shadow.Shape)
  (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) (start : List ℕ) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × (Unit) × (List ℕ)) (Shadow.Program × (Unit) ×
    (List ℕ)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, words, start))
  | some i1 =>
    let self1 ← curve.Program.begin self
    let i2 ← machine.T0
    let self2 ← curve.Program.scalar self1 i2 0
    let «at» ← Shadow.index start i1
    let self3 ← curve.Program.wmul self2 i2 machine.HALF
    let i3 ← curve.ECDH
    let (self4, words1, iter2, at1) ←
      if i1 = i3
      then
        do
        let i4 ← num (i &&& 255)
        let (p, s, i5) ←
          if i4 > 0
          then
            do
            let i6 ← num (i &&& 255)
            let w ← windows.Windows.new i6 self3.field.bits
            let self5 ← windows.Program.window_points self3 w
            let (at2, self6, words2) ← Shadow.save self5 words «at»
            let self7 ← windows.Program.window_sum self6 w
            let (at3, self8, words3) ← Shadow.save self7 words2 at2
            let self9 ← windows.Program.window_end self8 w
            let self10 ← curve.Program.coordinates self9 i2 false false false
            ok (self10, words3, at3)
          else
            if i1 = i3
            then
              do
              let i6 ← curve.ECDH_PREPARED
              let self5 ←
                curve.Program.multiple self3 once i2 (i1 = i6) (i1 =
                  curve.PUBLIC_KEY) false
              ok (self5, words, «at»)
            else
              do
              let i6 ← curve.ECDH_PREPARED
              let self5 ←
                curve.Program.multiple self3 secret i2 (i1 = i6) (i1 =
                  curve.PUBLIC_KEY) false
              ok (self5, words, «at»)
        ok (p, s, iter1, i5)
      else
        if i1 = i3
        then
          do
          let i4 ← curve.ECDH_PREPARED
          let self5 ←
            curve.Program.multiple self3 once i2 (i1 = i4) (i1 =
              curve.PUBLIC_KEY) false
          ok (self5, words, iter1, «at»)
        else
          do
          let i4 ← curve.ECDH_PREPARED
          let self5 ←
            curve.Program.multiple self3 secret i2 (i1 = i4) (i1 =
              curve.PUBLIC_KEY) false
          ok (self5, words, iter1, «at»)
    let self5 ← curve.Program.store self4 (i1 = curve.PUBLIC_KEY) 1
    let (i4, self6, words2) ← Shadow.save self5 words1 at1
    let i5 ← Shadow.add i1 1
    let a ← update start i5 i4
    ok (cont (iter2, self6, words2, a))
theorem curve.Program.write_programs_loop0.body.sim {t₀} (B : E.Blind) (i : Std.Usize) (secret : comb.Shape) (once : comb.Shape) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 22#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.Program.write_programs_loop0.body i secret once iter self words start) (curve.Program.write_programs_loop0.body (abs i) (abs secret) (abs once) (abs iter) (abs self) (abs words) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.Program.write_programs_loop0.body curve.Program.write_programs_loop0.body; sim

def curve.Program.write_programs_loop0
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (words : Unit) (secret : Shadow.Shape) (once : Shadow.Shape)
  (start : List ℕ) :
  M (Shadow.Program × (Unit) × (List ℕ))
  := do
  loop
    (fun (iter1, self1, words1, start1) =>
      curve.Program.write_programs_loop0.body i secret once iter1 self1 words1
      start1)
    (iter.end + 1) (iter, self, words, start)
theorem curve.Program.write_programs_loop0.sim {t₀} (B : E.Blind) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (words : Slice Std.U64) (secret : comb.Shape) (once : comb.Shape) (start : Std.Array Std.Usize 22#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.Program.write_programs_loop0 iter self i words secret once start) (curve.Program.write_programs_loop0 (abs iter) (abs self) (abs i) (abs words) (abs secret) (abs once) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.Program.write_programs_loop0 curve.Program.write_programs_loop0; sim

def machine.RR.steps : M ℕ := Shadow.add 8 1
def machine.RR : M ℕ := ok 9
unseal M in
theorem machine.RR.sim : Sim E w fastp.machine.RR machine.RR fun _ => w :=
  .use (x := machine.RR.steps) (by unfold fastp.machine.RR machine.RR.steps; sim) rfl fun _ => rfl

def machine.BASE.steps : M ℕ := do
  let i ← machine.CHORDBY
  let i1 ← Shadow.add i 4
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  Shadow.add i3 1
def machine.BASE : M ℕ := ok 31
unseal M in
theorem machine.BASE.sim : Sim E w fastp.machine.BASE machine.BASE fun _ => w :=
  .use (x := machine.BASE.steps) (by unfold fastp.machine.BASE machine.BASE.steps; sim) rfl fun _ => rfl

def curve.byte_of (code : ℕ) : M ℕ := do
  let i ← machine.BASE
  let i1 ← Shadow.sub code i
  let i2 ← below 4294967296 i1
  Shadow.add i2 2
theorem curve.byte_of.sim (code : Std.U64) :
    Sim E w (fastp.curve.byte_of code) (curve.byte_of (abs code)) fun _ => w := by
  unfold fastp.curve.byte_of curve.byte_of; sim

def machine.PAIR.steps : M ℕ := do
  let i ← machine.CHORDBY
  let i1 ← Shadow.add i 4
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  Shadow.add i6 1
def machine.PAIR : M ℕ := ok 34
unseal M in
theorem machine.PAIR.sim : Sim E w fastp.machine.PAIR machine.PAIR fun _ => w :=
  .use (x := machine.PAIR.steps) (by unfold fastp.machine.PAIR machine.PAIR.steps; sim) rfl fun _ => rfl

def machine.ASK.steps : M ℕ := do
  let i ← machine.CHORDBY
  let i1 ← Shadow.add i 4
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  Shadow.add i7 1
def machine.ASK : M ℕ := ok 35
unseal M in
theorem machine.ASK.sim : Sim E w fastp.machine.ASK machine.ASK fun _ => w :=
  .use (x := machine.ASK.steps) (by unfold fastp.machine.ASK machine.ASK.steps; sim) rfl fun _ => rfl

def curve.Program.ask
  (self : Shadow.Program) (code : ℕ) : M Shadow.Program := do
  let b ← Shadow.divides self.field
  if b
  then
    let i ← machine.PAIR
    let i1 ← num (Bool.toNat (code = i))
    let i2 ← Shadow.add 1 i1
    let i3 ← machine.ASK
    comb.Program.emit self i3 i2 0 0 0
  else ok self
theorem curve.Program.ask.sim {t₀} {d₀} (self : comb.Program) (code : Std.U64) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.ask self code) (curve.Program.ask (abs self) (abs code)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.ask curve.Program.ask; sim

def curve.POINT.steps : M ℕ := do
  let i ← machine.DIGITS_AT
  Shadow.div i machine.SLOT
def curve.POINT : M ℕ := ok 25
unseal M in
theorem curve.POINT.sim : Sim E w fastp.curve.POINT curve.POINT fun _ => w :=
  .use (x := curve.POINT.steps) (by unfold fastp.curve.POINT curve.POINT.steps; sim) rfl fun _ => rfl

def curve.Program.by_routine_loop0.body
  (i : ℕ) (order : List ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i1 ← Shadow.index order j
    let i2 ← Shadow.add i i1
    let i3 ← Shadow.add i i1
    let i4 ← machine.REDUCE
    let self1 ← curve.Program.word_op self i4 0 i2 i3 machine.P
    ok (cont (iter1, self1))
theorem curve.Program.by_routine_loop0.body.sim {t₀} {d₀} (i : Std.Usize) (order : Std.Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.by_routine_loop0.body i order iter self) (curve.Program.by_routine_loop0.body (abs i) (abs order) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.by_routine_loop0.body curve.Program.by_routine_loop0.body; sim

def curve.Program.by_routine_loop0
  (i : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (order : List ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.Program.by_routine_loop0.body i order iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.Program.by_routine_loop0.sim {t₀} {d₀} (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (order : Std.Array Std.Usize 3#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.by_routine_loop0 i iter self order) (curve.Program.by_routine_loop0 (abs i) (abs iter) (abs self) (abs order)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.by_routine_loop0 curve.Program.by_routine_loop0; sim

def curve.Program.by_routine_loop1.body
  (i : ℕ) (r : Shadow.Run) (order : List ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i1 ← Shadow.index order j
    if i1 < r.n
    then
      let r1 ← comb.Run.elem r i1
      let i2 ← Shadow.add i i1
      let self1 ← comb.Program.set self r1 i2
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))
theorem curve.Program.by_routine_loop1.body.sim {t₀} {d₀} (i : Std.Usize) (r : machine.Run) (order : Std.Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.by_routine_loop1.body i r order iter self) (curve.Program.by_routine_loop1.body (abs i) (abs r) (abs order) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.by_routine_loop1.body curve.Program.by_routine_loop1.body; sim

def curve.Program.by_routine_loop1
  (i : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (r : Shadow.Run) (order : List ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.Program.by_routine_loop1.body i r order iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.Program.by_routine_loop1.sim {t₀} {d₀} (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (r : machine.Run) (order : Std.Array Std.Usize 3#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.by_routine_loop1 i iter self r order) (curve.Program.by_routine_loop1 (abs i) (abs iter) (abs self) (abs r) (abs order)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.by_routine_loop1 curve.Program.by_routine_loop1; sim

def curve.HOM.steps : M ℕ := Shadow.add 0 1
def curve.HOM : M ℕ := ok 1
unseal M in
theorem curve.HOM.sim : Sim E w fastp.curve.HOM curve.HOM fun _ => w :=
  .use (x := curve.HOM.steps) (by unfold fastp.curve.HOM curve.HOM.steps; sim) rfl fun _ => rfl

def curve.JAC : ℕ := 0

def curve.Program.by_routine
  (self : Shadow.Program) (code : ℕ) (k : ℕ) (r : Shadow.Run) :
  M (ℕ × Shadow.Program)
  := do
  let i ← curve.byte_of code
  let i1 ← machine.WORK
  let i2 ← curve.POINT
  let self1 ← curve.Program.word_op self code i i1 k i2
  let self2 ←
    curve.Program.by_routine_loop0 i1 { start := 0, «end» := 3 }
      self1 ([ 0, 2, 1 ])
  let self3 ←
    curve.Program.by_routine_loop1 i1 { start := 0, «end» := 3 }
      self2 r ([ 0, 2, 1 ])
  let i3 ← machine.BASE
  if code = i3
  then
    let b ← Shadow.divides self3.field
    if b
    then let i4 ← curve.HOM
         ok (i4, self3)
    else ok (curve.JAC, self3)
  else ok (curve.JAC, self3)
theorem curve.Program.by_routine.sim {t₀} {d₀} (self : comb.Program) (code : Std.U64) (k : Std.Usize) (r : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.by_routine self code k r) (curve.Program.by_routine (abs self) (abs code) (abs k) (abs r)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.by_routine curve.Program.by_routine; sim

def machine.TIMES.steps : M ℕ := do
  let i ← machine.CHORDBY
  let i1 ← Shadow.add i 4
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  Shadow.add i4 1
def machine.TIMES : M ℕ := ok 32
unseal M in
theorem machine.TIMES.sim : Sim E w fastp.machine.TIMES machine.TIMES fun _ => w :=
  .use (x := machine.TIMES.steps) (by unfold fastp.machine.TIMES machine.TIMES.steps; sim) rfl fun _ => rfl

def curve.Program.divided
  (self : Shadow.Program) (code : ℕ) (k : ℕ) (division : ℕ) :
  M Shadow.Program
  := do
  let r ← comb.RESULT
  let z ← comb.Run.elem r 0
  let self1 ← curve.Program.ask self division
  let r1 ← comb.Run.slice r 0 0
  let (form, self2) ← curve.Program.by_routine self1 code k r1
  let i ← machine.WORK
  let i1 ← Shadow.add i 2
  let i2 ← machine.CHECK
  let self3 ← curve.Program.word_op self2 i2 0 0 i1 machine.P
  let self4 ←
    if form = curve.JAC
    then
      do
      let i3 ← Shadow.add i 2
      let self5 ← comb.Program.set self3 z i3
      let self6 ← comb.Program.sqr self5 z z
      let i4 ← Shadow.add i 2
      comb.Program.get self6 i4 z
    else ok self3
  let i3 ← machine.TIMES
  if code = i3
  then
    let r2 ← Shadow.run 1 15
    let r3 ← comb.NOUGHT
    let self5 ← comb.Program.mov self4 r2 r3
    let i4 ← machine.PAIR
    let self6 ←
      if division = i4
      then
        do
        let self7 ← curve.Program.wmul self5 k machine.HALF
        let i5 ← Shadow.add i 1
        let i6 ← machine.WADD
        let i7 ← machine.ZERO
        curve.Program.word_op self7 i6 0 i5 k i7
      else ok self5
    let i5 ← Shadow.add i 2
    let i6 ← machine.T0
    curve.Program.word_op self6 division 1 i6 i5 i
  else
    let r2 ← Shadow.run 1 8
    let r3 ← comb.NOUGHT
    let self5 ← comb.Program.mov self4 r2 r3
    let i4 ← machine.PAIR
    let self6 ←
      if division = i4
      then
        do
        let self7 ← curve.Program.wmul self5 k machine.HALF
        let i5 ← Shadow.add i 1
        let i6 ← machine.WADD
        let i7 ← machine.ZERO
        curve.Program.word_op self7 i6 0 i5 k i7
      else ok self5
    let i5 ← Shadow.add i 2
    let i6 ← machine.T0
    curve.Program.word_op self6 division 1 i6 i5 i
theorem curve.Program.divided.sim {t₀} {d₀} (self : comb.Program) (code : Std.U64) (k : Std.Usize) (division : Std.U64) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.divided self code k division) (curve.Program.divided (abs self) (abs code) (abs k) (abs division)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.divided curve.Program.divided; sim

def machine.DIVIDE.steps : M ℕ := do
  let i ← machine.CHORDBY
  let i1 ← Shadow.add i 4
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  Shadow.add i5 1
def machine.DIVIDE : M ℕ := ok 33
unseal M in
theorem machine.DIVIDE.sim : Sim E w fastp.machine.DIVIDE machine.DIVIDE fun _ => w :=
  .use (x := machine.DIVIDE.steps) (by unfold fastp.machine.DIVIDE machine.DIVIDE.steps; sim) rfl fun _ => rfl

def curve.Program.whole
  (self : Shadow.Program) (code : ℕ) (k : ℕ) (both : Bool) :
  M Shadow.Program
  := do
  if both
  then
    let i ← num (Bool.toNat true)
    let i1 ← Shadow.add 1 i
    let r ← comb.RESULT
    let r1 ← comb.Run.slice r 0 i1
    let z ← comb.Run.slice r 2 4
    let i2 ← machine.DIVIDE
    let self1 ← curve.Program.ask self i2
    let (form, self2) ← curve.Program.by_routine self1 code k r1
    let i3 ← machine.WORK
    let i4 ← Shadow.add i3 2
    let i5 ← machine.CHECK
    let self3 ← curve.Program.word_op self2 i5 0 0 i4 machine.P
    let i6 ← Shadow.add i3 2
    let i7 ← machine.T3
    let self4 ← comb.Program.invert self3 i7 i6 machine.P false
    let r2 ← comb.Run.elem z 1
    let self5 ← comb.Program.set self4 r2 i7
    let (self6, r3) ←
      if form = curve.JAC
      then
        do
        let r4 ← comb.Run.elem z 0
        let self7 ← comb.Program.sqr self5 r4 r2
        let self8 ← comb.Program.mul self7 r2 r2 r4
        let r5 ← comb.Run.slice z 0 r1.n
        let self9 ← comb.Program.mul self8 r1 r1 r5
        ok (self9, r1)
      else do
           let self7 ← comb.Program.mul self5 r1 r1 r2
           ok (self7, r1)
    let r4 ← comb.Run.elem r3 1
    let i8 ← machine.T1
    let self7 ← comb.Program.get self6 i8 r4
    let r5 ← comb.Run.elem r3 0
    let i9 ← machine.T0
    let self8 ← comb.Program.get self7 i9 r5
    let i10 ← machine.TIMES
    if code = i10
    then
      let r6 ← Shadow.run 1 15
      let r7 ← comb.NOUGHT
      comb.Program.mov self8 r6 r7
    else
      let r6 ← Shadow.run 1 8
      let r7 ← comb.NOUGHT
      comb.Program.mov self8 r6 r7
  else
    let b ← Shadow.divides self.field
    if b
    then let i ← machine.DIVIDE
         curve.Program.divided self code k i
    else
      let i ← num (Bool.toNat false)
      let i1 ← Shadow.add 1 i
      let r ← comb.RESULT
      let r1 ← comb.Run.slice r 0 i1
      let z ← comb.Run.slice r 2 4
      let i2 ← machine.DIVIDE
      let self1 ← curve.Program.ask self i2
      let (form, self2) ← curve.Program.by_routine self1 code k r1
      let i3 ← machine.WORK
      let i4 ← Shadow.add i3 2
      let i5 ← machine.CHECK
      let self3 ← curve.Program.word_op self2 i5 0 0 i4 machine.P
      let i6 ← Shadow.add i3 2
      let i7 ← machine.T3
      let self4 ← comb.Program.invert self3 i7 i6 machine.P false
      let r2 ← comb.Run.elem z 1
      let self5 ← comb.Program.set self4 r2 i7
      let (self6, r3) ←
        if form = curve.JAC
        then
          do
          let r4 ← comb.Run.elem z 0
          let self7 ← comb.Program.sqr self5 r4 r2
          let r5 ← comb.Run.slice z 0 r1.n
          let self8 ← comb.Program.mul self7 r1 r1 r5
          ok (self8, r1)
        else do
             let self7 ← comb.Program.mul self5 r1 r1 r2
             ok (self7, r1)
      let r4 ← comb.Run.elem r3 0
      let i8 ← machine.T0
      let self7 ← comb.Program.get self6 i8 r4
      let i9 ← machine.TIMES
      if code = i9
      then
        let r5 ← Shadow.run 1 15
        let r6 ← comb.NOUGHT
        comb.Program.mov self7 r5 r6
      else
        let r5 ← Shadow.run 1 8
        let r6 ← comb.NOUGHT
        comb.Program.mov self7 r5 r6
theorem curve.Program.whole.sim {t₀} {d₀} (self : comb.Program) (code : Std.U64) (k : Std.Usize) (both : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.whole self code k both) (curve.Program.whole (abs self) (abs code) (abs k) (abs both)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.whole curve.Program.whole; sim

def curve.Program.sign
  (self : Shadow.Program) (secret : Shadow.Shape) («by» : Bool) :
  M Shadow.Program
  := do
  let self1 ← curve.Program.begin self
  let i ← machine.T0
  let self2 ← curve.Program.scalar self1 i 0
  let i1 ← machine.RR
  let self3 ← curve.Program.wmul self2 i1 i
  let self4 ← curve.Program.scalar self3 i 1
  let (self5, pair) ←
    if «by»
    then do
         let pair1 ← Shadow.divides self4.field
         ok (self4, pair1)
    else ok (self4, false)
  let (s, w) ←
    if pair
    then do
         let i2 ← machine.T3
         ok (i2, i2)
    else do
         let i2 ← machine.T1
         ok (i2, machine.HALF)
  let «end» ←
    if «by»
    then do
         let i2 ← machine.BASE
         curve.byte_of i2
    else ok 1
  let self6 ←
    if pair
    then ok self5
    else curve.Program.wmul self5 machine.HALF i
  let (self7, by1) ←
    if pair
    then
      do
      let i2 ← machine.BASE
      let i3 ← machine.PAIR
      let self8 ← curve.Program.divided self6 i2 i i3
      ok (self8, «by»)
    else
      do
      let p ←
        if «by»
        then do
             let i2 ← machine.BASE
             curve.Program.whole self6 i2 i false
        else curve.Program.multiple self6 secret machine.HALF false false true
      ok (p, «by»)
  let i2 ← machine.REDUCE
  let self8 ← curve.Program.word_op self7 i2 0 i i machine.N
  let self9 ← curve.Program.wmul self8 i1 i
  let i3 ← machine.T2
  let self10 ← curve.Program.word_op self9 i2 0 i3 i3 machine.N
  let i4 ← machine.WADD
  let self11 ← curve.Program.word_op self10 i4 0 s i1 i3
  let self12 ← curve.Program.word_op self11 i2 0 s s machine.N
  let self13 ←
    if pair
    then ok self12
    else
      if by1
      then comb.Program.invert self12 machine.HALF machine.HALF machine.N false
      else ok self12
  let i5 ← machine.T1
  let self14 ← curve.Program.wmul self13 i5 w
  let i6 ← machine.CHECK
  let self15 ← curve.Program.word_op self14 i6 0 0 i machine.N
  let self16 ← curve.Program.word_op self15 i6 0 0 i5 machine.N
  curve.Program.store self16 true «end»
theorem curve.Program.sign.sim {t₀} {d₀} (self : comb.Program) (secret : comb.Shape) («by» : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.sign self secret «by») (curve.Program.sign (abs self) (abs secret) (abs «by»)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.sign curve.Program.sign; sim

def curve.SCALARS.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  Shadow.add i2 1
def curve.SCALARS : M ℕ := ok 4
unseal M in
theorem curve.SCALARS.sim : Sim E w fastp.curve.SCALARS curve.SCALARS fun _ => w :=
  .use (x := curve.SCALARS.steps) (by unfold fastp.curve.SCALARS curve.SCALARS.steps; sim) rfl fun _ => rfl

def curve.PREPARED.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  Shadow.add i3 1
def curve.PREPARED : M ℕ := ok 5
unseal M in
theorem curve.PREPARED.sim : Sim E w fastp.curve.PREPARED curve.PREPARED fun _ => w :=
  .use (x := curve.PREPARED.steps) (by unfold fastp.curve.PREPARED curve.PREPARED.steps; sim) rfl fun _ => rfl

def curve.PREPARED_SUM.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  Shadow.add i4 1
def curve.PREPARED_SUM : M ℕ := ok 6
unseal M in
theorem curve.PREPARED_SUM.sim : Sim E w fastp.curve.PREPARED_SUM curve.PREPARED_SUM fun _ => w :=
  .use (x := curve.PREPARED_SUM.steps) (by unfold fastp.curve.PREPARED_SUM curve.PREPARED_SUM.steps; sim) rfl fun _ => rfl

def curve.ONCE_BOTH.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  Shadow.add i5 1
def curve.ONCE_BOTH : M ℕ := ok 7
unseal M in
theorem curve.ONCE_BOTH.sim : Sim E w fastp.curve.ONCE_BOTH curve.ONCE_BOTH fun _ => w :=
  .use (x := curve.ONCE_BOTH.steps) (by unfold fastp.curve.ONCE_BOTH curve.ONCE_BOTH.steps; sim) rfl fun _ => rfl

def curve.ONCE_BOTH_SUM.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  Shadow.add i6 1
def curve.ONCE_BOTH_SUM : M ℕ := ok 8
unseal M in
theorem curve.ONCE_BOTH_SUM.sim : Sim E w fastp.curve.ONCE_BOTH_SUM curve.ONCE_BOTH_SUM fun _ => w :=
  .use (x := curve.ONCE_BOTH_SUM.steps) (by unfold fastp.curve.ONCE_BOTH_SUM curve.ONCE_BOTH_SUM.steps; sim) rfl fun _ => rfl

def curve.ONCE_KEY.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  Shadow.add i7 1
def curve.ONCE_KEY : M ℕ := ok 9
unseal M in
theorem curve.ONCE_KEY.sim : Sim E w fastp.curve.ONCE_KEY curve.ONCE_KEY fun _ => w :=
  .use (x := curve.ONCE_KEY.steps) (by unfold fastp.curve.ONCE_KEY curve.ONCE_KEY.steps; sim) rfl fun _ => rfl

def curve.ONCE_G.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  Shadow.add i8 1
def curve.ONCE_G : M ℕ := ok 10
unseal M in
theorem curve.ONCE_G.sim : Sim E w fastp.curve.ONCE_G curve.ONCE_G fun _ => w :=
  .use (x := curve.ONCE_G.steps) (by unfold fastp.curve.ONCE_G curve.ONCE_G.steps; sim) rfl fun _ => rfl

def comb.SECOND : M Shadow.Run := Shadow.run 6 4
theorem comb.SECOND.sim  :
    Sim E w (fastp.comb.SECOND ) (comb.SECOND ) fun _ => w := by
  unfold fastp.comb.SECOND comb.SECOND; sim

def curve.ONCE_G_SUM.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  Shadow.add i9 1
def curve.ONCE_G_SUM : M ℕ := ok 11
unseal M in
theorem curve.ONCE_G_SUM.sim : Sim E w fastp.curve.ONCE_G_SUM curve.ONCE_G_SUM fun _ => w :=
  .use (x := curve.ONCE_G_SUM.steps) (by unfold fastp.curve.ONCE_G_SUM curve.ONCE_G_SUM.steps; sim) rfl fun _ => rfl

def curve.Program.join_points (self : Shadow.Program) : M Shadow.Program := do
  let raised ← Shadow.run comb.FIRST 2
  let r ← comb.SECOND
  let r1 ← comb.Run.slice r 0 2
  let r2 ← comb.RESULT
  let r3 ← comb.Run.slice r2 2 4
  let self1 ← comb.Program.mul self raised r1 r3
  let r4 ← comb.Run.slice r2 0 2
  let r5 ← comb.Run.slice r2 0 2
  let r6 ← comb.Run.slice r 2 4
  let self2 ← comb.Program.mul self1 r4 r5 r6
  let r7 ← comb.Run.slice r2 2 4
  let r8 ← comb.Run.slice r2 2 4
  let r9 ← comb.Run.slice r 2 4
  let self3 ← comb.Program.mul self2 r7 r8 r9
  let r10 ← comb.Run.elem r2 2
  let i ← machine.T3
  let self4 ← comb.Program.get self3 i r10
  let i1 ← machine.CHECK
  let self5 ← curve.Program.word_op self4 i1 0 0 i machine.P
  let r11 ← comb.Run.elem r 0
  let r12 ← comb.Run.elem raised 1
  let r13 ← comb.Run.elem r2 1
  let self6 ← comb.Program.sub self5 r11 r12 r13
  let r14 ← comb.Run.elem r 0
  let i2 ← machine.T2
  let self7 ← comb.Program.get self6 i2 r14
  let r15 ← comb.Run.elem r2 0
  let r16 ← comb.Run.elem r2 1
  let r17 ← comb.Run.elem raised 0
  let i3 ← Shadow.add comb.FIRST 4
  let r18 ← comb.Run.elem r2 2
  let r19 ← comb.Run.elem r2 3
  let (_, self8) ←
    formulas.Program.level self7 i3 ([ r15, r16, r17, r12 ])
      ([ r18, r19 ]) 1
  let r20 ← comb.Run.elem r2 2
  comb.Program.get self8 i r20
theorem curve.Program.join_points.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.join_points self) (curve.Program.join_points (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.join_points curve.Program.join_points; sim

def curve.COMPARE.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  Shadow.add i10 1
def curve.COMPARE : M ℕ := ok 12
unseal M in
theorem curve.COMPARE.sim : Sim E w fastp.curve.COMPARE curve.COMPARE fun _ => w :=
  .use (x := curve.COMPARE.steps) (by unfold fastp.curve.COMPARE curve.COMPARE.steps; sim) rfl fun _ => rfl

def curve.ON_CURVE.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  Shadow.add i11 1
def curve.ON_CURVE : M ℕ := ok 13
unseal M in
theorem curve.ON_CURVE.sim : Sim E w fastp.curve.ON_CURVE curve.ON_CURVE fun _ => w :=
  .use (x := curve.ON_CURVE.steps) (by unfold fastp.curve.ON_CURVE curve.ON_CURVE.steps; sim) rfl fun _ => rfl

def comb.PLANE : M Shadow.Run := Shadow.run 16 16
theorem comb.PLANE.sim  :
    Sim E w (fastp.comb.PLANE ) (comb.PLANE ) fun _ => w := by
  unfold fastp.comb.PLANE comb.PLANE; sim

def formulas.Program.plane_enter
  (self : Shadow.Program) (f : ℕ) (p : Shadow.Run) (xn : Shadow.Run)
  (off : Shadow.Run) :
  M Shadow.Program
  := do
  let (a, self1, _) ←
    comb.Program.takes self f
      ([ 4, 4, 2 ])
  let u ← Shadow.index a 0
  let v ← Shadow.index a 1
  let LD ← Shadow.index a 2
  let x ← comb.Run.elem xn 0
  let n ← comb.Run.elem xn 1
  let L ← comb.Run.elem LD 0
  let D ← comb.Run.elem LD 1
  let a1 ←
    elems 4
      u
  let a2 ←
    elems 4
      v
  let u0 ← Shadow.index a1 0
  let u1 ← Shadow.index a1 1
  let u2 ← Shadow.index a1 2
  let u3 ← Shadow.index a1 3
  let v0 ← Shadow.index a2 0
  let v1 ← Shadow.index a2 1
  let v2 ← Shadow.index a2 2
  let v3 ← Shadow.index a2 3
  let r ← comb.Run.slice u 0 2
  let r1 ← comb.Run.slice xn 0 2
  let self2 ← comb.Program.sqr self1 r r1
  let r2 ← comb.UNITY
  let self3 ← comb.Program.sub self2 u0 u0 r2
  let self4 ← comb.Program.add self3 u2 u0 u0
  let self5 ← comb.Program.add self4 u2 u2 u0
  let self6 ← comb.Program.sub self5 u0 u0 r2
  let self7 ← comb.Program.sub self6 u0 u0 r2
  let self8 ← comb.Program.mov self7 u3 u1
  let self9 ← comb.Program.mov self8 off u1
  let self10 ← comb.Program.mov self9 L u2
  let r3 ← comb.Run.slice v 0 3
  let r4 ← comb.Run.slice u 0 3
  let self11 ← comb.Program.mov self10 r3 r4
  let self12 ← comb.Program.mov self11 v0 x
  let self13 ← comb.Program.add self12 v3 x x
  let self14 ← comb.Program.add self13 v3 v3 x
  let self15 ← comb.Program.mul self14 u u v
  let self16 ← comb.Program.add self15 u0 u0 u0
  let self17 ← comb.Program.sub self16 off off u0
  let self18 ← comb.Program.sub self17 off off u0
  let self19 ← comb.Program.sub self18 D u3 u2
  let self20 ← comb.Program.mov self19 v0 D
  let self21 ← comb.Program.mul self20 LD LD v0
  let self22 ← comb.Program.add self21 L L L
  let self23 ← comb.Program.sub self22 v2 L u1
  let self24 ← comb.Program.mov self23 v3 v2
  let self25 ← comb.Program.add self24 v1 v2 v2
  let self26 ← comb.Program.mov self25 u3 u1
  let self27 ← comb.Program.mov self26 u0 D
  let self28 ← comb.Program.add self27 u1 n n
  let self29 ← comb.Program.add self28 u1 u1 n
  let self30 ← comb.Program.mov self29 u2 v2
  comb.Program.mul self30 p u v
theorem formulas.Program.plane_enter.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (p : machine.Run) (xn : machine.Run) (off : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.plane_enter self f p xn off) (formulas.Program.plane_enter (abs self) (abs f) (abs p) (abs xn) (abs off)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.plane_enter formulas.Program.plane_enter; sim

def curve.ONCE_COMB.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  Shadow.add i12 1
def curve.ONCE_COMB : M ℕ := ok 14
unseal M in
theorem curve.ONCE_COMB.sim : Sim E w fastp.curve.ONCE_COMB curve.ONCE_COMB fun _ => w :=
  .use (x := curve.ONCE_COMB.steps) (by unfold fastp.curve.ONCE_COMB curve.ONCE_COMB.steps; sim) rfl fun _ => rfl

def comb.Shape.starts (self : Shadow.Shape) : M Bool := do
  if self.join = comb.FROM_START
  then ok true
  else ok (¬ self.secret)
theorem comb.Shape.starts.sim (self : comb.Shape) :
    Sim E w (fastp.comb.Shape.starts self) (comb.Shape.starts (abs self)) fun _ => w := by
  unfold fastp.comb.Shape.starts comb.Shape.starts; sim

def machine.TWICE.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  let i18 ← Shadow.add i17 1
  let i19 ← Shadow.add i18 1
  Shadow.add i19 1
def machine.TWICE : M ℕ := ok 21
unseal M in
theorem machine.TWICE.sim : Sim E w fastp.machine.TWICE machine.TWICE fun _ => w :=
  .use (x := machine.TWICE.steps) (by unfold fastp.machine.TWICE machine.TWICE.steps; sim) rfl fun _ => rfl

def formulas.Program.plane_double
  (self : Shadow.Program) (p : Shadow.Run) : M Shadow.Program := do
  let a ←
    elems 8
      p
  let s ← Shadow.index a 0
  let eta ← Shadow.index a 1
  let t ← Shadow.index a 2
  let h ← Shadow.index a 3
  let ee ← Shadow.index a 4
  let g ← Shadow.index a 5
  let u ← Shadow.index a 6
  let tt ← Shadow.index a 7
  let self1 ← comb.Program.sub self u h s
  let self2 ← comb.Program.sub self1 ee u t
  let self3 ← comb.Program.sqr self2 tt t
  let self4 ← comb.Program.sqr self3 u u
  let self5 ← comb.Program.mul self4 g s ee
  let self6 ← comb.Program.sqr self5 ee ee
  let self7 ← comb.Program.sub self6 u g u
  let self8 ← comb.Program.mul self7 h tt u
  let self9 ← comb.Program.mul self8 s ee g
  let self10 ← comb.Program.mul self9 eta eta u
  comb.Program.sqr self10 t u
theorem formulas.Program.plane_double.sim {t₀} {d₀} (self : comb.Program) (p : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.plane_double self p) (formulas.Program.plane_double (abs self) (abs p)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.plane_double formulas.Program.plane_double; sim

def comb.Program.twice
  (self : Shadow.Program) (n : ℕ) : M Shadow.Program := do
  let i ← machine.TWICE
  if self.field.last >= i
  then
    let r ← comb.PLANE
    let i1 ← comb.Program.at self r
    comb.Program.emit self i n i1 0 0
  else
    let i1 ← machine.REPEAT
    let self1 ← comb.Program.emit self i1 n 0 0 0
    let r ← comb.PLANE
    let r1 ← comb.Run.slice r 4 12
    let self2 ← formulas.Program.plane_double self1 r1
    let i2 ← machine.NEXT
    comb.Program.emit self2 i2 0 0 0 0
theorem comb.Program.twice.sim {t₀} {d₀} (self : comb.Program) (n : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.twice self n) (comb.Program.twice (abs self) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.twice comb.Program.twice; sim

def comb.Program.keep
  (self : Shadow.Program) (a : List Shadow.Run) (i : ℕ) :
  M Shadow.Program
  := do
  let x ← Shadow.index a 0
  let n ← Shadow.index a 1
  let z ← Shadow.index a 2
  let h ← Shadow.index a 3
  let r ← comb.Run.elem n i
  let r1 ← comb.PLANE
  let r2 ← comb.Run.elem r1 4
  let self1 ← comb.Program.mov self r r2
  let r3 ← comb.Run.elem z i
  let r4 ← comb.Run.elem r1 5
  let self2 ← comb.Program.mov self1 r3 r4
  let r5 ← comb.Run.elem x i
  let r6 ← comb.Run.elem r1 6
  let self3 ← comb.Program.mov self2 r5 r6
  let r7 ← comb.Run.elem h i
  let r8 ← comb.Run.elem r1 7
  comb.Program.mov self3 r7 r8
theorem comb.Program.keep.sim {t₀} {d₀} (self : comb.Program) (a : Std.Array machine.Run 4#usize) (i : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.keep self a i) (comb.Program.keep (abs self) (abs a) (abs i)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.keep comb.Program.keep; sim

def comb.ONCE_PLACE : List ℕ :=
  [ 2, 4, 0, 3, 5, 1 ]

def comb.Program.new_comb_loop0_loop0.body
  (r : Shadow.Run) (i : ℕ) (i1 : ℕ) (shifted : Shadow.Run)
  (m : ℕ) (teeth : ℕ) (started : Bool) (x : Shadow.Run)
  (n : Shadow.Run) (z : Shadow.Run) (h : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) (b : Bool) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × Bool)
    (Shadow.Program × Bool))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, b))
  | some v =>
    let (self1, iter2) ←
      if started
      then
        if v = 1
        then
          do
          let self2 ← comb.Program.twice self 1
          let self3 ←
            comb.Program.keep self2 ([ x, n, z, h ]) teeth
          let p ←
            if i > 1
            then do
                 let i2 ← Shadow.sub i 1
                 comb.Program.twice self3 i2
            else ok self3
          ok (p, iter1)
        else
          if i1 > 0
          then
            if m = 0
            then
              if v = 1
              then
                do
                let self2 ← comb.Program.twice self i1
                let r1 ← comb.Run.slice r 4 8
                let self3 ← comb.Program.mov self2 shifted r1
                let i2 ← Shadow.sub i i1
                let self4 ← comb.Program.twice self3 i2
                ok (self4, iter1)
              else
                if m > 0
                then do
                     let self2 ← comb.Program.twice self i
                     ok (self2, iter1)
                else
                  do
                  let p ←
                    if v > 0
                    then comb.Program.twice self i
                    else ok self
                  ok (p, iter1)
            else
              if m > 0
              then do
                   let self2 ← comb.Program.twice self i
                   ok (self2, iter1)
              else
                do
                let p ←
                  if v > 0
                  then comb.Program.twice self i
                  else ok self
                ok (p, iter1)
          else
            if m > 0
            then do
                 let self2 ← comb.Program.twice self i
                 ok (self2, iter1)
            else
              do
              let p ←
                if v > 0
                then comb.Program.twice self i
                else ok self
              ok (p, iter1)
      else
        if i1 > 0
        then
          if m = 0
          then
            if v = 1
            then
              do
              let self2 ← comb.Program.twice self i1
              let r1 ← comb.Run.slice r 4 8
              let self3 ← comb.Program.mov self2 shifted r1
              let i2 ← Shadow.sub i i1
              let self4 ← comb.Program.twice self3 i2
              ok (self4, iter1)
            else
              if m > 0
              then do
                   let self2 ← comb.Program.twice self i
                   ok (self2, iter1)
              else
                do
                let p ←
                  if v > 0
                  then comb.Program.twice self i
                  else ok self
                ok (p, iter1)
          else
            if m > 0
            then do
                 let self2 ← comb.Program.twice self i
                 ok (self2, iter1)
            else
              do
              let p ←
                if v > 0
                then comb.Program.twice self i
                else ok self
              ok (p, iter1)
        else
          if m > 0
          then do
               let self2 ← comb.Program.twice self i
               ok (self2, iter1)
          else
            do
            let p ← if v > 0
                    then comb.Program.twice self i
                    else ok self
            ok (p, iter1)
    if b
    then
      let v1 ← Shadow.index comb.ONCE_PLACE v
      let self2 ←
        comb.Program.keep self1 ([ x, n, z, h ]) v1
      ok (cont (iter2, self2, true))
    else
      let self2 ← comb.Program.keep self1 ([ x, n, z, h ]) v
      ok (cont (iter2, self2, false))
theorem comb.Program.new_comb_loop0_loop0.body.sim {t₀} {d₀} (r : machine.Run) (i : Std.Usize) (i1 : Std.Usize) (shifted : machine.Run) (m : Std.Usize) (teeth : Std.Usize) (started : Bool) (x : machine.Run) (n : machine.Run) (z : machine.Run) (h : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (b : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.new_comb_loop0_loop0.body r i i1 shifted m teeth started x n z h iter self b) (comb.Program.new_comb_loop0_loop0.body (abs r) (abs i) (abs i1) (abs shifted) (abs m) (abs teeth) (abs started) (abs x) (abs n) (abs z) (abs h) (abs iter) (abs self) (abs b)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.new_comb_loop0_loop0.body comb.Program.new_comb_loop0_loop0.body; sim

def comb.Program.new_comb_loop0_loop0
  (r : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (i : ℕ) (b : Bool) (i1 : ℕ)
  (shifted : Shadow.Run) (m : ℕ) (teeth : ℕ) (started : Bool)
  (x : Shadow.Run) (n : Shadow.Run) (z : Shadow.Run) (h : Shadow.Run) :
  M (Shadow.Program × Bool)
  := do
  loop
    (fun (iter1, self1, b1) => comb.Program.new_comb_loop0_loop0.body r i i1
      shifted m teeth started x n z h iter1 self1 b1)
    (iter.end + 1) (iter, self, b)
theorem comb.Program.new_comb_loop0_loop0.sim {t₀} {d₀} (r : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (b : Bool) (i1 : Std.Usize) (shifted : machine.Run) (m : Std.Usize) (teeth : Std.Usize) (started : Bool) (x : machine.Run) (n : machine.Run) (z : machine.Run) (h : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.new_comb_loop0_loop0 r iter self i b i1 shifted m teeth started x n z h) (comb.Program.new_comb_loop0_loop0 (abs r) (abs iter) (abs self) (abs i) (abs b) (abs i1) (abs shifted) (abs m) (abs teeth) (abs started) (abs x) (abs n) (abs z) (abs h)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.new_comb_loop0_loop0 comb.Program.new_comb_loop0_loop0; sim

def formulas.Program.plane_leave
  (self : Shadow.Program) (f : ℕ) (a : List Shadow.Run) :
  M Shadow.Program
  := do
  let x ← Shadow.index a 0
  let n ← Shadow.index a 1
  let z ← Shadow.index a 2
  let h ← Shadow.index a 3
  let (l, self1, _) ← Shadow.take self f x.n
  let self2 ← comb.Program.add self1 l h x
  let self3 ← comb.Program.mul self2 x x n
  let self4 ← comb.Program.mul self3 n n z
  let self5 ← comb.Program.sqr self4 z z
  let self6 ← comb.Program.mul self5 z z n
  let self7 ← comb.Program.add self6 x x x
  let self8 ← comb.Program.add self7 x x x
  let self9 ← comb.Program.mul self8 n h x
  let self10 ← comb.Program.sqr self9 h l
  let self11 ← comb.Program.add self10 x x h
  let self12 ← comb.Program.mul self11 l l n
  let self13 ← comb.Program.add self12 h l l
  let self14 ← comb.Program.add self13 l h l
  let self15 ← comb.Program.add self14 l l l
  let self16 ← comb.Program.sqr self15 h x
  let self17 ← comb.Program.sub self16 h h l
  let self18 ← comb.Program.mul self17 h h x
  let self19 ← comb.Program.add self18 x h h
  let self20 ← comb.Program.add self19 x x h
  comb.Program.add self20 n n n
theorem formulas.Program.plane_leave.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (a : Std.Array machine.Run 4#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.plane_leave self f a) (formulas.Program.plane_leave (abs self) (abs f) (abs a)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.plane_leave formulas.Program.plane_leave; sim

def formulas.Program.common
  (self : Shadow.Program) (f : ℕ) (x : Shadow.Run) (n : Shadow.Run)
  (z : Shadow.Run) (q : Shadow.Run) :
  M Shadow.Program
  := do
  let (l, self1, f1) ← Shadow.take self f x.n
  let F2 ← comb.Run.elem q 0
  let F3 ← comb.Run.elem q 1
  let k ← comb.Run.elem z 0
  let self2 ← formulas.Program.cofactors self1 f1 l F3 z
  let self3 ← comb.Program.add self2 z l l
  let self4 ← comb.Program.add self3 l l z
  let self5 ← comb.Program.sqr self4 F2 F3
  let self6 ← comb.Program.mul self5 F3 F3 F2
  let self7 ← comb.Program.sqr self6 z l
  let self8 ← comb.Program.mul self7 x x z
  let self9 ← comb.Program.mul self8 n n l
  let self10 ← comb.Program.add self9 k F2 F2
  let self11 ← comb.Program.add self10 k k F2
  let r ← comb.NOUGHT
  let self12 ← comb.Program.sub self11 k k r
  let r1 ← comb.Run.elem l 0
  let self13 ← comb.Program.add self12 r1 k k
  let self14 ← comb.Program.add self13 k k r1
  comb.Program.mul self14 n n k
theorem formulas.Program.common.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (x : machine.Run) (n : machine.Run) (z : machine.Run) (q : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.common self f x n z q) (formulas.Program.common (abs self) (abs f) (abs x) (abs n) (abs z) (abs q)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.common formulas.Program.common; sim

def comb.Program.once_table_loop0.body
  (t : List Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (f : ℕ) (v : List Shadow.Run)
  (halves : List Shadow.Run) :
  M (ControlFlow ((Range ℕ) × Shadow.Program ×
    ℕ × (List Shadow.Run) × (List Shadow.Run))
    (Shadow.Program × ℕ × (List Shadow.Run) × (List Shadow.Run)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, f, v, halves))
  | some i =>
    let (a, self1, f1) ←
      comb.Program.takes self f ([ 8, 16 ])
    let r ← Shadow.index a 0
    let r1 ← Shadow.index a 1
    let halves1 ← update halves i r
    let a1 ← update v i r1
    let r2 ← Shadow.index halves1 i
    let r3 ← comb.Run.slice r2 0 2
    let r4 ← Shadow.index t i
    let r5 ← comb.Run.slice r4 0 2
    let self2 ← comb.Program.mov self1 r3 r5
    ok (cont (iter1, self2, f1, a1, halves1))
theorem comb.Program.once_table_loop0.body.sim {t₀} {d₀} (t : Std.Array machine.Run 2#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (v : Std.Array machine.Run 2#usize) (halves : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table_loop0.body t iter self f v halves) (comb.Program.once_table_loop0.body (abs t) (abs iter) (abs self) (abs f) (abs v) (abs halves)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table_loop0.body comb.Program.once_table_loop0.body; sim

def comb.Program.once_table_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (f : ℕ) (t : List Shadow.Run)
  (v : List Shadow.Run) (halves : List Shadow.Run) :
  M (Shadow.Program × ℕ × (List Shadow.Run) × (List Shadow.Run))
  := do
  loop
    (fun (iter1, self1, f1, v1, halves1) => comb.Program.once_table_loop0.body
      t iter1 self1 f1 v1 halves1)
    (iter.end + 1) (iter, self, f, v, halves)
theorem comb.Program.once_table_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (t : Std.Array machine.Run 2#usize) (v : Std.Array machine.Run 2#usize) (halves : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table_loop0 iter self f t v halves) (comb.Program.once_table_loop0 (abs iter) (abs self) (abs f) (abs t) (abs v) (abs halves)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table_loop0 comb.Program.once_table_loop0; sim

def formulas.Program.grow_loop.body
  (f : ℕ) (g : ℕ) (i : ℕ) (i1 : ℕ)
  (n : Shadow.Run) (tx : Shadow.Run) (tn : Shadow.Run) (x2 : Shadow.Run)
  (n2 : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some v =>
    let k ← Shadow.shl g v
    let i2 ← Shadow.add v 1
    let next ← Shadow.mul g i2
    let r ← comb.Run.slice x2 0 k
    let i3 ← Shadow.mul g v
    let r1 ← comb.Run.slice tx i3 next
    let self1 ← comb.Program.mov self r r1
    let r2 ← comb.Run.slice n2 0 k
    let r3 ← comb.Run.slice tn i3 next
    let self2 ← comb.Program.mov self1 r2 r3
    let i4 ← Shadow.mul 2 k
    let r4 ← comb.Run.slice { «at» := i, n := i1 } 0 i4
    let r5 ← comb.Run.slice n 0 i4
    let r6 ← comb.Run.slice tx next tx.n
    let r7 ← comb.Run.slice tn next tn.n
    let (_, self3) ←
      formulas.Program.level self2 f ([ r4, r5, r, r2 ])
        ([ r6, r7 ]) 1
    ok (cont (iter1, self3))
theorem formulas.Program.grow_loop.body.sim {t₀} {d₀} (f : comb.Frame) (g : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (n : machine.Run) (tx : machine.Run) (tn : machine.Run) (x2 : machine.Run) (n2 : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.grow_loop.body f g i i1 n tx tn x2 n2 iter self) (formulas.Program.grow_loop.body (abs f) (abs g) (abs i) (abs i1) (abs n) (abs tx) (abs tn) (abs x2) (abs n2) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.grow_loop.body formulas.Program.grow_loop.body; sim

def formulas.Program.grow_loop
  (iter : Range ℕ) (self : Shadow.Program)
  (f : ℕ) (g : ℕ) (i : ℕ) (i1 : ℕ)
  (n : Shadow.Run) (tx : Shadow.Run) (tn : Shadow.Run) (x2 : Shadow.Run)
  (n2 : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => formulas.Program.grow_loop.body f g i i1 n tx tn x2
      n2 iter1 self1)
    (iter.end + 1) (iter, self)
theorem formulas.Program.grow_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (g : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (n : machine.Run) (tx : machine.Run) (tn : machine.Run) (x2 : machine.Run) (n2 : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.grow_loop iter self f g i i1 n tx tn x2 n2) (formulas.Program.grow_loop (abs iter) (abs self) (abs f) (abs g) (abs i) (abs i1) (abs n) (abs tx) (abs tn) (abs x2) (abs n2)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.grow_loop formulas.Program.grow_loop; sim

def formulas.Program.grow
  (self : Shadow.Program) (f : ℕ) (a : List Shadow.Run)
  (g : ℕ) (rows : ℕ) :
  M Shadow.Program
  := do
  let x ← Shadow.index a 0
  let n ← Shadow.index a 1
  let tx ← Shadow.index a 2
  let tn ← Shadow.index a 3
  let i ← Shadow.div x.n 2
  let a1 := List.replicate 2 i
  let (a2, self1, f1) ← comb.Program.takes self f a1
  let x2 ← Shadow.index a2 0
  let n2 ← Shadow.index a2 1
  formulas.Program.grow_loop { start := 0, «end» := rows } self1 f1 g
    x.at x.n n tx tn x2 n2
theorem formulas.Program.grow.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (a : Std.Array machine.Run 4#usize) (g : Std.Usize) (rows : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.formulas.Program.grow self f a g rows) (formulas.Program.grow (abs self) (abs f) (abs a) (abs g) (abs rows)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.formulas.Program.grow formulas.Program.grow; sim

def comb.Program.once_table_loop1_loop0.body
  (u : List Shadow.Run) (v : List Shadow.Run)
  (halves : List Shadow.Run) (i : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let r ← Shadow.index v i
    let i1 ← Shadow.mul 4 j
    let i2 ← Shadow.add i1 4
    let r1 ← comb.Run.slice r i1 i2
    let r2 ← Shadow.index halves i
    let i3 ← Shadow.mul 2 j
    let r3 ← comb.Run.elem r2 i3
    let self1 ← comb.Program.mov self r1 r3
    let r4 ← Shadow.index u i
    let r5 ← comb.Run.elem r4 j
    let i4 ← Shadow.add i3 1
    let r6 ← comb.Run.elem r2 i4
    let self2 ← comb.Program.mov self1 r5 r6
    ok (cont (iter1, self2))
theorem comb.Program.once_table_loop1_loop0.body.sim {t₀} {d₀} (u : Std.Array machine.Run 2#usize) (v : Std.Array machine.Run 2#usize) (halves : Std.Array machine.Run 2#usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table_loop1_loop0.body u v halves i iter self) (comb.Program.once_table_loop1_loop0.body (abs u) (abs v) (abs halves) (abs i) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table_loop1_loop0.body comb.Program.once_table_loop1_loop0.body; sim

def comb.Program.once_table_loop1_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (u : List Shadow.Run) (v : List Shadow.Run)
  (halves : List Shadow.Run) (i : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.once_table_loop1_loop0.body u v halves
      i iter1 self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.once_table_loop1_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (u : Std.Array machine.Run 2#usize) (v : Std.Array machine.Run 2#usize) (halves : Std.Array machine.Run 2#usize) (i : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table_loop1_loop0 iter self u v halves i) (comb.Program.once_table_loop1_loop0 (abs iter) (abs self) (abs u) (abs v) (abs halves) (abs i)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table_loop1_loop0 comb.Program.once_table_loop1_loop0; sim

def comb.Program.once_table_loop1.body
  (u : List Shadow.Run) (v : List Shadow.Run)
  (halves : List Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ←
      comb.Program.once_table_loop1_loop0
        { start := 0, «end» := 4 } self u v halves i
    let r ← Shadow.index u i
    let r1 ← comb.Run.slice r 4 8
    let r2 ← comb.Run.slice r 0 4
    let self2 ← comb.Program.mov self1 r1 r2
    let r3 ← comb.Run.slice r 8 16
    let r4 ← comb.Run.slice r 0 8
    let self3 ← comb.Program.mov self2 r3 r4
    ok (cont (iter1, self3))
theorem comb.Program.once_table_loop1.body.sim {t₀} {d₀} (u : Std.Array machine.Run 2#usize) (v : Std.Array machine.Run 2#usize) (halves : Std.Array machine.Run 2#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table_loop1.body u v halves iter self) (comb.Program.once_table_loop1.body (abs u) (abs v) (abs halves) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table_loop1.body comb.Program.once_table_loop1.body; sim

def comb.Program.once_table_loop1
  (iter : Range ℕ) (self : Shadow.Program)
  (u : List Shadow.Run) (v : List Shadow.Run)
  (halves : List Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.once_table_loop1.body u v halves iter1
      self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.once_table_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (u : Std.Array machine.Run 2#usize) (v : Std.Array machine.Run 2#usize) (halves : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table_loop1 iter self u v halves) (comb.Program.once_table_loop1 (abs iter) (abs self) (abs u) (abs v) (abs halves)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table_loop1 comb.Program.once_table_loop1; sim

def comb.Program.once_table_loop2.body
  (t : List Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← comb.START
    let r1 ← comb.Run.elem r i
    let r2 ← Shadow.index t i
    let r3 ← comb.Run.elem r2 6
    let self1 ← comb.Program.mov self r1 r3
    let r4 ← comb.SCALE
    let r5 ← comb.Run.elem r4 i
    let r6 ← comb.Run.elem r2 7
    let self2 ← comb.Program.mov self1 r5 r6
    ok (cont (iter1, self2))
theorem comb.Program.once_table_loop2.body.sim {t₀} {d₀} (t : Std.Array machine.Run 2#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table_loop2.body t iter self) (comb.Program.once_table_loop2.body (abs t) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table_loop2.body comb.Program.once_table_loop2.body; sim

def comb.Program.once_table_loop2
  (iter : Range ℕ) (self : Shadow.Program)
  (t : List Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.once_table_loop2.body t iter1 self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.once_table_loop2.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (t : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table_loop2 iter self t) (comb.Program.once_table_loop2 (abs iter) (abs self) (abs t)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table_loop2 comb.Program.once_table_loop2; sim

def comb.Program.once_table
  (self : Shadow.Program) (f : ℕ) (t : List Shadow.Run) :
  M (ℕ × Shadow.Program)
  := do
  let (points, self1, f1) ← Shadow.take self f 64
  let r ← comb.Run.slice points 0 32
  let r1 ← comb.Run.slice points 32 64
  let r2 ← comb.NONE
  let v := List.replicate 2 r2
  let halves := List.replicate 2 r2
  let (self2, f2, v1, halves1) ←
    comb.Program.once_table_loop0 { start := 0, «end» := 2 } self1
      f1 t v halves
  let r3 ← Shadow.index halves1 0
  let r4 ← Shadow.index halves1 1
  let r5 ← Shadow.index t 0
  let r6 ← comb.Run.slice r5 2 8
  let r7 ← Shadow.index t 1
  let r8 ← comb.Run.slice r7 2 8
  let self3 ←
    formulas.Program.grow self2 f2 ([ r3, r4, r6, r8 ])
      2 2
  let self4 ←
    comb.Program.once_table_loop1 { start := 0, «end» := 2 } self3
      ([ r, r1 ]) v1 halves1
  let r9 ← Shadow.index ([ r, r1 ]) 0
  let r10 ← Shadow.index ([ r, r1 ]) 1
  let r11 ← Shadow.index v1 0
  let r12 ← Shadow.index v1 1
  let r13 ← Shadow.index t 0
  let r14 ← comb.Run.slice r13 6 8
  let r15 ← Shadow.index t 1
  let r16 ← comb.Run.slice r15 6 8
  let (_, self5) ←
    formulas.Program.level self4 f2 ([ r9, r10, r11, r12 ])
      ([ r14, r16 ]) 1
  let self6 ←
    comb.Program.once_table_loop2 { start := 0, «end» := 2 } self5
      t
  ok (points.at, self6)
theorem comb.Program.once_table.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (t : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_table self f t) (comb.Program.once_table (abs self) (abs f) (abs t)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_table comb.Program.once_table; sim

def comb.Program.once_from
  (self : Shadow.Program) (f : ℕ) (a : List Shadow.Run)
  (above : Shadow.Run) :
  M (ℕ × Shadow.Program)
  := do
  let x ← Shadow.index a 0
  let n ← Shadow.index a 1
  let z ← Shadow.index a 2
  let h ← Shadow.index a 3
  let r ← comb.Run.slice x 0 7
  let r1 ← comb.Run.slice n 0 7
  let r2 ← comb.Run.slice z 0 7
  let r3 ← comb.Run.slice h 0 7
  let self1 ←
    formulas.Program.plane_leave self f ([ r, r1, r2, r3 ])
  let r4 ← comb.Run.elem x 7
  let r5 ← comb.NOUGHT
  let self2 ← comb.Program.mov self1 r4 r5
  let r6 ← comb.Run.elem n 7
  let self3 ← comb.Program.mov self2 r6 r5
  let r7 ← comb.Run.elem z 7
  let i ← machine.T2
  let self4 ← comb.Program.set self3 r7 i
  let self5 ← formulas.Program.common self4 f x n z above
  let r8 ← comb.Run.elem above 0
  let self6 ← comb.Program.mov self5 r4 r8
  let r9 ← comb.Run.elem above 1
  let self7 ← comb.Program.mov self6 r6 r9
  comb.Program.once_table self7 f ([ x, n ])
theorem comb.Program.once_from.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (a : Std.Array machine.Run 4#usize) (above : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.once_from self f a above) (comb.Program.once_from (abs self) (abs f) (abs a) (abs above)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.once_from comb.Program.once_from; sim

def comb.Program.kept_table_loop0.body
  (t : List Shadow.Run) (z : Shadow.Run) (top : ℕ)
  (low : ℕ) (high : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) (f : ℕ) (rows : List Shadow.Run)
  (heads : List Shadow.Run) (points : List Shadow.Run)
  (copies : List Shadow.Run) :
  M (ControlFlow ((Range ℕ) × Shadow.Program ×
    ℕ × (List Shadow.Run) × (List Shadow.Run) ×
    (List Shadow.Run) × (List Shadow.Run)) (Shadow.Program ×
    ℕ × (List Shadow.Run) × (List Shadow.Run) ×
    (List Shadow.Run) × (List Shadow.Run)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, f, rows, heads, points, copies))
  | some i =>
    let i1 ← Shadow.add top 1
    let i2 ← Shadow.shl 1 high
    let i3 ← Shadow.shl 1 low
    let i4 ← Shadow.add low 1
    let (a, self1, f1) ←
      comb.Program.takes self f ([ i1, i2, i3, i4 ])
    let r ← Shadow.index a 0
    let r1 ← Shadow.index a 1
    let r2 ← Shadow.index a 2
    let r3 ← Shadow.index a 3
    let rows1 ← update rows i r
    let heads1 ← update heads i r1
    let a1 ← update points i r2
    let a2 ← update copies i r3
    let r4 ← Shadow.index rows1 i
    let r5 ← comb.Run.slice r4 0 high
    let r6 ← Shadow.index t i
    let r7 ← comb.Run.slice r6 low top
    let self2 ← comb.Program.mov self1 r5 r7
    let r8 ← comb.Run.slice r4 high top
    let r9 ← comb.Run.slice r6 0 low
    let self3 ← comb.Program.mov self2 r8 r9
    let r10 ← comb.Run.elem r4 top
    let r11 ← comb.Run.elem z i
    let self4 ← comb.Program.mov self3 r10 r11
    let r12 ← Shadow.index heads1 i
    let r13 ← comb.Run.elem r12 0
    let r14 ← comb.Run.elem r6 top
    let self5 ← comb.Program.mov self4 r13 r14
    ok (cont (iter1, self5, f1, rows1, heads1, a1, a2))
theorem comb.Program.kept_table_loop0.body.sim {t₀} {d₀} (t : Std.Array machine.Run 2#usize) (z : machine.Run) (top : Std.Usize) (low : Std.Usize) (high : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (rows : Std.Array machine.Run 2#usize) (heads : Std.Array machine.Run 2#usize) (points : Std.Array machine.Run 2#usize) (copies : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.kept_table_loop0.body t z top low high iter self f rows heads points copies) (comb.Program.kept_table_loop0.body (abs t) (abs z) (abs top) (abs low) (abs high) (abs iter) (abs self) (abs f) (abs rows) (abs heads) (abs points) (abs copies)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop0.body comb.Program.kept_table_loop0.body; sim

def comb.Program.kept_table_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (f : ℕ) (t : List Shadow.Run) (z : Shadow.Run)
  (top : ℕ) (low : ℕ) (high : ℕ)
  (rows : List Shadow.Run) (heads : List Shadow.Run)
  (points : List Shadow.Run) (copies : List Shadow.Run) :
  M (Shadow.Program × ℕ × (List Shadow.Run) × (List Shadow.Run) × (List Shadow.Run) × (List Shadow.Run))
  := do
  loop
    (fun (iter1, self1, f1, rows1, heads1, points1, copies1) =>
      comb.Program.kept_table_loop0.body t z top low high iter1 self1 f1 rows1
      heads1 points1 copies1)
    (iter.end + 1) (iter, self, f, rows, heads, points, copies)
theorem comb.Program.kept_table_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (t : Std.Array machine.Run 2#usize) (z : machine.Run) (top : Std.Usize) (low : Std.Usize) (high : Std.Usize) (rows : Std.Array machine.Run 2#usize) (heads : Std.Array machine.Run 2#usize) (points : Std.Array machine.Run 2#usize) (copies : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.kept_table_loop0 iter self f t z top low high rows heads points copies) (comb.Program.kept_table_loop0 (abs iter) (abs self) (abs f) (abs t) (abs z) (abs top) (abs low) (abs high) (abs rows) (abs heads) (abs points) (abs copies)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop0 comb.Program.kept_table_loop0; sim

def comb.Program.kept_table_loop1_loop0.body
  (top : ℕ) (high : ℕ) (rows : List Shadow.Run)
  (heads : List Shadow.Run) (points : List Shadow.Run)
  (copies : List Shadow.Run) (j : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← Shadow.index points i
    let r1 ← comb.Run.elem r 0
    let r2 ← Shadow.index heads i
    let r3 ← comb.Run.elem r2 j
    let self1 ← comb.Program.mov self r1 r3
    let r4 ← Shadow.index copies i
    let r5 ← Shadow.index rows i
    let i1 ← Shadow.add top 1
    let r6 ← comb.Run.slice r5 high i1
    let self2 ← comb.Program.mov self1 r4 r6
    ok (cont (iter1, self2))
theorem comb.Program.kept_table_loop1_loop0.body.sim {t₀} {d₀} (top : Std.Usize) (high : Std.Usize) (rows : Std.Array machine.Run 2#usize) (heads : Std.Array machine.Run 2#usize) (points : Std.Array machine.Run 2#usize) (copies : Std.Array machine.Run 2#usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.kept_table_loop1_loop0.body top high rows heads points copies j iter self) (comb.Program.kept_table_loop1_loop0.body (abs top) (abs high) (abs rows) (abs heads) (abs points) (abs copies) (abs j) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop1_loop0.body comb.Program.kept_table_loop1_loop0.body; sim

def comb.Program.kept_table_loop1_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (top : ℕ) (high : ℕ) (rows : List Shadow.Run)
  (heads : List Shadow.Run) (points : List Shadow.Run)
  (copies : List Shadow.Run) (j : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.kept_table_loop1_loop0.body top high
      rows heads points copies j iter1 self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.kept_table_loop1_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (top : Std.Usize) (high : Std.Usize) (rows : Std.Array machine.Run 2#usize) (heads : Std.Array machine.Run 2#usize) (points : Std.Array machine.Run 2#usize) (copies : Std.Array machine.Run 2#usize) (j : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.kept_table_loop1_loop0 iter self top high rows heads points copies j) (comb.Program.kept_table_loop1_loop0 (abs iter) (abs self) (abs top) (abs high) (abs rows) (abs heads) (abs points) (abs copies) (abs j)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop1_loop0 comb.Program.kept_table_loop1_loop0; sim

def comb.Program.kept_table_loop1_loop1.body
  (low : ℕ) (copies : List Shadow.Run) (above : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← comb.Run.elem above i
    let r1 ← Shadow.index copies i
    let r2 ← comb.Run.elem r1 low
    let self1 ← comb.Program.mov self r r2
    ok (cont (iter1, self1))
theorem comb.Program.kept_table_loop1_loop1.body.sim {t₀} {d₀} (low : Std.Usize) (copies : Std.Array machine.Run 2#usize) (above : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.kept_table_loop1_loop1.body low copies above iter self) (comb.Program.kept_table_loop1_loop1.body (abs low) (abs copies) (abs above) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop1_loop1.body comb.Program.kept_table_loop1_loop1.body; sim

def comb.Program.kept_table_loop1_loop1
  (iter : Range ℕ) (self : Shadow.Program)
  (low : ℕ) (copies : List Shadow.Run) (above : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => comb.Program.kept_table_loop1_loop1.body low copies
      above iter1 self1)
    (iter.end + 1) (iter, self)
theorem comb.Program.kept_table_loop1_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (low : Std.Usize) (copies : Std.Array machine.Run 2#usize) (above : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.kept_table_loop1_loop1 iter self low copies above) (comb.Program.kept_table_loop1_loop1 (abs iter) (abs self) (abs low) (abs copies) (abs above)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop1_loop1 comb.Program.kept_table_loop1_loop1; sim

def comb.from_ends (k : ℕ) (n : ℕ) : M ℕ := do
  let i ← Shadow.rem k 2
  if i = 1
  then let i1 ← Shadow.sub n 1
       let i2 ← Shadow.div k 2
       Shadow.sub i1 i2
  else Shadow.div k 2
theorem comb.from_ends.sim (k : Std.Usize) (n : Std.Usize) :
    Sim E w (fastp.comb.from_ends k n) (comb.from_ends (abs k) (abs n)) fun _ => w := by
  unfold fastp.comb.from_ends comb.from_ends; sim

def comb.Field.write_entry
  (self : Shadow.Field) (memory : Unit) (s : Shadow.Shape)
  (tables : Unit) (a : List ℕ) :
  M (Unit)
  := do
  let m ← Shadow.index a 0
  let index ← Shadow.index a 1
  let x ← Shadow.index a 2
  let n ← Shadow.index a 3
  let r ← Shadow.run x 1
  let r1 ← Shadow.run n 1
  let i ← Shadow.index s.at m
  let i1 ← comb.Field.entries self s m
  let u ← Shadow.table r r1 [i, index, i1, s.secret.toNat]
  ok u
theorem comb.Field.write_entry.sim {d₀} (self : field.Field) (memory : machine.Memory) (s : comb.Shape) (tables : Slice Std.U64) (a : Std.Array Std.Usize 4#usize) :
    Sim E ⟨memory, self, tables.val, d₀⟩ (fastp.comb.Field.write_entry self memory s tables a) (comb.Field.write_entry (abs self) (abs memory) (abs s) (abs tables) (abs a)) (upd false ⟨memory, self, tables.val, d₀⟩) := by
  unfold fastp.comb.Field.write_entry comb.Field.write_entry; sim
  refine .peel (comb.Field.entries.sim _ _ _) fun _ e => ?_
  exact table.sim (g := .ok) _ _ _ _ _ _ _ (fun _ _ q => by simp only [q, e, bind_tc_ok, uncurry]; rfl) fun _ => .ok rfl rfl

def comb.Program.kept_table_loop1_loop2.body
  (self : Shadow.Program) (s : Shadow.Shape) (m : ℕ) (top : ℕ)
  (low : ℕ) (points : List Shadow.Run) (j : ℕ)
  (iter : Range ℕ) (tables : Unit) :
  M (ControlFlow ((Range ℕ) × (Unit))
    (Shadow.Program × (Unit)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, tables))
  | some k =>
    let i ← Shadow.shl 1 low
    let i1 ← comb.from_ends k i
    let i2 ← Shadow.shl 1 top
    let i3 ← Shadow.sub i2 1
    let i4 ← Shadow.shl j low
    let i5 ← num (i4 ||| i1)
    let index ← Shadow.sub i3 i5
    let r ← Shadow.index points 0
    let i6 ← Shadow.add r.at i1
    let r1 ← Shadow.index points 1
    let i7 ← Shadow.add r1.at i1
    let tables1 ←
      comb.Field.write_entry self.field self.m s tables
        ([ m, index, i6, i7 ])
    ok (cont (iter1, tables1))
theorem comb.Program.kept_table_loop1_loop2.body.sim {d₀} (self : comb.Program) (s : comb.Shape) (m : Std.Usize) (top : Std.Usize) (low : Std.Usize) (points : Std.Array machine.Run 2#usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (tables : Slice Std.U64) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.kept_table_loop1_loop2.body self s m top low points j iter tables) (comb.Program.kept_table_loop1_loop2.body (abs self) (abs s) (abs m) (abs top) (abs low) (abs points) (abs j) (abs iter) (abs tables)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop1_loop2.body comb.Program.kept_table_loop1_loop2.body; sim

def comb.Program.kept_table_loop1_loop2
  (iter : Range ℕ) (self : Shadow.Program)
  (s : Shadow.Shape) (tables : Unit) (m : ℕ) (top : ℕ)
  (low : ℕ) (points : List Shadow.Run) (j : ℕ) :
  M (Shadow.Program × (Unit))
  := do
  loop
    (fun (iter1, tables1) => comb.Program.kept_table_loop1_loop2.body self s m
      top low points j iter1 tables1)
    (iter.end + 1) (iter, tables)
theorem comb.Program.kept_table_loop1_loop2.sim {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (s : comb.Shape) (tables : Slice Std.U64) (m : Std.Usize) (top : Std.Usize) (low : Std.Usize) (points : Std.Array machine.Run 2#usize) (j : Std.Usize) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.kept_table_loop1_loop2 iter self s tables m top low points j) (comb.Program.kept_table_loop1_loop2 (abs iter) (abs self) (abs s) (abs tables) (abs m) (abs top) (abs low) (abs points) (abs j)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop1_loop2 comb.Program.kept_table_loop1_loop2; sim

def comb.Program.kept_table_loop1.body
  (f : ℕ) (s : Shadow.Shape) (m : ℕ) (blind : Bool)
  (top : ℕ) (low : ℕ) (high : ℕ)
  (rows : List Shadow.Run) (heads : List Shadow.Run)
  (points : List Shadow.Run) (copies : List Shadow.Run)
  (above : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (tables : Unit) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × (Unit)) (Shadow.Program × (Unit)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, tables))
  | some j =>
    let self1 ←
      comb.Program.kept_table_loop1_loop0
        { start := 0, «end» := 2 } self top high rows heads points
        copies j
    let r ← Shadow.index points 0
    let r1 ← Shadow.index points 1
    let r2 ← Shadow.index copies 0
    let r3 ← Shadow.index copies 1
    let self2 ←
      formulas.Program.grow self1 f ([ r, r1, r2, r3 ])
        1 low
    let self3 ←
      comb.Program.kept_table_loop1_loop1
        { start := 0, «end» := 2 } self2 low copies above
    let r4 ← Shadow.index points 0
    let r5 ← Shadow.index points 1
    let self4 ← comb.Program.affine self3 r4 r5 above true
    let self5 ← if blind
                then comb.Program.over_scale self4 r4 r5
                else ok self4
    let self6 ← Shadow.flush self5
    let i ← Shadow.shl 1 low
    let (self7, tables1) ←
      comb.Program.kept_table_loop1_loop2 { start := 0, «end» := i }
        self6 s tables m top low points j
    ok (cont (iter1, self7, tables1))
theorem comb.Program.kept_table_loop1.body.sim {d₀} (f : comb.Frame) (s : comb.Shape) (m : Std.Usize) (blind : Bool) (top : Std.Usize) (low : Std.Usize) (high : Std.Usize) (rows : Std.Array machine.Run 2#usize) (heads : Std.Array machine.Run 2#usize) (points : Std.Array machine.Run 2#usize) (copies : Std.Array machine.Run 2#usize) (above : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (tables : Slice Std.U64) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.kept_table_loop1.body f s m blind top low high rows heads points copies above iter self tables) (comb.Program.kept_table_loop1.body (abs f) (abs s) (abs m) (abs blind) (abs top) (abs low) (abs high) (abs rows) (abs heads) (abs points) (abs copies) (abs above) (abs iter) (abs self) (abs tables)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop1.body comb.Program.kept_table_loop1.body; sim

def comb.Program.kept_table_loop1
  (iter : Range ℕ) (self : Shadow.Program)
  (f : ℕ) (s : Shadow.Shape) (tables : Unit) (m : ℕ)
  (blind : Bool) (top : ℕ) (low : ℕ) (high : ℕ)
  (rows : List Shadow.Run) (heads : List Shadow.Run)
  (points : List Shadow.Run) (copies : List Shadow.Run)
  (above : Shadow.Run) :
  M (Shadow.Program × (Unit))
  := do
  loop
    (fun (iter1, self1, tables1) => comb.Program.kept_table_loop1.body f s m
      blind top low high rows heads points copies above iter1 self1 tables1)
    (iter.end + 1) (iter, self, tables)
theorem comb.Program.kept_table_loop1.sim {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (s : comb.Shape) (tables : Slice Std.U64) (m : Std.Usize) (blind : Bool) (top : Std.Usize) (low : Std.Usize) (high : Std.Usize) (rows : Std.Array machine.Run 2#usize) (heads : Std.Array machine.Run 2#usize) (points : Std.Array machine.Run 2#usize) (copies : Std.Array machine.Run 2#usize) (above : machine.Run) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.kept_table_loop1 iter self f s tables m blind top low high rows heads points copies above) (comb.Program.kept_table_loop1 (abs iter) (abs self) (abs f) (abs s) (abs tables) (abs m) (abs blind) (abs top) (abs low) (abs high) (abs rows) (abs heads) (abs points) (abs copies) (abs above)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.kept_table_loop1 comb.Program.kept_table_loop1; sim

def comb.Program.kept_table
  (self : Shadow.Program) (f : ℕ) (s : Shadow.Shape)
  (tables : Unit) (m : ℕ) (t : List Shadow.Run)
  (z : Shadow.Run) (blind : Bool) :
  M (Shadow.Program × (Unit))
  := do
  let r ← Shadow.index t 0
  let top ← Shadow.sub r.n 1
  let low ← num (min top 5)
  let high ← Shadow.sub top low
  let r1 ← comb.NONE
  let rows := List.replicate 2 r1
  let heads := List.replicate 2 r1
  let points := List.replicate 2 r1
  let copies := List.replicate 2 r1
  let (self1, f1, rows1, heads1, points1, copies1) ←
    comb.Program.kept_table_loop0 { start := 0, «end» := 2 } self f
      t z top low high rows heads points copies
  let (above, self2, f2) ← Shadow.take self1 f1 2
  let r2 ← Shadow.index heads1 0
  let r3 ← Shadow.index heads1 1
  let r4 ← Shadow.index rows1 0
  let r5 ← Shadow.index rows1 1
  let self3 ←
    formulas.Program.grow self2 f2 ([ r2, r3, r4, r5 ])
      1 high
  let i ← Shadow.shl 1 high
  comb.Program.kept_table_loop1 { start := 0, «end» := i } self3 f2 s
    tables m blind top low high rows1 heads1 points1 copies1 above
theorem comb.Program.kept_table.sim {d₀} (self : comb.Program) (f : comb.Frame) (s : comb.Shape) (tables : Slice Std.U64) (m : Std.Usize) (t : Std.Array machine.Run 2#usize) (z : machine.Run) (blind : Bool) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.kept_table self f s tables m t z blind) (comb.Program.kept_table (abs self) (abs f) (abs s) (abs tables) (abs m) (abs t) (abs z) (abs blind)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.kept_table comb.Program.kept_table; sim

def comb.Program.kept_start_loop.body
  (m : Unit) (f : Shadow.Field) (i : ℕ) (i1 : ℕ)
  (i2 : ℕ) (b : Bool) (i3 : ℕ) (b1 : Bool) (i4 : ℕ)
  (a : List ℕ) (i5 : ℕ) (i6 : ℕ)
  (x : Shadow.Run) (n : Shadow.Run) (iter : Range ℕ)
  (tables : Unit) :
  M (ControlFlow ((Range ℕ) × (Unit))
    (Unit))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done tables)
  | some i7 =>
    let tables1 ←
      comb.Field.write_entry f m
        {
          columns := i,
          teeth := i1,
          count := i2,
          secret := b,
          sides := i3,
          once := b1,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } tables ([ i2, i7, x.at, n.at ])
    ok (cont (iter1, tables1))
theorem comb.Program.kept_start_loop.body.sim {d₀} (m : machine.Memory) (f : field.Field) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (b1 : Bool) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (x : machine.Run) (n : machine.Run) (iter : core.ops.range.Range Std.Usize) (tables : Slice Std.U64) :
    Sim E ⟨m, f, tables.val, d₀⟩ (fastp.comb.Program.kept_start_loop.body m f i i1 i2 b i3 b1 i4 a i5 i6 x n iter tables) (comb.Program.kept_start_loop.body (abs m) (abs f) (abs i) (abs i1) (abs i2) (abs b) (abs i3) (abs b1) (abs i4) (abs a) (abs i5) (abs i6) (abs x) (abs n) (abs iter) (abs tables)) (upd false ⟨m, f, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.kept_start_loop.body comb.Program.kept_start_loop.body; sim

def comb.Program.kept_start_loop
  (iter : Range ℕ) (m : Unit)
  (f : Shadow.Field) (i : ℕ) (i1 : ℕ) (i2 : ℕ)
  (b : Bool) (i3 : ℕ) (b1 : Bool) (i4 : ℕ)
  (a : List ℕ) (i5 : ℕ) (i6 : ℕ)
  (tables : Unit) (x : Shadow.Run) (n : Shadow.Run) :
  M (Unit)
  := do
  loop
    (fun (iter1, tables1) => comb.Program.kept_start_loop.body m f i i1 i2 b i3
      b1 i4 a i5 i6 x n iter1 tables1)
    (iter.end + 1) (iter, tables)
theorem comb.Program.kept_start_loop.sim {d₀} (iter : core.ops.range.Range Std.Usize) (m : machine.Memory) (f : field.Field) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (b1 : Bool) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (tables : Slice Std.U64) (x : machine.Run) (n : machine.Run) :
    Sim E ⟨m, f, tables.val, d₀⟩ (fastp.comb.Program.kept_start_loop iter m f i i1 i2 b i3 b1 i4 a i5 i6 tables x n) (comb.Program.kept_start_loop (abs iter) (abs m) (abs f) (abs i) (abs i1) (abs i2) (abs b) (abs i3) (abs b1) (abs i4) (abs a) (abs i5) (abs i6) (abs tables) (abs x) (abs n)) (upd false ⟨m, f, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.kept_start_loop comb.Program.kept_start_loop; sim

def comb.Program.kept_start
  (self : Shadow.Program) (s : Shadow.Shape) (tables : Unit)
  (x : Shadow.Run) (n : Shadow.Run) (z : Shadow.Run) (blind : Bool) :
  M (Shadow.Program × (Unit))
  := do
  let self1 ← comb.Program.affine self x n z true
  let self2 ← if blind
              then comb.Program.over_scale self1 x n
              else ok self1
  let self3 ← Shadow.flush self2
  let i ← comb.Field.entries self3.field s s.count
  let tables1 ←
    comb.Program.kept_start_loop { start := 0, «end» := i } self3.m
      self3.field s.columns s.teeth s.count s.secret s.sides s.once s.offset
      s.at s.join s.shift tables x n
  ok (self3, tables1)
theorem comb.Program.kept_start.sim {d₀} (self : comb.Program) (s : comb.Shape) (tables : Slice Std.U64) (x : machine.Run) (n : machine.Run) (z : machine.Run) (blind : Bool) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.kept_start self s tables x n z blind) (comb.Program.kept_start (abs self) (abs s) (abs tables) (abs x) (abs n) (abs z) (abs blind)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.kept_start comb.Program.kept_start; sim

def comb.Program.new_comb_loop0.body
  (r : Shadow.Run) (i : ℕ) (i1 : ℕ) (i2 : ℕ)
  (b : Bool) (i3 : ℕ) (i4 : ℕ) (a : List ℕ)
  (i5 : ℕ) (i6 : ℕ) (blind : Bool) (f : ℕ)
  (above : Shadow.Run) (shifted : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) (b1 : Bool)
  (tables : Unit) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × Bool ×
    (Unit)) (ℕ × Shadow.Program × (Unit)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (0, self, tables))
  | some m =>
    let i7 ← Shadow.add m 1
    let i8 ←
      comb.Shape.first
        {
          columns := i,
          teeth := i1,
          count := i2,
          secret := b,
          sides := i3,
          once := b1,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } i7
    let i9 ←
      comb.Shape.first
        {
          columns := i,
          teeth := i1,
          count := i2,
          secret := b,
          sides := i3,
          once := b1,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } m
    let teeth ← Shadow.sub i8 i9
    let started ←
      if m = 0
      then
        comb.Shape.starts
          {
            columns := i,
            teeth := i1,
            count := i2,
            secret := b,
            sides := i3,
            once := b1,
            offset := i4,
            «at» := a,
            join := i5,
            shift := i6
          }
      else ok false
    let i10 ← num (Bool.toNat started)
    let all ← Shadow.add teeth i10
    let more ←
      if i6 > 0
      then do
           let i11 ← Shadow.sub i2 1
           ok (m = i11)
      else ok false
    let i11 ← Shadow.add all 1
    let a1 := List.replicate 4 i11
    let (a2, self1, f1) ← comb.Program.takes self f a1
    let x ← Shadow.index a2 0
    let n ← Shadow.index a2 1
    let z ← Shadow.index a2 2
    let h ← Shadow.index a2 3
    let i12 ← num (Bool.toNat more)
    let i13 ← Shadow.sub teeth i12
    let (self2, b2) ←
      comb.Program.new_comb_loop0_loop0 r { start := 0, «end» := i13 }
        self1 i b1 i6 shifted m teeth started x n z h
    let self3 ←
      if more
      then
        do
        let r1 ← comb.Run.slice r 4 8
        let self4 ← comb.Program.mov self2 r1 shifted
        let i14 ← Shadow.sub teeth 1
        comb.Program.keep self4 ([ x, n, z, h ]) i14
      else ok self2
    if b2
    then
      let (i14, self4) ←
        comb.Program.once_from self3 f1 ([ x, n, z, h ])
          above
      ok (done (i14, self4, tables))
    else
      let r1 ← comb.Run.slice x 0 all
      let r2 ← comb.Run.slice n 0 all
      let r3 ← comb.Run.slice z 0 all
      let r4 ← comb.Run.slice h 0 all
      let self4 ←
        formulas.Program.plane_leave self3 f1
          ([ r1, r2, r3, r4 ])
      let self5 ← formulas.Program.common self4 f1 r1 r2 r3 above
      let r5 ← comb.Run.slice x 0 teeth
      let r6 ← comb.Run.slice n 0 teeth
      let (self6, tables1) ←
        comb.Program.kept_table self5 f1
          {
            columns := i,
            teeth := i1,
            count := i2,
            secret := b,
            sides := i3,
            once := false,
            offset := i4,
            «at» := a,
            join := i5,
            shift := i6
          } tables m ([ r5, r6 ]) above blind
      if started
      then
        let r7 ← comb.Run.elem x teeth
        let r8 ← comb.Run.elem n teeth
        let (self7, tables2) ←
          comb.Program.kept_start self6
            {
              columns := i,
              teeth := i1,
              count := i2,
              secret := b,
              sides := i3,
              once := false,
              offset := i4,
              «at» := a,
              join := i5,
              shift := i6
            } tables1 r7 r8 above blind
        ok (cont (iter1, self7, false, tables2))
      else ok (cont (iter1, self6, false, tables1))
theorem comb.Program.new_comb_loop0.body.sim {d₀} (r : machine.Run) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (blind : Bool) (f : comb.Frame) (above : machine.Run) (shifted : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (b1 : Bool) (tables : Slice Std.U64) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.new_comb_loop0.body r i i1 i2 b i3 i4 a i5 i6 blind f above shifted iter self b1 tables) (comb.Program.new_comb_loop0.body (abs r) (abs i) (abs i1) (abs i2) (abs b) (abs i3) (abs i4) (abs a) (abs i5) (abs i6) (abs blind) (abs f) (abs above) (abs shifted) (abs iter) (abs self) (abs b1) (abs tables)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.new_comb_loop0.body comb.Program.new_comb_loop0.body; sim

def comb.Program.new_comb_loop0
  (r : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (i : ℕ) (i1 : ℕ) (i2 : ℕ)
  (b : Bool) (i3 : ℕ) (b1 : Bool) (i4 : ℕ)
  (a : List ℕ) (i5 : ℕ) (i6 : ℕ)
  (tables : Unit) (blind : Bool) (f : ℕ) (above : Shadow.Run)
  (shifted : Shadow.Run) :
  M (ℕ × Shadow.Program × (Unit))
  := do
  loop
    (fun (iter1, self1, b2, tables1) => comb.Program.new_comb_loop0.body r i i1
      i2 b i3 i4 a i5 i6 blind f above shifted iter1 self1 b2 tables1)
    (iter.end + 1) (iter, self, b1, tables)
theorem comb.Program.new_comb_loop0.sim {d₀} (r : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (b1 : Bool) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (tables : Slice Std.U64) (blind : Bool) (f : comb.Frame) (above : machine.Run) (shifted : machine.Run) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.new_comb_loop0 r iter self i i1 i2 b i3 b1 i4 a i5 i6 tables blind f above shifted) (comb.Program.new_comb_loop0 (abs r) (abs iter) (abs self) (abs i) (abs i1) (abs i2) (abs b) (abs i3) (abs b1) (abs i4) (abs a) (abs i5) (abs i6) (abs tables) (abs blind) (abs f) (abs above) (abs shifted)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.new_comb_loop0 comb.Program.new_comb_loop0; sim

def comb.Program.new_comb_loop1_loop0.body
  (r : Shadow.Run) (i : ℕ) (i1 : ℕ) (shifted : Shadow.Run)
  (m : ℕ) (teeth : ℕ) (started : Bool) (x : Shadow.Run)
  (n : Shadow.Run) (z : Shadow.Run) (h : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) (b : Bool) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × Bool)
    (Shadow.Program × Bool))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, b))
  | some v =>
    let (self1, iter2) ←
      if started
      then
        if v = 1
        then
          do
          let self2 ← comb.Program.twice self 1
          let self3 ←
            comb.Program.keep self2 ([ x, n, z, h ]) teeth
          let p ←
            if i > 1
            then do
                 let i2 ← Shadow.sub i 1
                 comb.Program.twice self3 i2
            else ok self3
          ok (p, iter1)
        else
          if i1 > 0
          then
            if m = 0
            then
              if v = 1
              then
                do
                let self2 ← comb.Program.twice self i1
                let r1 ← comb.Run.slice r 4 8
                let self3 ← comb.Program.mov self2 shifted r1
                let i2 ← Shadow.sub i i1
                let self4 ← comb.Program.twice self3 i2
                ok (self4, iter1)
              else
                if m > 0
                then do
                     let self2 ← comb.Program.twice self i
                     ok (self2, iter1)
                else
                  do
                  let p ←
                    if v > 0
                    then comb.Program.twice self i
                    else ok self
                  ok (p, iter1)
            else
              if m > 0
              then do
                   let self2 ← comb.Program.twice self i
                   ok (self2, iter1)
              else
                do
                let p ←
                  if v > 0
                  then comb.Program.twice self i
                  else ok self
                ok (p, iter1)
          else
            if m > 0
            then do
                 let self2 ← comb.Program.twice self i
                 ok (self2, iter1)
            else
              do
              let p ←
                if v > 0
                then comb.Program.twice self i
                else ok self
              ok (p, iter1)
      else
        if i1 > 0
        then
          if m = 0
          then
            if v = 1
            then
              do
              let self2 ← comb.Program.twice self i1
              let r1 ← comb.Run.slice r 4 8
              let self3 ← comb.Program.mov self2 shifted r1
              let i2 ← Shadow.sub i i1
              let self4 ← comb.Program.twice self3 i2
              ok (self4, iter1)
            else
              if m > 0
              then do
                   let self2 ← comb.Program.twice self i
                   ok (self2, iter1)
              else
                do
                let p ←
                  if v > 0
                  then comb.Program.twice self i
                  else ok self
                ok (p, iter1)
          else
            if m > 0
            then do
                 let self2 ← comb.Program.twice self i
                 ok (self2, iter1)
            else
              do
              let p ←
                if v > 0
                then comb.Program.twice self i
                else ok self
              ok (p, iter1)
        else
          if m > 0
          then do
               let self2 ← comb.Program.twice self i
               ok (self2, iter1)
          else
            do
            let p ← if v > 0
                    then comb.Program.twice self i
                    else ok self
            ok (p, iter1)
    if b
    then
      let v1 ← Shadow.index comb.ONCE_PLACE v
      let self2 ←
        comb.Program.keep self1 ([ x, n, z, h ]) v1
      ok (cont (iter2, self2, true))
    else
      let self2 ← comb.Program.keep self1 ([ x, n, z, h ]) v
      ok (cont (iter2, self2, false))
theorem comb.Program.new_comb_loop1_loop0.body.sim {t₀} {d₀} (r : machine.Run) (i : Std.Usize) (i1 : Std.Usize) (shifted : machine.Run) (m : Std.Usize) (teeth : Std.Usize) (started : Bool) (x : machine.Run) (n : machine.Run) (z : machine.Run) (h : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (b : Bool) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.new_comb_loop1_loop0.body r i i1 shifted m teeth started x n z h iter self b) (comb.Program.new_comb_loop1_loop0.body (abs r) (abs i) (abs i1) (abs shifted) (abs m) (abs teeth) (abs started) (abs x) (abs n) (abs z) (abs h) (abs iter) (abs self) (abs b)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.new_comb_loop1_loop0.body comb.Program.new_comb_loop1_loop0.body; sim

def comb.Program.new_comb_loop1_loop0
  (r : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (i : ℕ) (b : Bool) (i1 : ℕ)
  (shifted : Shadow.Run) (m : ℕ) (teeth : ℕ) (started : Bool)
  (x : Shadow.Run) (n : Shadow.Run) (z : Shadow.Run) (h : Shadow.Run) :
  M (Shadow.Program × Bool)
  := do
  loop
    (fun (iter1, self1, b1) => comb.Program.new_comb_loop1_loop0.body r i i1
      shifted m teeth started x n z h iter1 self1 b1)
    (iter.end + 1) (iter, self, b)
theorem comb.Program.new_comb_loop1_loop0.sim {t₀} {d₀} (r : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (b : Bool) (i1 : Std.Usize) (shifted : machine.Run) (m : Std.Usize) (teeth : Std.Usize) (started : Bool) (x : machine.Run) (n : machine.Run) (z : machine.Run) (h : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.comb.Program.new_comb_loop1_loop0 r iter self i b i1 shifted m teeth started x n z h) (comb.Program.new_comb_loop1_loop0 (abs r) (abs iter) (abs self) (abs i) (abs b) (abs i1) (abs shifted) (abs m) (abs teeth) (abs started) (abs x) (abs n) (abs z) (abs h)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.comb.Program.new_comb_loop1_loop0 comb.Program.new_comb_loop1_loop0; sim

def comb.Program.new_comb_loop1.body
  (r : Shadow.Run) (i : ℕ) (i1 : ℕ) (i2 : ℕ)
  (b : Bool) (i3 : ℕ) (i4 : ℕ) (a : List ℕ)
  (i5 : ℕ) (i6 : ℕ) (blind : Bool) (f : ℕ)
  (above : Shadow.Run) (shifted : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) (b1 : Bool)
  (tables : Unit) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × Bool ×
    (Unit)) (ℕ × Shadow.Program × (Unit)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (0, self, tables))
  | some m =>
    let i7 ← Shadow.add m 1
    let i8 ←
      comb.Shape.first
        {
          columns := i,
          teeth := i1,
          count := i2,
          secret := b,
          sides := i3,
          once := b1,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } i7
    let i9 ←
      comb.Shape.first
        {
          columns := i,
          teeth := i1,
          count := i2,
          secret := b,
          sides := i3,
          once := b1,
          offset := i4,
          «at» := a,
          join := i5,
          shift := i6
        } m
    let teeth ← Shadow.sub i8 i9
    let started ←
      if m = 0
      then
        comb.Shape.starts
          {
            columns := i,
            teeth := i1,
            count := i2,
            secret := b,
            sides := i3,
            once := b1,
            offset := i4,
            «at» := a,
            join := i5,
            shift := i6
          }
      else ok false
    let i10 ← num (Bool.toNat started)
    let all ← Shadow.add teeth i10
    let more ←
      if i6 > 0
      then do
           let i11 ← Shadow.sub i2 1
           ok (m = i11)
      else ok false
    let i11 ← Shadow.add all 1
    let a1 := List.replicate 4 i11
    let (a2, self1, f1) ← comb.Program.takes self f a1
    let x ← Shadow.index a2 0
    let n ← Shadow.index a2 1
    let z ← Shadow.index a2 2
    let h ← Shadow.index a2 3
    let i12 ← num (Bool.toNat more)
    let i13 ← Shadow.sub teeth i12
    let (self2, b2) ←
      comb.Program.new_comb_loop1_loop0 r { start := 0, «end» := i13 }
        self1 i b1 i6 shifted m teeth started x n z h
    let self3 ←
      if more
      then
        do
        let r1 ← comb.Run.slice r 4 8
        let self4 ← comb.Program.mov self2 r1 shifted
        let i14 ← Shadow.sub teeth 1
        comb.Program.keep self4 ([ x, n, z, h ]) i14
      else ok self2
    if b2
    then
      let (i14, self4) ←
        comb.Program.once_from self3 f1 ([ x, n, z, h ])
          above
      ok (done (i14, self4, tables))
    else
      let r1 ← comb.Run.slice x 0 all
      let r2 ← comb.Run.slice n 0 all
      let r3 ← comb.Run.slice z 0 all
      let r4 ← comb.Run.slice h 0 all
      let self4 ←
        formulas.Program.plane_leave self3 f1
          ([ r1, r2, r3, r4 ])
      let self5 ← formulas.Program.common self4 f1 r1 r2 r3 above
      let r5 ← comb.Run.slice x 0 teeth
      let r6 ← comb.Run.slice n 0 teeth
      let (self6, tables1) ←
        comb.Program.kept_table self5 f1
          {
            columns := i,
            teeth := i1,
            count := i2,
            secret := b,
            sides := i3,
            once := false,
            offset := i4,
            «at» := a,
            join := i5,
            shift := i6
          } tables m ([ r5, r6 ]) above blind
      if started
      then
        let r7 ← comb.Run.elem x teeth
        let r8 ← comb.Run.elem n teeth
        let (self7, tables2) ←
          comb.Program.kept_start self6
            {
              columns := i,
              teeth := i1,
              count := i2,
              secret := b,
              sides := i3,
              once := false,
              offset := i4,
              «at» := a,
              join := i5,
              shift := i6
            } tables1 r7 r8 above blind
        ok (cont (iter1, self7, false, tables2))
      else ok (cont (iter1, self6, false, tables1))
theorem comb.Program.new_comb_loop1.body.sim {d₀} (r : machine.Run) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (blind : Bool) (f : comb.Frame) (above : machine.Run) (shifted : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (b1 : Bool) (tables : Slice Std.U64) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.new_comb_loop1.body r i i1 i2 b i3 i4 a i5 i6 blind f above shifted iter self b1 tables) (comb.Program.new_comb_loop1.body (abs r) (abs i) (abs i1) (abs i2) (abs b) (abs i3) (abs i4) (abs a) (abs i5) (abs i6) (abs blind) (abs f) (abs above) (abs shifted) (abs iter) (abs self) (abs b1) (abs tables)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.new_comb_loop1.body comb.Program.new_comb_loop1.body; sim

def comb.Program.new_comb_loop1
  (r : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (i : ℕ) (i1 : ℕ) (i2 : ℕ)
  (b : Bool) (i3 : ℕ) (b1 : Bool) (i4 : ℕ)
  (a : List ℕ) (i5 : ℕ) (i6 : ℕ)
  (tables : Unit) (blind : Bool) (f : ℕ) (above : Shadow.Run)
  (shifted : Shadow.Run) :
  M (ℕ × Shadow.Program × (Unit))
  := do
  loop
    (fun (iter1, self1, b2, tables1) => comb.Program.new_comb_loop1.body r i i1
      i2 b i3 i4 a i5 i6 blind f above shifted iter1 self1 b2 tables1)
    (iter.end + 1) (iter, self, b1, tables)
theorem comb.Program.new_comb_loop1.sim {d₀} (r : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (b1 : Bool) (i4 : Std.Usize) (a : Std.Array Std.Usize 18#usize) (i5 : Std.Usize) (i6 : Std.Usize) (tables : Slice Std.U64) (blind : Bool) (f : comb.Frame) (above : machine.Run) (shifted : machine.Run) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.new_comb_loop1 r iter self i i1 i2 b i3 b1 i4 a i5 i6 tables blind f above shifted) (comb.Program.new_comb_loop1 (abs r) (abs iter) (abs self) (abs i) (abs i1) (abs i2) (abs b) (abs i3) (abs b1) (abs i4) (abs a) (abs i5) (abs i6) (abs tables) (abs blind) (abs f) (abs above) (abs shifted)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.new_comb_loop1 comb.Program.new_comb_loop1; sim

def comb.Program.new_comb
  (self : Shadow.Program) (s : Shadow.Shape) (tables : Unit)
  (blind : Bool) :
  M (ℕ × Shadow.Program × (Unit))
  := do
  let r ← comb.PLANE
  let i ← Shadow.add r.at r.n
  if s.shift > 0
  then
    let (a, self1, f) ←
      comb.Program.takes self i ([ 2, 4 ])
    let above ← Shadow.index a 0
    let shifted ← Shadow.index a 1
    let (self2, b, f1) ←
      if blind
      then
        do
        let (p, b1) ←
          if s.once
          then ok (self1, true)
          else do
               let self3 ← comb.Program.factor self1
               ok (self3, false)
        ok (p, b1, f)
      else ok (self1, s.once, f)
    comb.Program.new_comb_loop0 r { start := 0, «end» := s.count } self2
      s.columns s.teeth s.count s.secret s.sides b s.offset s.at s.join 
      s.shift tables blind f1 above shifted
  else
    let (a, self1, f) ←
      comb.Program.takes self i ([ 2, 0 ])
    let above ← Shadow.index a 0
    let shifted ← Shadow.index a 1
    let (self2, b, f1) ←
      if blind
      then
        do
        let (p, b1) ←
          if s.once
          then ok (self1, true)
          else do
               let self3 ← comb.Program.factor self1
               ok (self3, false)
        ok (p, b1, f)
      else ok (self1, s.once, f)
    comb.Program.new_comb_loop1 r { start := 0, «end» := s.count } self2
      s.columns s.teeth s.count s.secret s.sides b s.offset s.at s.join 
      s.shift tables blind f1 above shifted
theorem comb.Program.new_comb.sim {d₀} (self : comb.Program) (s : comb.Shape) (tables : Slice Std.U64) (blind : Bool) :
    Sim E ⟨self.m, self.field, tables.val, d₀⟩ (fastp.comb.Program.new_comb self s tables blind) (comb.Program.new_comb (abs self) (abs s) (abs tables) (abs blind)) (upd false ⟨self.m, self.field, tables.val, d₀⟩) := by
  unfold fastp.comb.Program.new_comb comb.Program.new_comb; sim

def curve.ROUTINE_SUM.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  Shadow.add i13 1
def curve.ROUTINE_SUM : M ℕ := ok 15
unseal M in
theorem curve.ROUTINE_SUM.sim : Sim E w fastp.curve.ROUTINE_SUM curve.ROUTINE_SUM fun _ => w :=
  .use (x := curve.ROUTINE_SUM.steps) (by unfold fastp.curve.ROUTINE_SUM curve.ROUTINE_SUM.steps; sim) rfl fun _ => rfl

def curve.Program.routine_sum_loop0.body
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← machine.WADD
    let self1 ← curve.Program.word_op self i1 0 i i i
    let i2 ← machine.REDUCE
    let self2 ← curve.Program.word_op self1 i2 0 i i machine.N
    ok (cont (iter1, self2))
theorem curve.Program.routine_sum_loop0.body.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.routine_sum_loop0.body iter self) (curve.Program.routine_sum_loop0.body (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.routine_sum_loop0.body curve.Program.routine_sum_loop0.body; sim

def curve.Program.routine_sum_loop0
  (iter : Range ℕ) (self : Shadow.Program) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.Program.routine_sum_loop0.body iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.Program.routine_sum_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.routine_sum_loop0 iter self) (curve.Program.routine_sum_loop0 (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.routine_sum_loop0 curve.Program.routine_sum_loop0; sim

def curve.OPEN_BYTE : ℕ := 6

def curve.Program.routine_sum_loop1.body
  (i : ℕ) (i1 : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i2 =>
    let «at» ←
      if i2 < 3
      then Shadow.add i i2
      else do
           let i3 ← Shadow.add i1 i2
           Shadow.sub i3 3
    let i3 ← machine.REDUCE
    let self1 ← curve.Program.word_op self i3 0 «at» «at» machine.P
    ok (cont (iter1, self1))
theorem curve.Program.routine_sum_loop1.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.routine_sum_loop1.body i i1 iter self) (curve.Program.routine_sum_loop1.body (abs i) (abs i1) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.routine_sum_loop1.body curve.Program.routine_sum_loop1.body; sim

def curve.Program.routine_sum_loop1
  (i : ℕ) (i1 : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.Program.routine_sum_loop1.body i i1 iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.Program.routine_sum_loop1.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.routine_sum_loop1 i i1 iter self) (curve.Program.routine_sum_loop1 (abs i) (abs i1) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.routine_sum_loop1 curve.Program.routine_sum_loop1; sim

def curve.Program.routine_sum_loop2.body
  (i : ℕ) (i1 : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i2 =>
    let r ← comb.SECOND
    let r1 ← comb.Run.elem r i2
    let i3 ← Shadow.add i i2
    let self1 ← comb.Program.set self r1 i3
    let r2 ← comb.RESULT
    let r3 ← comb.Run.elem r2 i2
    let i4 ← Shadow.add i1 i2
    let self2 ← comb.Program.set self1 r3 i4
    ok (cont (iter1, self2))
theorem curve.Program.routine_sum_loop2.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.routine_sum_loop2.body i i1 iter self) (curve.Program.routine_sum_loop2.body (abs i) (abs i1) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.routine_sum_loop2.body curve.Program.routine_sum_loop2.body; sim

def curve.Program.routine_sum_loop2
  (i : ℕ) (i1 : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.Program.routine_sum_loop2.body i i1 iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.Program.routine_sum_loop2.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.routine_sum_loop2 i i1 iter self) (curve.Program.routine_sum_loop2 (abs i) (abs i1) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.routine_sum_loop2 curve.Program.routine_sum_loop2; sim

def curve.Program.projective
  (self : Shadow.Program) (form : ℕ) (r : Shadow.Run) :
  M Shadow.Program
  := do
  let z ← Shadow.run comb.FIRST 1
  let r1 ← comb.Run.elem r 1
  let self1 ← comb.Program.add self r1 r1 r1
  let r2 ← comb.Run.elem r 2
  let self2 ← comb.Program.mov self1 z r2
  let self3 ← comb.Program.sqr self2 r2 z
  let r3 ← comb.Run.elem r 3
  let self4 ← comb.Program.mul self3 r3 r2 z
  let i ← curve.HOM
  if form = i
  then
    let r4 ← comb.Run.elem r 0
    let self5 ← comb.Program.mul self4 r4 r4 z
    comb.Program.mul self5 r1 r1 r2
  else ok self4
theorem curve.Program.projective.sim {t₀} {d₀} (self : comb.Program) (form : Std.Usize) (r : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.projective self form r) (curve.Program.projective (abs self) (abs form) (abs r)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.projective curve.Program.projective; sim

def curve.Program.routine_sum
  (self : Shadow.Program) (words : Unit) (start : ℕ) :
  M (ℕ × Shadow.Program × (Unit))
  := do
  let b ← Shadow.routed self.field
  if b
  then
    let i ← machine.T1
    let i1 ← machine.T3
    let self1 ←
      curve.Program.routine_sum_loop0 { start := i, «end» := i1 } self
    let b1 ←
      Shadow.opens self1.field
    if b1
    then
      let i2 ← machine.BASE
      let i3 ← machine.WORK
      let i4 ← machine.T2
      let i5 ← curve.POINT
      let self2 ← curve.Program.word_op self1 i2 curve.OPEN_BYTE i3 i4 i5
      let i6 ← machine.TIMES
      let self3 ← curve.Program.word_op self2 i6 curve.OPEN_BYTE i5 i i5
      let self4 ←
        curve.Program.routine_sum_loop1 i3 i5
          { start := 0, «end» := 6 } self3
      let self5 ←
        comb.Program.emit self4 machine.END 0 0 0 0
      let (start1, self6, words1) ← Shadow.save self5 words start
      let self7 ←
        curve.Program.routine_sum_loop2 i3 i5
          { start := 0, «end» := 3 } self6
      let r ← comb.SECOND
      let self8 ← curve.Program.projective self7 curve.JAC r
      let r1 ← comb.RESULT
      let self9 ← curve.Program.projective self8 curve.JAC r1
      let self10 ← curve.Program.join_points self9
      let self11 ←
        comb.Program.emit self10 machine.END 0 0 0 0
      ok (start1, self11, words1)
    else
      let r ← comb.SECOND
      let r1 ← comb.Run.slice r 0 3
      let i2 ← machine.BASE
      let i3 ← machine.T2
      let (form, self2) ← curve.Program.by_routine self1 i2 i3 r1
      let self3 ← curve.Program.projective self2 form r
      let r2 ← comb.RESULT
      let r3 ← comb.Run.slice r2 0 3
      let i4 ← machine.TIMES
      let (form1, self4) ← curve.Program.by_routine self3 i4 i r3
      let self5 ← curve.Program.projective self4 form1 r2
      let self6 ← curve.Program.join_points self5
      let self7 ←
        comb.Program.emit self6 machine.END 0 0 0 0
      ok (start, self7, words)
  else
    let self1 ←
      comb.Program.emit self machine.END 0 0 0 0
    ok (start, self1, words)
theorem curve.Program.routine_sum.sim {t₀} (B : E.Blind) (self : comb.Program) (words : Slice Std.U64) (start : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.Program.routine_sum self words start) (curve.Program.routine_sum (abs self) (abs words) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.Program.routine_sum curve.Program.routine_sum; sim

def curve.POINT_CHECK.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  Shadow.add i14 1
def curve.POINT_CHECK : M ℕ := ok 16
unseal M in
theorem curve.POINT_CHECK.sim : Sim E w fastp.curve.POINT_CHECK curve.POINT_CHECK fun _ => w :=
  .use (x := curve.POINT_CHECK.steps) (by unfold fastp.curve.POINT_CHECK curve.POINT_CHECK.steps; sim) rfl fun _ => rfl

def curve.Program.on_curve (self : Shadow.Program) : M Shadow.Program := do
  let r ← comb.RESULT
  let xn ← comb.Run.slice r 0 2
  let squares ← comb.Run.slice r 2 4
  let x ← comb.Run.elem xn 0
  let n ← comb.Run.elem xn 1
  let t ← comb.Run.elem squares 0
  let off ← comb.Run.elem squares 1
  let r1 ← comb.SECOND
  let b ← comb.Run.elem r1 0
  let three ← comb.Run.elem r1 1
  let i ← curve.POINT
  let self1 ← comb.Program.set self x i
  let i1 ← Shadow.add i 1
  let self2 ← comb.Program.set self1 n i1
  let i2 ← machine.T3
  let self3 ← comb.Program.set self2 b i2
  let self4 ← comb.Program.add self3 n n n
  let r2 ← comb.UNITY
  let self5 ← comb.Program.add self4 three r2 r2
  let self6 ← comb.Program.add self5 three three r2
  let self7 ← comb.Program.sqr self6 squares xn
  let self8 ← comb.Program.add self7 x x x
  let self9 ← comb.Program.sub self8 t t three
  let self10 ← comb.Program.sub self9 off off b
  let self11 ← comb.Program.mul self10 t t x
  let self12 ← comb.Program.sub self11 off off t
  let self13 ← comb.Program.sub self12 off off t
  let self14 ← comb.Program.get self13 i2 off
  let i3 ← machine.WADD
  let i4 ← machine.ONE
  let self15 ← curve.Program.word_op self14 i3 0 i2 i2 i4
  let i5 ← machine.T1
  let self16 ← curve.Program.word_op self15 i3 0 i5 i4 i4
  let i6 ← machine.CHECK
  curve.Program.word_op self16 i6 0 0 i2 i5
theorem curve.Program.on_curve.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.on_curve self) (curve.Program.on_curve (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.on_curve curve.Program.on_curve; sim

def curve.Program.point_check (self : Shadow.Program) : M Shadow.Program := do
  let b ← Shadow.routed self.field
  let self1 ←
    if b
    then do
         let self2 ← curve.Program.begin self
         curve.Program.on_curve self2
    else ok self
  comb.Program.emit self1 machine.END 0 0 0 0
theorem curve.Program.point_check.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.point_check self) (curve.Program.point_check (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.point_check curve.Program.point_check; sim

def curve.TIMES_KEY.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  Shadow.add i15 1
def curve.TIMES_KEY : M ℕ := ok 17
unseal M in
theorem curve.TIMES_KEY.sim : Sim E w fastp.curve.TIMES_KEY curve.TIMES_KEY fun _ => w :=
  .use (x := curve.TIMES_KEY.steps) (by unfold fastp.curve.TIMES_KEY curve.TIMES_KEY.steps; sim) rfl fun _ => rfl

def curve.Program.times_key (self : Shadow.Program) : M Shadow.Program := do
  let b ← Shadow.routed self.field
  let self1 ←
    if b
    then
      do
      let i ← machine.WADD
      let i1 ← machine.T3
      let i2 ← machine.T1
      let self2 ← curve.Program.word_op self i 0 i1 i2 i2
      let i3 ← machine.REDUCE
      let self3 ← curve.Program.word_op self2 i3 0 i1 i1 machine.N
      let r ← comb.RESULT
      let r1 ← comb.Run.slice r 0 3
      let i4 ← machine.TIMES
      let (form, self4) ← curve.Program.by_routine self3 i4 i1 r1
      curve.Program.projective self4 form r
    else ok self
  comb.Program.emit self1 machine.END 0 0 0 0
theorem curve.Program.times_key.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.times_key self) (curve.Program.times_key (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.times_key curve.Program.times_key; sim

def curve.KEY_BY.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  Shadow.add i16 1
def curve.KEY_BY : M ℕ := ok 18
unseal M in
theorem curve.KEY_BY.sim : Sim E w fastp.curve.KEY_BY curve.KEY_BY fun _ => w :=
  .use (x := curve.KEY_BY.steps) (by unfold fastp.curve.KEY_BY curve.KEY_BY.steps; sim) rfl fun _ => rfl

def curve.PROGRAMS.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  let i18 ← Shadow.add i17 1
  let i19 ← Shadow.add i18 1
  Shadow.add i19 1
def curve.PROGRAMS : M ℕ := ok 21
unseal M in
theorem curve.PROGRAMS.sim : Sim E w fastp.curve.PROGRAMS curve.PROGRAMS fun _ => w :=
  .use (x := curve.PROGRAMS.steps) (by unfold fastp.curve.PROGRAMS curve.PROGRAMS.steps; sim) rfl fun _ => rfl

def curve.ECDH_BY.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  Shadow.add i17 1
def curve.ECDH_BY : M ℕ := ok 19
unseal M in
theorem curve.ECDH_BY.sim : Sim E w fastp.curve.ECDH_BY curve.ECDH_BY fun _ => w :=
  .use (x := curve.ECDH_BY.steps) (by unfold fastp.curve.ECDH_BY curve.ECDH_BY.steps; sim) rfl fun _ => rfl

def curve.SIGN_BY.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  let i8 ← Shadow.add i7 1
  let i9 ← Shadow.add i8 1
  let i10 ← Shadow.add i9 1
  let i11 ← Shadow.add i10 1
  let i12 ← Shadow.add i11 1
  let i13 ← Shadow.add i12 1
  let i14 ← Shadow.add i13 1
  let i15 ← Shadow.add i14 1
  let i16 ← Shadow.add i15 1
  let i17 ← Shadow.add i16 1
  let i18 ← Shadow.add i17 1
  Shadow.add i18 1
def curve.SIGN_BY : M ℕ := ok 20
unseal M in
theorem curve.SIGN_BY.sim : Sim E w fastp.curve.SIGN_BY curve.SIGN_BY fun _ => w :=
  .use (x := curve.SIGN_BY.steps) (by unfold fastp.curve.SIGN_BY curve.SIGN_BY.steps; sim) rfl fun _ => rfl

def curve.Program.scale_point_loop0.body
  (r : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r1 ← comb.Run.elem r i
    let i1 ← curve.POINT
    let i2 ← Shadow.add i1 i
    let self1 ← comb.Program.set self r1 i2
    ok (cont (iter1, self1))
theorem curve.Program.scale_point_loop0.body.sim {t₀} {d₀} (r : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.scale_point_loop0.body r iter self) (curve.Program.scale_point_loop0.body (abs r) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.scale_point_loop0.body curve.Program.scale_point_loop0.body; sim

def curve.Program.scale_point_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (r : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.Program.scale_point_loop0.body r iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.Program.scale_point_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (r : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.scale_point_loop0 iter self r) (curve.Program.scale_point_loop0 (abs iter) (abs self) (abs r)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.scale_point_loop0 curve.Program.scale_point_loop0; sim

def curve.Program.scale_point_loop1.body
  (r : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← curve.POINT
    let i2 ← Shadow.add i1 i
    let r1 ← comb.Run.elem r i
    let self1 ← comb.Program.get self i2 r1
    ok (cont (iter1, self1))
theorem curve.Program.scale_point_loop1.body.sim {t₀} {d₀} (r : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.scale_point_loop1.body r iter self) (curve.Program.scale_point_loop1.body (abs r) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.scale_point_loop1.body curve.Program.scale_point_loop1.body; sim

def curve.Program.scale_point_loop1
  (iter : Range ℕ) (self : Shadow.Program)
  (r : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.Program.scale_point_loop1.body r iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.Program.scale_point_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (r : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.scale_point_loop1 iter self r) (curve.Program.scale_point_loop1 (abs iter) (abs self) (abs r)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.scale_point_loop1 curve.Program.scale_point_loop1; sim

def curve.Program.scale_point (self : Shadow.Program) : M Shadow.Program := do
  let r ← comb.RESULT
  let r1 ← comb.Run.slice r 0 2
  let self1 ← comb.Program.factor self
  let self2 ←
    curve.Program.scale_point_loop0 { start := 0, «end» := 2 }
      self1 r1
  let r2 ← comb.SCALE
  let self3 ← comb.Program.mul self2 r1 r1 r2
  let self4 ←
    curve.Program.scale_point_loop1 { start := 0, «end» := 2 }
      self3 r1
  let i ← curve.POINT
  let i1 ← Shadow.add i 2
  let i2 ← machine.WADD
  let i3 ← machine.T2
  let i4 ← machine.ZERO
  curve.Program.word_op self4 i2 0 i1 i3 i4
theorem curve.Program.scale_point.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.scale_point self) (curve.Program.scale_point (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.scale_point curve.Program.scale_point; sim

def curve.Program.by
  (self : Shadow.Program) (i : ℕ) (secret : Shadow.Shape) :
  M Shadow.Program
  := do
  let i1 ← curve.ECDH_BY
  let code ← if i = i1
             then machine.TIMES
             else machine.BASE
  let b ← Shadow.routed self.field
  if b
  then
    let i2 ← curve.SIGN_BY
    if i = i2
    then curve.Program.sign self secret true
    else
      let self1 ← curve.Program.begin self
      let i3 ← machine.T0
      let self2 ← curve.Program.scalar self1 i3 0
      let i4 ← machine.TIMES
      let self3 ←
        if code = i4
        then curve.Program.scale_point self2
        else ok self2
      let i5 ← curve.KEY_BY
      let self4 ← curve.Program.whole self3 code i3 (i = i5)
      let i6 ← curve.byte_of code
      curve.Program.store self4 (i = i5) i6
  else comb.Program.emit self machine.END 0 0 0 0
theorem curve.Program.by.sim {t₀} {d₀} (self : comb.Program) (i : Std.Usize) (secret : comb.Shape) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.Program.by self i secret) (curve.Program.by (abs self) (abs i) (abs secret)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.Program.by curve.Program.by; sim

def curve.Program.write_programs_loop1.body
  (secret : Shadow.Shape) (iter : Range ℕ)
  (self : Shadow.Program) (words : Unit)
  (start : List ℕ) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × (Unit) × (List ℕ)) (Shadow.Program × (Unit) ×
    (List ℕ)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, words, start))
  | some i =>
    let self1 ← curve.Program.by self i secret
    let i1 ← Shadow.index start i
    let (i2, self2, words1) ← Shadow.save self1 words i1
    let i3 ← Shadow.add i 1
    let a ← update start i3 i2
    ok (cont (iter1, self2, words1, a))
theorem curve.Program.write_programs_loop1.body.sim {t₀} (B : E.Blind) (secret : comb.Shape) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 22#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.Program.write_programs_loop1.body secret iter self words start) (curve.Program.write_programs_loop1.body (abs secret) (abs iter) (abs self) (abs words) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.Program.write_programs_loop1.body curve.Program.write_programs_loop1.body; sim

def curve.Program.write_programs_loop1
  (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) (secret : Shadow.Shape)
  (start : List ℕ) :
  M (Shadow.Program × (Unit) × (List ℕ))
  := do
  loop
    (fun (iter1, self1, words1, start1) =>
      curve.Program.write_programs_loop1.body secret iter1 self1 words1 start1)
    (iter.end + 1) (iter, self, words, start)
theorem curve.Program.write_programs_loop1.sim {t₀} (B : E.Blind) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (secret : comb.Shape) (start : Std.Array Std.Usize 22#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.Program.write_programs_loop1 iter self words secret start) (curve.Program.write_programs_loop1 (abs iter) (abs self) (abs words) (abs secret) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.Program.write_programs_loop1 curve.Program.write_programs_loop1; sim

def windows.Windows.constants_loop0.body
  (all : List ℕ) (iter : Range ℕ)
  (offset : List ℕ) :
  M (ControlFlow ((Range ℕ) × (List ℕ)) (List ℕ))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done offset)
  | some i =>
    let i1 ← Shadow.add i 1
    let i2 ← Shadow.index all i1
    let i3 ← num (i2 * 2 ^ 63 % 2 ^ 64)
    let i4 ← Shadow.index offset i
    let i5 ← num (i4 ||| i3)
    let a ← update offset i i5
    ok (cont (iter1, a))
theorem windows.Windows.constants_loop0.body.sim (all : Std.Array Std.U64 9#usize) (iter : core.ops.range.Range Std.Usize) (offset : Std.Array Std.U64 9#usize) :
    Sim E w (fastp.windows.Windows.constants_loop0.body all iter offset) (windows.Windows.constants_loop0.body (abs all) (abs iter) (abs offset)) fun _ => w := by
  unfold fastp.windows.Windows.constants_loop0.body windows.Windows.constants_loop0.body; sim

def windows.Windows.constants_loop0
  (iter : Range ℕ) (all : List ℕ)
  (offset : List ℕ) :
  M (List ℕ)
  := do
  loop
    (fun (iter1, offset1) => windows.Windows.constants_loop0.body all iter1
      offset1)
    (iter.end + 1) (iter, offset)
theorem windows.Windows.constants_loop0.sim (iter : core.ops.range.Range Std.Usize) (all : Std.Array Std.U64 9#usize) (offset : Std.Array Std.U64 9#usize) :
    Sim E w (fastp.windows.Windows.constants_loop0 iter all offset) (windows.Windows.constants_loop0 (abs iter) (abs all) (abs offset)) fun _ => w := by
  unfold fastp.windows.Windows.constants_loop0 windows.Windows.constants_loop0; sim

def windows.Windows.constants_loop1.body
  (i : ℕ) (i1 : ℕ) (iter : Range ℕ)
  (bad : List ℕ) :
  M (ControlFlow ((Range ℕ) × (List ℕ)) (List ℕ))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done bad)
  | some i2 =>
    let i3 ← Shadow.div i2 i
    let i4 ← Shadow.mul i1 i3
    let i5 ← Shadow.rem i2 i
    let place ← Shadow.add i4 i5
    let i6 ← Shadow.rem place 64
    let i7 ← Shadow.shlW 1 i6
    let i8 ← Shadow.div place 64
    let i9 ← Shadow.index bad i8
    let i10 ← num (i9 ^^^ i7)
    let a ← update bad i8 i10
    ok (cont (iter1, a))
theorem windows.Windows.constants_loop1.body.sim (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (bad : Std.Array Std.U64 9#usize) :
    Sim E w (fastp.windows.Windows.constants_loop1.body i i1 iter bad) (windows.Windows.constants_loop1.body (abs i) (abs i1) (abs iter) (abs bad)) fun _ => w := by
  unfold fastp.windows.Windows.constants_loop1.body windows.Windows.constants_loop1.body; sim

def windows.Windows.constants_loop1
  (iter : Range ℕ) (i : ℕ) (i1 : ℕ)
  (bad : List ℕ) :
  M (List ℕ)
  := do
  loop
    (fun (iter1, bad1) => windows.Windows.constants_loop1.body i i1 iter1 bad1)
    (iter.end + 1) (iter, bad)
theorem windows.Windows.constants_loop1.sim (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (bad : Std.Array Std.U64 9#usize) :
    Sim E w (fastp.windows.Windows.constants_loop1 iter i i1 bad) (windows.Windows.constants_loop1 (abs iter) (abs i) (abs i1) (abs bad)) fun _ => w := by
  unfold fastp.windows.Windows.constants_loop1 windows.Windows.constants_loop1; sim

def windows.Windows.constants
  (self : Shadow.Windows) (n : List ℕ) (words : ℕ) :
  M (List (List ℕ))
  := do
  let i ← Shadow.mul self.tables self.teeth
  let places ← Shadow.mul i self.columns
  let order ←
    Shadow.first n
  let all := List.replicate 9 0
  let i1 ← Shadow.rem places 64
  let i2 ← Shadow.div places 64
  let i3 ← Shadow.shlW 1 i1
  let all1 ← update all i2 i3
  let (all2, _) ← Shadow.subW all1 order
  let offset ←
    ok (all2.map (· / 2))
  let offset1 ←
    windows.Windows.constants_loop0 { start := 0, «end» := 8 } all2
      offset
  let bad ← Shadow.addW offset1 order
  let i4 ← Shadow.mul self.tables self.teeth
  let bad1 ←
    windows.Windows.constants_loop1 { start := 0, «end» := i4 }
      self.teeth self.gap bad
  let (a, _) ← Shadow.subW bad1 offset1
  let bad2 ← Shadow.reduceW a order
  let bad3 ← Shadow.mulW bad2 bad2 n words
  let (a1, _) ← Shadow.subW order bad3
  let i5 ← Shadow.shlQ 1 (28 : ℤ)
  let (a2, _) ←
    Shadow.subW
      ([
        0, 0, 0, 0, 0, 0, 0, 0, i5
        ])
      ([
        1, 0, 0, 0, 0, 0, 0, 0, 0
        ])
  ok ([ offset1, a1, a2 ])
theorem windows.Windows.constants.sim (self : windows.Windows) (n : Slice Std.U64) (words : Std.Usize) :
    Sim E w (fastp.windows.Windows.constants self n words) (windows.Windows.constants (abs self) ((nl n.val).take 10) (abs words)) fun _ => w := by
  unfold fastp.windows.Windows.constants windows.Windows.constants; sim

def windows.Program.window_tables_loop0.body
  (i : ℕ) (i1 : ℕ) (i2 : ℕ) (x : Shadow.Run)
  (n : Shadow.Run) (z : Shadow.Run) (h : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i3 =>
    let self1 ←
      if i3 > 0
      then
        do
        let i4 ← Shadow.rem i3 i1
        if i4 > 0
        then comb.Program.twice self 1
        else let i5 ← Shadow.sub i2 i1
             let i6 ← Shadow.add i5 1
             comb.Program.twice self i6
      else ok self
    let i4 ← Shadow.rem i3 i1
    let i5 ← Shadow.mul i4 i
    let i6 ← Shadow.div i3 i1
    let i7 ← Shadow.add i5 i6
    let self2 ← comb.Program.keep self1 ([ x, n, z, h ]) i7
    ok (cont (iter1, self2))
theorem windows.Program.window_tables_loop0.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (x : machine.Run) (n : machine.Run) (z : machine.Run) (h : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_tables_loop0.body i i1 i2 x n z h iter self) (windows.Program.window_tables_loop0.body (abs i) (abs i1) (abs i2) (abs x) (abs n) (abs z) (abs h) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_tables_loop0.body windows.Program.window_tables_loop0.body; sim

def windows.Program.window_tables_loop0
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (i1 : ℕ) (i2 : ℕ) (x : Shadow.Run) (n : Shadow.Run)
  (z : Shadow.Run) (h : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_tables_loop0.body i i1 i2 x n
      z h iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_tables_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (x : machine.Run) (n : machine.Run) (z : machine.Run) (h : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_tables_loop0 iter self i i1 i2 x n z h) (windows.Program.window_tables_loop0 (abs iter) (abs self) (abs i) (abs i1) (abs i2) (abs x) (abs n) (abs z) (abs h)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_tables_loop0 windows.Program.window_tables_loop0; sim

def windows.Program.window_tables_loop1.body
  (i : ℕ) (all : ℕ) (low : ℕ) (above : Shadow.Run)
  (points : Shadow.Run) (t : List Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i1 =>
    let i2 ← Shadow.mul 32 i1
    let i3 ← Shadow.add i2 i
    let r ← comb.Run.slice points i2 i3
    let r1 ← Shadow.index t i1
    let r2 ← comb.Run.slice r1 low all
    let self1 ← comb.Program.mov self r r2
    let r3 ← comb.Run.elem r1 low
    let r4 ← comb.Run.elem above i1
    let self2 ← comb.Program.mov self1 r3 r4
    ok (cont (iter1, self2))
theorem windows.Program.window_tables_loop1.body.sim {t₀} {d₀} (i : Std.Usize) (all : Std.Usize) (low : Std.Usize) (above : machine.Run) (points : machine.Run) (t : Std.Array machine.Run 2#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_tables_loop1.body i all low above points t iter self) (windows.Program.window_tables_loop1.body (abs i) (abs all) (abs low) (abs above) (abs points) (abs t) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_tables_loop1.body windows.Program.window_tables_loop1.body; sim

def windows.Program.window_tables_loop1
  (iter : Range ℕ) (self : Shadow.Program) (i : ℕ)
  (all : ℕ) (low : ℕ) (above : Shadow.Run)
  (points : Shadow.Run) (t : List Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_tables_loop1.body i all low
      above points t iter1 self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_tables_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (i : Std.Usize) (all : Std.Usize) (low : Std.Usize) (above : machine.Run) (points : machine.Run) (t : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_tables_loop1 iter self i all low above points t) (windows.Program.window_tables_loop1 (abs iter) (abs self) (abs i) (abs all) (abs low) (abs above) (abs points) (abs t)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_tables_loop1 windows.Program.window_tables_loop1; sim

def windows.Program.window_tables_loop2.body
  (low : ℕ) (t : List Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← comb.SCALE
    let r1 ← comb.Run.elem r i
    let r2 ← Shadow.index t i
    let r3 ← comb.Run.elem r2 low
    let self1 ← comb.Program.mov self r1 r3
    ok (cont (iter1, self1))
theorem windows.Program.window_tables_loop2.body.sim {t₀} {d₀} (low : Std.Usize) (t : Std.Array machine.Run 2#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_tables_loop2.body low t iter self) (windows.Program.window_tables_loop2.body (abs low) (abs t) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_tables_loop2.body windows.Program.window_tables_loop2.body; sim

def windows.Program.window_tables_loop2
  (iter : Range ℕ) (self : Shadow.Program)
  (low : ℕ) (t : List Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => windows.Program.window_tables_loop2.body low t iter1
      self1)
    (iter.end + 1) (iter, self)
theorem windows.Program.window_tables_loop2.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (low : Std.Usize) (t : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_tables_loop2 iter self low t) (windows.Program.window_tables_loop2 (abs iter) (abs self) (abs low) (abs t)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_tables_loop2 windows.Program.window_tables_loop2; sim

def windows.Program.window_tables
  (self : Shadow.Program) (w : Shadow.Windows) (once : Shadow.Shape) :
  M (ℕ × Shadow.Program)
  := do
  if w.tables = 1
  then
    let (s, _) ← ok ((), ())
    let (i, self1, _) ←
      comb.Program.new_comb self { once with columns := 1 } s true
    ok (i, self1)
  else
    let r ← comb.PLANE
    let i ← Shadow.add r.at r.n
    let all ← Shadow.mul w.tables w.teeth
    let low ← Shadow.sub all w.tables
    let i1 ← Shadow.add all 1
    let (a, self1, f) ←
      comb.Program.takes self i
        ([ 2, i1, i1, i1, i1 ])
    let above ← Shadow.index a 0
    let x ← Shadow.index a 1
    let n ← Shadow.index a 2
    let z ← Shadow.index a 3
    let h ← Shadow.index a 4
    let self2 ←
      windows.Program.window_tables_loop0 { start := 0, «end» := all }
        self1 w.tables w.teeth w.gap x n z h
    let r1 ← comb.Run.slice x 0 all
    let r2 ← comb.Run.slice n 0 all
    let r3 ← comb.Run.slice z 0 all
    let r4 ← comb.Run.slice h 0 all
    let self3 ←
      formulas.Program.plane_leave self2 f
        ([ r1, r2, r3, r4 ])
    let r5 ← comb.Run.elem x all
    let r6 ← comb.NOUGHT
    let self4 ← comb.Program.mov self3 r5 r6
    let r7 ← comb.Run.elem n all
    let self5 ← comb.Program.mov self4 r7 r6
    let r8 ← comb.Run.elem z all
    let i2 ← machine.T2
    let self6 ← comb.Program.set self5 r8 i2
    let self7 ← formulas.Program.common self6 f x n z above
    let (points, self8, f1) ← Shadow.take self7 f 64
    let self9 ←
      windows.Program.window_tables_loop1
        { start := 0, «end» := 2 } self8 w.tables all low above
        points ([ x, n ])
    let r9 ← comb.Run.slice points 0 32
    let r10 ← comb.Run.slice points 32 64
    let i3 ← Shadow.add low 1
    let r11 ← comb.Run.slice x 0 i3
    let r12 ← comb.Run.slice n 0 i3
    let i4 ← Shadow.sub w.teeth 1
    let self10 ←
      formulas.Program.grow self9 f1 ([ r9, r10, r11, r12 ])
        w.tables i4
    let self11 ←
      windows.Program.window_tables_loop2
        { start := 0, «end» := 2 } self10 low
        ([ x, n ])
    ok (points.at, self11)
theorem windows.Program.window_tables.sim {t₀} {d₀} (B : E.Blind) (self : comb.Program) (w : windows.Windows) (once : comb.Shape) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.windows.Program.window_tables self w once) (windows.Program.window_tables (abs self) (abs w) (abs once)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.windows.Program.window_tables windows.Program.window_tables; sim

def curve.Program.write_programs
  (self : Shadow.Program) (c : Shadow.Parameters) (words : Unit) :
  M (((List ℕ) × ℕ × (List ℕ))
    × Shadow.Program × (Unit))
  := do
  let start := List.replicate 22 0
  let «public» ← Shadow.index c.shapes 0
  let secret ← Shadow.index c.shapes 1
  let once ← Shadow.index c.shapes 2
  let alone ← Shadow.index c.shapes 3
  let i ← curve.SIGN
  let (self1, words1, start1) ←
    curve.Program.write_programs_loop0
      { start := curve.PUBLIC_KEY, «end» := i } self c.method words secret once
      start
  let self2 ← curve.Program.sign self1 secret false
  let i1 ← Shadow.index start1 i
  let (i2, self3, words2) ← Shadow.save self2 words1 i1
  let i3 ← curve.SCALARS
  let start2 ← update start1 i3 i2
  let self4 ← curve.Program.begin self3
  let i4 ← machine.T0
  let self5 ← curve.Program.scalar self4 i4 0
  let i5 ← machine.T1
  let self6 ← curve.Program.scalar self5 i5 1
  let self7 ← comb.Program.invert self6 i5 i5 machine.N true
  let i6 ← machine.REDUCE
  let i7 ← machine.T2
  let self8 ← curve.Program.word_op self7 i6 0 i7 i7 machine.N
  let self9 ← curve.Program.wmul self8 i7 i5
  let self10 ← curve.Program.wmul self9 i5 i4
  let self11 ←
    comb.Program.emit self10 machine.END 0 0 0 0
  let i8 ← Shadow.index start2 i3
  let (i9, self12, words3) ← Shadow.save self11 words2 i8
  let i10 ← curve.PREPARED
  let start3 ← update start2 i10 i9
  let i11 ← Shadow.index start3 i10
  let r ← comb.RESULT
  let (i12, self13) ←
    comb.Program.sum self12 «public» ([ i7, i5 ]) r false
      once false
  let i13 ← Shadow.add i11 i12
  let i14 ← curve.PREPARED_SUM
  let start4 ← update start3 i14 i13
  let r1 ← comb.Run.elem r 2
  let i15 ← machine.T3
  let self14 ← comb.Program.get self13 i15 r1
  let self15 ←
    comb.Program.emit self14 machine.END 0 0 0 0
  let i16 ← Shadow.index start4 i10
  let (i17, self16, words4) ← Shadow.save self15 words3 i16
  let i18 ← curve.ONCE_BOTH
  let start5 ← update start4 i18 i17
  let i19 ← Shadow.index start5 i18
  let (i20, self17) ←
    comb.Program.sum self16 alone ([ i7, i5 ]) r false once
      true
  let i21 ← Shadow.add i19 i20
  let i22 ← curve.ONCE_BOTH_SUM
  let start6 ← update start5 i22 i21
  let r2 ← comb.Run.elem r 2
  let self18 ← comb.Program.get self17 i15 r2
  let self19 ←
    comb.Program.emit self18 machine.END 0 0 0 0
  let i23 ← Shadow.index start6 i18
  let (i24, self20, words5) ← Shadow.save self19 words4 i23
  let i25 ← curve.ONCE_KEY
  let start7 ← update start6 i25 i24
  let a := List.replicate 2 i5
  let (_, self21) ← comb.Program.sum self20 once a r true once false
  let self22 ←
    comb.Program.emit self21 machine.END 0 0 0 0
  let i26 ← Shadow.index start7 i25
  let (i27, self23, words6) ← Shadow.save self22 words5 i26
  let i28 ← curve.ONCE_G
  let start8 ← update start7 i28 i27
  let i29 ← Shadow.index start8 i28
  let a1 := List.replicate 2 i7
  let r3 ← comb.SECOND
  let (i30, self24) ← comb.Program.sum self23 alone a1 r3 true once false
  let i31 ← Shadow.add i29 i30
  let i32 ← curve.ONCE_G_SUM
  let start9 ← update start8 i32 i31
  let self25 ← curve.Program.join_points self24
  let self26 ←
    comb.Program.emit self25 machine.END 0 0 0 0
  let i33 ← Shadow.index start9 i28
  let (i34, self27, words7) ← Shadow.save self26 words6 i33
  let i35 ← curve.COMPARE
  let start10 ← update start9 i35 i34
  let r4 ← comb.Run.elem r3 0
  let self28 ← comb.Program.set self27 r4 i4
  let r5 ← comb.Run.elem r3 0
  let r6 ← comb.Run.elem r3 0
  let r7 ← comb.Run.elem r 2
  let self29 ← comb.Program.mul self28 r5 r6 r7
  let r8 ← comb.Run.elem r3 0
  let r9 ← comb.Run.elem r 0
  let r10 ← comb.Run.elem r3 0
  let self30 ← comb.Program.sub self29 r8 r9 r10
  let r11 ← comb.Run.elem r3 0
  let self31 ← comb.Program.get self30 i15 r11
  let r12 ← comb.Run.elem r 2
  let self32 ← comb.Program.get self31 i7 r12
  let self33 ←
    comb.Program.emit self32 machine.END 0 0 0 0
  let i36 ← Shadow.index start10 i35
  let (i37, self34, words8) ← Shadow.save self33 words7 i36
  let i38 ← curve.ON_CURVE
  let start11 ← update start10 i38 i37
  let y ← comb.Run.elem r 2
  let self35 ← curve.Program.begin self34
  let r13 ← comb.Run.elem r 0
  let self36 ← comb.Program.set self35 r13 i4
  let r14 ← comb.Run.elem r 1
  let self37 ← comb.Program.set self36 r14 i5
  let r15 ← comb.Run.elem r 1
  let r16 ← comb.Run.elem r 1
  let r17 ← comb.Run.elem r 1
  let self38 ← comb.Program.add self37 r15 r16 r17
  let r18 ← comb.PLANE
  let i39 ← Shadow.add r18.at r18.n
  let r19 ← comb.Run.slice r18 4 8
  let self39 ← formulas.Program.plane_enter self38 i39 r19 r y
  let r20 ← comb.Run.elem r 3
  let self40 ← comb.Program.set self39 r20 i15
  let r21 ← comb.Run.elem r 3
  let self41 ← comb.Program.sub self40 y y r21
  let self42 ← comb.Program.get self41 i15 y
  let self43 ←
    comb.Program.emit self42 machine.END 0 0 0 0
  let i40 ← Shadow.index start11 i38
  let (i41, self44, words9) ← Shadow.save self43 words8 i40
  let i42 ← curve.ONCE_COMB
  let start12 ← update start11 i42 i41
  let (s, _) ← ok ((), ())
  let (made, self45, _) ← comb.Program.new_comb self44 once s true
  let self46 ←
    comb.Program.emit self45 machine.END 0 0 0 0
  let i43 ← Shadow.index start12 i42
  let (i44, self47, words10) ← Shadow.save self46 words9 i43
  let i45 ← curve.ROUTINE_SUM
  let start13 ← update start12 i45 i44
  let i46 ← Shadow.index start13 i45
  let (i47, self48, words11) ← curve.Program.routine_sum self47 words10 i46
  let start14 ← update start13 i45 i47
  let i48 ← Shadow.index start14 i45
  let (i49, self49, words12) ← Shadow.save self48 words11 i48
  let i50 ← curve.POINT_CHECK
  let start15 ← update start14 i50 i49
  let self50 ← curve.Program.point_check self49
  let i51 ← Shadow.index start15 i50
  let (i52, self51, words13) ← Shadow.save self50 words12 i51
  let i53 ← curve.TIMES_KEY
  let start16 ← update start15 i53 i52
  let self52 ← curve.Program.times_key self51
  let i54 ← Shadow.index start16 i53
  let (i55, self53, words14) ← Shadow.save self52 words13 i54
  let i56 ← curve.KEY_BY
  let a2 ← update start16 i56 i55
  let i57 ← curve.PROGRAMS
  let (self54, words15, start17) ←
    curve.Program.write_programs_loop1 { start := i56, «end» := i57 } self53
      words14 secret a2
  let i58 ← num (c.method &&& 255)
  if i58 = 0
  then
    let a3 := List.replicate 2 0
    ok ((start17, made, a3), self54, words15)
  else
    let i59 ← num (c.method &&& 255)
    let w ← windows.Windows.new i59 self54.field.bits
    let i60 ← Shadow.index start17 i57
    let «at» ← Shadow.add i60 27
    let i61 ← Shadow.mul machine.SLOT machine.N
    let s1 ←
      Shadow.tail c.constants i61
    let i62 ← Shadow.divCeil self54.field.bits 64
    let k ← windows.Windows.constants w s1 i62
    let i63 ← Shadow.index start17 i57
    let s3 ← Shadow.flat k
    let words16 ← Shadow.putW words15 i63 s3
    let (entries, self55) ← windows.Program.window_tables self54 w once
    let self56 ←
      comb.Program.emit self55 machine.END 0 0 0 0
    let (i64, self57, words17) ← Shadow.save self56 words16 «at»
    let start18 ← update start17 i57 i64
    ok ((start18, made, [ «at», entries ]), self57, words17)
theorem curve.Program.write_programs.sim {t₀} (B : E.Blind) (self : comb.Program) (c : comb.Parameters) (words : Slice Std.U64) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.Program.write_programs self c words) (curve.Program.write_programs (abs self) (abs c) (abs words)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.Program.write_programs curve.Program.write_programs; sim

end NistP.Small.Aeneas.Shadow
