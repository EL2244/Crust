import NistP.Small.Aeneas.Writers.Shadow
/-! # The shadows of the writers (written by tools-aeneas/shadow_extra.py) -/
namespace NistP.Small.Aeneas.Shadow
open _root_.Aeneas _root_.Aeneas.Std ControlFlow fastp
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
variable {E : Env} {w : World}
unseal fastp.machine.SLOT fastp.machine.SLOTS fastp.comb.PIECE fastp.comb.FIRST fastp.machine.N fastp.machine.HALF fastp.windows.TABLES fastp.comb.POINTS fastp.windows.GIVEN fastp.windows.ZERO_AT fastp.windows.ENTER fastp.windows.RESULTS fastp.windows.SPARE fastp.machine.P fastp.comb.FROM_START fastp.machine.END fastp.curve.PUBLIC_KEY fastp.curve.JAC fastp.curve.OPEN_BYTE fastp.curve.public.MULTIPLY fastp.machine.CAPACITY fastp.curve.public.APART fastp.curve.public.ENTRIES fastp.curve.public.PIECE_BYTES fastp.curve.public.BANDS_AT fastp.curve.public.SUM_X fastp.curve.public.RUN fastp.curve.public.CHAIN
attribute [local irreducible] M
macro_rules | `(tactic| same) => `(tactic| (simp only [fastp.curve.public.LIFTED, fastp.curve.public.SHARED, fastp.curve.public.Program.write_heads.PLACE, abs_make, List.map_cons, List.map_nil]; rfl))

def curve.public.MULTIPLY : ℕ := 0

def curve.public.BASES.steps : M ℕ := Shadow.add 0 1
def curve.public.BASES : M ℕ := ok 1
unseal M in
theorem curve.public.BASES.sim : Sim E w fastp.curve.public.BASES curve.public.BASES fun _ => w :=
  .use (x := curve.public.BASES.steps) (by unfold fastp.curve.public.BASES curve.public.BASES.steps; sim) rfl fun _ => rfl

def curve.public.STASH : M Shadow.Run := Shadow.run 72 32
theorem curve.public.STASH.sim  :
    Sim E w (fastp.curve.public.STASH ) (curve.public.STASH ) fun _ => w := by
  unfold fastp.curve.public.STASH curve.public.STASH; sim

def curve.public.eights
  (r : Shadow.Run) : M (List Shadow.Run) := do
  let r1 ← comb.Run.slice r 0 8
  let r2 ← comb.Run.slice r 8 16
  let r3 ← comb.Run.slice r 16 24
  let r4 ← comb.Run.slice r 24 32
  ok ([ r1, r2, r3, r4 ])
theorem curve.public.eights.sim (r : machine.Run) :
    Sim E w (fastp.curve.public.eights r) (curve.public.eights (abs r)) fun _ => w := by
  unfold fastp.curve.public.eights curve.public.eights; sim

def curve.public.HALVES.steps : M ℕ := do
  let i ← Shadow.add 0 1
  Shadow.add i 1
def curve.public.HALVES : M ℕ := ok 2
unseal M in
theorem curve.public.HALVES.sim : Sim E w fastp.curve.public.HALVES curve.public.HALVES fun _ => w :=
  .use (x := curve.public.HALVES.steps) (by unfold fastp.curve.public.HALVES curve.public.HALVES.steps; sim) rfl fun _ => rfl

def curve.public.HALVES_SUM.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  Shadow.add i1 1
def curve.public.HALVES_SUM : M ℕ := ok 3
unseal M in
theorem curve.public.HALVES_SUM.sim : Sim E w fastp.curve.public.HALVES_SUM curve.public.HALVES_SUM fun _ => w :=
  .use (x := curve.public.HALVES_SUM.steps) (by unfold fastp.curve.public.HALVES_SUM curve.public.HALVES_SUM.steps; sim) rfl fun _ => rfl

def curve.public.EQUAL.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  Shadow.add i2 1
def curve.public.EQUAL : M ℕ := ok 4
unseal M in
theorem curve.public.EQUAL.sim : Sim E w fastp.curve.public.EQUAL curve.public.EQUAL fun _ => w :=
  .use (x := curve.public.EQUAL.steps) (by unfold fastp.curve.public.EQUAL curve.public.EQUAL.steps; sim) rfl fun _ => rfl

def curve.public.Program.all_zero_loop.body
  (i : ℕ) (n : ℕ) (self : Shadow.Program) (n1 : ℕ) :
  M (ControlFlow (Shadow.Program × ℕ) Shadow.Program)
  := do
  if n1 > 1
  then
    let i1 ← Shadow.div n1 2
    let a ← comb.Run.slice { «at» := i, n } 0 i1
    let i2 ← Shadow.sub n1 i1
    let b ← comb.Run.slice { «at» := i, n } i2 n1
    let self1 ← comb.Program.sqr self a a
    let self2 ← comb.Program.sqr self1 b b
    let self3 ← comb.Program.add self2 a a b
    let n2 ← Shadow.sub n1 i1
    ok (cont (self3, n2))
  else ok (done self)
theorem curve.public.Program.all_zero_loop.body.sim {t₀} {d₀} (i : Std.Usize) (n : Std.Usize) (self : comb.Program) (n1 : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.all_zero_loop.body i n self n1) (curve.public.Program.all_zero_loop.body (abs i) (abs n) (abs self) (abs n1)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.all_zero_loop.body curve.public.Program.all_zero_loop.body; sim

def curve.public.Program.all_zero_loop
  (self : Shadow.Program) (i : ℕ) (n : ℕ) (n1 : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (self1, n2) => curve.public.Program.all_zero_loop.body i n self1 n2)
    (n + 1) (self, n1)
theorem curve.public.Program.all_zero_loop.sim {t₀} {d₀} (self : comb.Program) (i : Std.Usize) (n : Std.Usize) (n1 : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.all_zero_loop self i n n1) (curve.public.Program.all_zero_loop (abs self) (abs i) (abs n) (abs n1)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.all_zero_loop curve.public.Program.all_zero_loop; sim

def curve.public.Program.all_zero
  (self : Shadow.Program) (v : Shadow.Run) : M Shadow.Program := do
  curve.public.Program.all_zero_loop self v.at v.n v.n
theorem curve.public.Program.all_zero.sim {t₀} {d₀} (self : comb.Program) (v : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.all_zero self v) (curve.public.Program.all_zero (abs self) (abs v)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.all_zero curve.public.Program.all_zero; sim

def curve.public.EIGHT_KEYS.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  Shadow.add i3 1
def curve.public.EIGHT_KEYS : M ℕ := ok 5
unseal M in
theorem curve.public.EIGHT_KEYS.sim : Sim E w fastp.curve.public.EIGHT_KEYS curve.public.EIGHT_KEYS fun _ => w :=
  .use (x := curve.public.EIGHT_KEYS.steps) (by unfold fastp.curve.public.EIGHT_KEYS curve.public.EIGHT_KEYS.steps; sim) rfl fun _ => rfl

def machine.CAPACITY : ℕ := 600

def curve.public.PARKED : M Shadow.Run := do
  let i ← Shadow.sub machine.CAPACITY 64
  Shadow.run i 48
theorem curve.public.PARKED.sim  :
    Sim E w (fastp.curve.public.PARKED ) (curve.public.PARKED ) fun _ => w := by
  unfold fastp.curve.public.PARKED curve.public.PARKED; sim

def curve.public.Program.load
  (self : Shadow.Program) (slot : ℕ) (input : ℕ) (i : ℕ)
  :
  M Shadow.Program
  := do
  let size ← Shadow.divCeil self.field.bits 8
  let i1 ← Shadow.mul machine.SLOT slot
  let i2 ← Shadow.mul size i
  let i3 ← machine.LOAD
  comb.Program.emit self i3 size i1 input i2
theorem curve.public.Program.load.sim {t₀} {d₀} (self : comb.Program) (slot : Std.Usize) (input : Std.Usize) (i : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.load self slot input i) (curve.public.Program.load (abs self) (abs slot) (abs input) (abs i)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.load curve.public.Program.load; sim

def curve.public.Program.eight_sums_loop0_loop0.body
  (r : Shadow.Run) (r1 : Shadow.Run) (input : ℕ) (i : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    if j != 1
    then
      let i1 ← Shadow.mul 8 j
      let i2 ← Shadow.add i1 i
      let r2 ← comb.Run.elem r i2
      let r3 ← comb.Run.elem r1 j
      let self1 ← comb.Program.mov self r2 r3
      ok (cont (iter1, self1))
    else
      if input = 0
      then
        let i1 ← Shadow.mul 8 j
        let i2 ← Shadow.add i1 i
        let r2 ← comb.Run.elem r i2
        let r3 ← comb.Run.elem r1 j
        let self1 ← comb.Program.mov self r2 r3
        ok (cont (iter1, self1))
      else ok (cont (iter1, self))
theorem curve.public.Program.eight_sums_loop0_loop0.body.sim {t₀} {d₀} (r : machine.Run) (r1 : machine.Run) (input : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.eight_sums_loop0_loop0.body r r1 input i iter self) (curve.public.Program.eight_sums_loop0_loop0.body (abs r) (abs r1) (abs input) (abs i) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.eight_sums_loop0_loop0.body curve.public.Program.eight_sums_loop0_loop0.body; sim

def curve.public.Program.eight_sums_loop0_loop0
  (r : Shadow.Run) (r1 : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (input : ℕ) (i : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.eight_sums_loop0_loop0.body r
      r1 input i iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.eight_sums_loop0_loop0.sim {t₀} {d₀} (r : machine.Run) (r1 : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (input : Std.Usize) (i : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.eight_sums_loop0_loop0 r r1 iter self input i) (curve.public.Program.eight_sums_loop0_loop0 (abs r) (abs r1) (abs iter) (abs self) (abs input) (abs i)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.eight_sums_loop0_loop0 curve.public.Program.eight_sums_loop0_loop0; sim

def curve.public.Program.eight_sums_loop0.body
  (r : Shadow.Run) (s : Shadow.Shape) (input : ℕ) («by» : ℕ)
  (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) («at» : ℕ) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × (Unit) × ℕ) (Shadow.Program × (Unit) × ℕ))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, words, «at»))
  | some i =>
    let i1 ← machine.T0
    let self1 ← curve.public.Program.load self i1 input i
    let i2 ← machine.CHECK
    let self2 ← curve.Program.word_op self1 i2 0 0 i1 machine.N
    let self3 ←
      if input = 1
      then
        do
        let i3 ← Shadow.add 8 i
        let r1 ← comb.Run.elem r i3
        comb.Program.set self2 r1 i1
      else ok self2
    let self4 ← curve.Program.wmul self3 i1 machine.HALF
    let a := List.replicate 2 i1
    let r1 ← comb.RESULT
    let (_, self5) ← comb.Program.sum self4 s a r1 («by» = 3) s false
    let self6 ←
      curve.public.Program.eight_sums_loop0_loop0 r r1
        { start := 0, «end» := 4 } self5 input i
    let (at1, self7, words1) ← Shadow.save self6 words «at»
    ok (cont (iter1, self7, words1, at1))
theorem curve.public.Program.eight_sums_loop0.body.sim {t₀} (B : E.Blind) (r : machine.Run) (s : comb.Shape) (input : Std.Usize) («by» : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) («at» : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.eight_sums_loop0.body r s input «by» iter self words «at») (curve.public.Program.eight_sums_loop0.body (abs r) (abs s) (abs input) (abs «by») (abs iter) (abs self) (abs words) (abs «at»)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.eight_sums_loop0.body curve.public.Program.eight_sums_loop0.body; sim

def curve.public.Program.eight_sums_loop0
  (r : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) (s : Shadow.Shape) (input : ℕ) («by» : ℕ)
  (words : Unit) («at» : ℕ) :
  M (Shadow.Program × (Unit) × ℕ)
  := do
  loop
    (fun (iter1, self1, words1, at1) =>
      curve.public.Program.eight_sums_loop0.body r s input «by» iter1 self1
      words1 at1)
    (iter.end + 1) (iter, self, words, «at»)
theorem curve.public.Program.eight_sums_loop0.sim {t₀} (B : E.Blind) (r : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (s : comb.Shape) (input : Std.Usize) («by» : Std.Usize) (words : Slice Std.U64) («at» : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.eight_sums_loop0 r iter self s input «by» words «at») (curve.public.Program.eight_sums_loop0 (abs r) (abs iter) (abs self) (abs s) (abs input) (abs «by») (abs words) (abs «at»)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.eight_sums_loop0 curve.public.Program.eight_sums_loop0; sim

def curve.public.Program.eight_sums
  (self : Shadow.Program) (s : Shadow.Shape) (input : ℕ) («by» : ℕ)
  (words : Unit) («at» : ℕ) :
  M (ℕ × Shadow.Program × (Unit))
  := do
  let i ← Shadow.mul 8 «by»
  let i1 ← Shadow.add i 8
  let r ← curve.public.PARKED
  let z ← comb.Run.slice r i i1
  let others ← Shadow.run comb.POINTS 8
  let (self1, words1, at1) ←
    curve.public.Program.eight_sums_loop0 r
      { start := 0, «end» := 8 } self s input «by» words «at»
  let i2 ← Shadow.add others.at others.n
  let r1 ← comb.RESULT
  let r2 ← comb.Run.elem r1 0
  let self2 ← formulas.Program.cofactors self1 i2 others r2 z
  let r3 ← comb.Run.elem r1 0
  let i3 ← machine.T3
  let self3 ← comb.Program.get self2 i3 r3
  let i4 ← machine.CHECK
  let self4 ← curve.Program.word_op self3 i4 0 0 i3 machine.P
  let self5 ← comb.Program.invert self4 i3 i3 machine.P false
  let r4 ← comb.Run.elem r1 0
  let self6 ← comb.Program.set self5 r4 i3
  let r5 ← comb.Run.elem r1 0
  let self7 ← comb.Program.mul self6 z others r5
  ok (at1, self7, words1)
theorem curve.public.Program.eight_sums.sim {t₀} (B : E.Blind) (self : comb.Program) (s : comb.Shape) (input : Std.Usize) («by» : Std.Usize) (words : Slice Std.U64) («at» : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.eight_sums self s input «by» words «at») (curve.public.Program.eight_sums (abs self) (abs s) (abs input) (abs «by») (abs words) (abs «at»)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.eight_sums curve.public.Program.eight_sums; sim

def machine.HALF_Y.steps : M ℕ := do
  let i ← Shadow.add 8 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  Shadow.add i2 1
def machine.HALF_Y : M ℕ := ok 12
unseal M in
theorem machine.HALF_Y.sim : Sim E w fastp.machine.HALF_Y machine.HALF_Y fun _ => w :=
  .use (x := machine.HALF_Y.steps) (by unfold fastp.machine.HALF_Y machine.HALF_Y.steps; sim) rfl fun _ => rfl

def curve.public.Program.store_eight_loop0.body
  (size : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← curve.public.PARKED
    let r1 ← comb.Run.elem r i
    let i1 ← machine.T0
    let self1 ← comb.Program.get self i1 r1
    let i2 ← Shadow.rem i 8
    let i3 ← Shadow.mul 2 i2
    let i4 ← Shadow.div i 8
    let i5 ← Shadow.add i3 i4
    let i6 ← Shadow.mul size i5
    let i7 ← Shadow.mul machine.SLOT i1
    let i8 ← machine.STORE
    let self2 ← comb.Program.emit self1 i8 size i6 i7 0
    ok (cont (iter1, self2))
theorem curve.public.Program.store_eight_loop0.body.sim {t₀} {d₀} (size : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.store_eight_loop0.body size iter self) (curve.public.Program.store_eight_loop0.body (abs size) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.store_eight_loop0.body curve.public.Program.store_eight_loop0.body; sim

def curve.public.Program.store_eight_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (size : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.store_eight_loop0.body size
      iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.store_eight_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (size : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.store_eight_loop0 iter self size) (curve.public.Program.store_eight_loop0 (abs iter) (abs self) (abs size)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.store_eight_loop0 curve.public.Program.store_eight_loop0; sim

def curve.public.Program.store_eight_loop1.body
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← Shadow.mul 248 j
    let i1 ← Shadow.add 1 i
    let i2 ← Shadow.sub machine.CAPACITY 8
    let i3 ← Shadow.sub i2 i1
    let i4 ← num (min i3 248)
    let r ← Shadow.run i1 i4
    let r1 ← comb.NOUGHT
    let self1 ← comb.Program.mov self r r1
    ok (cont (iter1, self1))
theorem curve.public.Program.store_eight_loop1.body.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.store_eight_loop1.body iter self) (curve.public.Program.store_eight_loop1.body (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.store_eight_loop1.body curve.public.Program.store_eight_loop1.body; sim

def curve.public.Program.store_eight_loop1
  (iter : Range ℕ) (self : Shadow.Program) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.store_eight_loop1.body iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.store_eight_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.store_eight_loop1 iter self) (curve.public.Program.store_eight_loop1 (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.store_eight_loop1 curve.public.Program.store_eight_loop1; sim

def curve.public.Program.store_eight
  (self : Shadow.Program) : M Shadow.Program := do
  let size ← Shadow.divCeil self.field.bits 8
  let self1 ←
    curve.public.Program.store_eight_loop0
      { start := 0, «end» := 16 } self size
  let i ← Shadow.sub machine.CAPACITY 9
  let i1 ← Shadow.divCeil i 248
  let self2 ←
    curve.public.Program.store_eight_loop1 { start := 0, «end» := i1 }
      self1
  comb.Program.emit self2 machine.END 1 0 0 0
theorem curve.public.Program.store_eight.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.store_eight self) (curve.public.Program.store_eight (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.store_eight curve.public.Program.store_eight; sim

def curve.public.EIGHT_SIGNATURES.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  Shadow.add i4 1
def curve.public.EIGHT_SIGNATURES : M ℕ := ok 6
unseal M in
theorem curve.public.EIGHT_SIGNATURES.sim : Sim E w fastp.curve.public.EIGHT_SIGNATURES curve.public.EIGHT_SIGNATURES fun _ => w :=
  .use (x := curve.public.EIGHT_SIGNATURES.steps) (by unfold fastp.curve.public.EIGHT_SIGNATURES curve.public.EIGHT_SIGNATURES.steps; sim) rfl fun _ => rfl

def curve.public.Program.eight_signatures_loop0.body
  (n : Shadow.Run) (products : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    if i > 0
    then
      let i1 ← machine.T0
      let r ← comb.Run.elem n i
      let self1 ← comb.Program.get self i1 r
      let self2 ←
        if i > 0
        then do
             let i2 ← machine.T1
             curve.Program.wmul self1 i2 i1
        else ok self1
      let r1 ← comb.Run.elem products i
      let i2 ← machine.T1
      let self3 ← comb.Program.set self2 r1 i2
      ok (cont (iter1, self3))
    else
      let i1 ← machine.T1
      let r ← comb.Run.elem n i
      let self1 ← comb.Program.get self i1 r
      let self2 ←
        if i > 0
        then do
             let i2 ← machine.T0
             curve.Program.wmul self1 i1 i2
        else ok self1
      let r1 ← comb.Run.elem products i
      let self3 ← comb.Program.set self2 r1 i1
      ok (cont (iter1, self3))
theorem curve.public.Program.eight_signatures_loop0.body.sim {t₀} {d₀} (n : machine.Run) (products : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.eight_signatures_loop0.body n products iter self) (curve.public.Program.eight_signatures_loop0.body (abs n) (abs products) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.eight_signatures_loop0.body curve.public.Program.eight_signatures_loop0.body; sim

def curve.public.Program.eight_signatures_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (n : Shadow.Run) (products : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.eight_signatures_loop0.body n
      products iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.eight_signatures_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (n : machine.Run) (products : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.eight_signatures_loop0 iter self n products) (curve.public.Program.eight_signatures_loop0 (abs iter) (abs self) (abs n) (abs products)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.eight_signatures_loop0 curve.public.Program.eight_signatures_loop0; sim

def curve.public.Program.eight_signatures_loop1.body
  (i : ℕ) (i1 : ℕ) (i2 : ℕ) (x : Shadow.Run)
  (n : Shadow.Run) (digests : Shadow.Run) (products : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i3 ← Shadow.sub 7 j
    let self1 ← curve.public.Program.load self i1 0 i3
    let i4 ← machine.CHECK
    let self2 ← curve.Program.word_op self1 i4 0 0 i1 machine.N
    let i5 ← machine.RR
    let self3 ← curve.Program.wmul self2 i1 i5
    let r ← comb.Run.elem x i3
    let i6 ← machine.T0
    let self4 ← comb.Program.get self3 i6 r
    let self5 ← curve.Program.word_op self4 i2 0 i6 i6 machine.N
    let self6 ← curve.Program.word_op self5 i4 0 0 i6 machine.N
    let self7 ← comb.Program.set self6 r i6
    let self8 ← curve.Program.wmul self7 i1 i6
    let r1 ← comb.Run.elem digests i3
    let i7 ← machine.T2
    let self9 ← comb.Program.get self8 i7 r1
    let self10 ← curve.Program.word_op self9 i 0 i1 i1 i7
    let self11 ← curve.Program.word_op self10 i2 0 i1 i1 machine.N
    let self12 ←
      if i3 > 0
      then
        do
        let i8 ← Shadow.sub i3 1
        let r2 ← comb.Run.elem products i8
        let self13 ← comb.Program.get self11 i7 r2
        curve.Program.wmul self13 i1 i7
      else ok self11
    let self13 ← curve.Program.wmul self12 i1 machine.HALF
    let self14 ← curve.Program.word_op self13 i4 0 0 i1 machine.N
    let self15 ←
      if i3 > 0
      then
        do
        let r2 ← comb.Run.elem n i3
        let self16 ← comb.Program.get self14 i6 r2
        curve.Program.wmul self16 machine.HALF i6
      else ok self14
    let r2 ← comb.Run.elem n i3
    let self16 ← comb.Program.set self15 r2 i1
    ok (cont (iter1, self16))
theorem curve.public.Program.eight_signatures_loop1.body.sim {t₀} {d₀} (i : Std.U64) (i1 : Std.Usize) (i2 : Std.U64) (x : machine.Run) (n : machine.Run) (digests : machine.Run) (products : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.eight_signatures_loop1.body i i1 i2 x n digests products iter self) (curve.public.Program.eight_signatures_loop1.body (abs i) (abs i1) (abs i2) (abs x) (abs n) (abs digests) (abs products) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.eight_signatures_loop1.body curve.public.Program.eight_signatures_loop1.body; sim

def curve.public.Program.eight_signatures_loop1
  (i : ℕ) (i1 : ℕ) (i2 : ℕ)
  (iter : Range ℕ) (self : Shadow.Program)
  (x : Shadow.Run) (n : Shadow.Run) (digests : Shadow.Run)
  (products : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.eight_signatures_loop1.body i
      i1 i2 x n digests products iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.eight_signatures_loop1.sim {t₀} {d₀} (i : Std.U64) (i1 : Std.Usize) (i2 : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (x : machine.Run) (n : machine.Run) (digests : machine.Run) (products : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.eight_signatures_loop1 i i1 i2 iter self x n digests products) (curve.public.Program.eight_signatures_loop1 (abs i) (abs i1) (abs i2) (abs iter) (abs self) (abs x) (abs n) (abs digests) (abs products)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.eight_signatures_loop1 curve.public.Program.eight_signatures_loop1; sim

def curve.public.Program.eight_signatures
  (self : Shadow.Program) : M Shadow.Program := do
  let r ← curve.public.PARKED
  let x ← comb.Run.slice r 0 8
  let n ← comb.Run.slice r 8 16
  let digests ← comb.Run.slice r 32 40
  let products ← comb.Run.slice r 40 48
  let r1 ← comb.Run.slice r 16 24
  let self1 ← comb.Program.mul self x x r1
  let self2 ←
    curve.public.Program.eight_signatures_loop0
      { start := 0, «end» := 8 } self1 n products
  let i ← machine.WADD
  let i1 ← machine.T1
  let i2 ← machine.ZERO
  let self3 ← curve.Program.word_op self2 i 0 machine.HALF i1 i2
  let self4 ←
    comb.Program.invert self3 machine.HALF machine.HALF machine.N false
  let self5 ←
    curve.Program.word_op self4 i 0 machine.HALF machine.HALF
      machine.HALF
  let i3 ← machine.REDUCE
  let self6 ←
    curve.Program.word_op self5 i3 0 machine.HALF machine.HALF machine.N
  let self7 ←
    curve.public.Program.eight_signatures_loop1 i i1 i3
      { start := 0, «end» := 8 } self6 x n digests products
  curve.public.Program.store_eight self7
theorem curve.public.Program.eight_signatures.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.eight_signatures self) (curve.public.Program.eight_signatures (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.eight_signatures curve.public.Program.eight_signatures; sim

def curve.public.RANGE.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  Shadow.add i5 1
def curve.public.RANGE : M ℕ := ok 7
unseal M in
theorem curve.public.RANGE.sim : Sim E w fastp.curve.public.RANGE curve.public.RANGE fun _ => w :=
  .use (x := curve.public.RANGE.steps) (by unfold fastp.curve.public.RANGE curve.public.RANGE.steps; sim) rfl fun _ => rfl

def curve.public.APART : ℕ := 72

def curve.public.Program.write_range_loop.body
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← Shadow.sub 5 j
    let (self1, iter2) ←
      if i = 5
      then
        if i = 5
        then
          do
          let i1 ← machine.WADD
          let i2 ← machine.T2
          let i3 ← machine.ONE
          let self2 ← curve.Program.word_op self i1 0 i2 machine.N i3
          ok (self2, iter1)
        else
          do
          let i1 ← machine.WADD
          let i2 ← machine.T2
          let i3 ← machine.ONE
          let self2 ← curve.Program.word_op self i1 0 i2 machine.P i3
          ok (self2, iter1)
      else
        do
        let p ←
          if i = 3
          then
            if i = 5
            then
              do
              let i1 ← machine.WADD
              let i2 ← machine.T2
              let i3 ← machine.ONE
              curve.Program.word_op self i1 0 i2 machine.N i3
            else
              do
              let i1 ← machine.WADD
              let i2 ← machine.T2
              let i3 ← machine.ONE
              curve.Program.word_op self i1 0 i2 machine.P i3
          else ok self
        ok (p, iter1)
    let i1 ← Shadow.divCeil self1.field.bits 8
    let i2 ← Shadow.rem i 2
    let i3 ← machine.T0
    let i4 ← Shadow.add i3 i2
    let i5 ← Shadow.mul machine.SLOT i4
    let i6 ← Shadow.mul curve.public.APART i
    let i7 ← machine.LOAD
    let self2 ← comb.Program.emit self1 i7 i1 i5 0 i6
    let i8 ← Shadow.add i3 i2
    let i9 ← Shadow.add i3 i2
    let i10 ← machine.WADD
    let i11 ← machine.ONE
    let self3 ← curve.Program.word_op self2 i10 0 i8 i9 i11
    let i12 ← Shadow.add i3 i2
    let i13 ← machine.CHECK
    let i14 ← machine.T2
    let self4 ← curve.Program.word_op self3 i13 0 0 i12 i14
    ok (cont (iter2, self4))
theorem curve.public.Program.write_range_loop.body.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_range_loop.body iter self) (curve.public.Program.write_range_loop.body (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_range_loop.body curve.public.Program.write_range_loop.body; sim

def curve.public.Program.write_range_loop
  (iter : Range ℕ) (self : Shadow.Program) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_range_loop.body iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_range_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_range_loop iter self) (curve.public.Program.write_range_loop (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_range_loop curve.public.Program.write_range_loop; sim

def curve.public.Program.write_range
  (self : Shadow.Program) : M Shadow.Program := do
  let self1 ←
    curve.public.Program.write_range_loop
      { start := 0, «end» := 6 } self
  comb.Program.emit self1 machine.END 0 0 0 0
theorem curve.public.Program.write_range.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_range self) (curve.public.Program.write_range (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_range curve.public.Program.write_range; sim

def curve.public.WEIGH.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  Shadow.add i6 1
def curve.public.WEIGH : M ℕ := ok 8
unseal M in
theorem curve.public.WEIGH.sim : Sim E w fastp.curve.public.WEIGH curve.public.WEIGH fun _ => w :=
  .use (x := curve.public.WEIGH.steps) (by unfold fastp.curve.public.WEIGH curve.public.WEIGH.steps; sim) rfl fun _ => rfl

def curve.public.WEIGHT.steps : M ℕ := do
  let i ← machine.WORK
  Shadow.add i 1
def curve.public.WEIGHT : M ℕ := ok 22
unseal M in
theorem curve.public.WEIGHT.sim : Sim E w fastp.curve.public.WEIGHT curve.public.WEIGHT fun _ => w :=
  .use (x := curve.public.WEIGHT.steps) (by unfold fastp.curve.public.WEIGHT curve.public.WEIGHT.steps; sim) rfl fun _ => rfl

def curve.public.BY.steps : M ℕ := machine.WORK
def curve.public.BY : M ℕ := ok 21
unseal M in
theorem curve.public.BY.sim : Sim E w fastp.curve.public.BY curve.public.BY fun _ => w :=
  .use (x := curve.public.BY.steps) (by unfold fastp.curve.public.BY curve.public.BY.steps; sim) rfl fun _ => rfl

def curve.public.Program.write_weigh_loop.body
  (i : ℕ) (i1 : ℕ) (i2 : ℕ) (i3 : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i4 =>
    let i5 ← Shadow.divCeil self.field.bits 8
    let i6 ← machine.T0
    let i7 ← Shadow.mul machine.SLOT i6
    let i8 ← Shadow.sub 5 i4
    let i9 ← Shadow.mul curve.public.APART i8
    let self1 ← comb.Program.emit self i1 i5 i7 0 i9
    let self2 ← curve.Program.wmul self1 i6 i
    let i10 ← machine.T1
    let i11 ← Shadow.add i10 i4
    let i12 ← Shadow.add i10 i4
    let self3 ← curve.Program.word_op self2 i2 0 i11 i12 i6
    let i13 ← Shadow.add i10 i4
    let i14 ← Shadow.add i10 i4
    let self4 ← curve.Program.word_op self3 i3 0 i13 i14 machine.N
    ok (cont (iter1, self4))
theorem curve.public.Program.write_weigh_loop.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.U64) (i2 : Std.U64) (i3 : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_weigh_loop.body i i1 i2 i3 iter self) (curve.public.Program.write_weigh_loop.body (abs i) (abs i1) (abs i2) (abs i3) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_weigh_loop.body curve.public.Program.write_weigh_loop.body; sim

def curve.public.Program.write_weigh_loop
  (i : ℕ) (i1 : ℕ) (i2 : ℕ) (i3 : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_weigh_loop.body i i1 i2
      i3 iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_weigh_loop.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.U64) (i2 : Std.U64) (i3 : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_weigh_loop i i1 i2 i3 iter self) (curve.public.Program.write_weigh_loop (abs i) (abs i1) (abs i2) (abs i3) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_weigh_loop curve.public.Program.write_weigh_loop; sim

def curve.public.Program.write_weigh
  (self : Shadow.Program) : M Shadow.Program := do
  let i ← curve.public.WEIGHT
  let i1 ← Shadow.mul machine.SLOT i
  let i2 ← machine.LOAD
  let self1 ← comb.Program.emit self i2 16 i1 1 0
  let i3 ← machine.WADD
  let self2 ← curve.Program.word_op self1 i3 0 i i i
  let i4 ← machine.T3
  let self3 ← curve.Program.word_op self2 i3 0 i i i4
  let i5 ← machine.REDUCE
  let self4 ← curve.Program.word_op self3 i5 0 i i machine.N
  let i6 ← curve.public.BY
  let self5 ← curve.Program.wmul self4 i i6
  let self6 ←
    curve.public.Program.write_weigh_loop i i2 i3 i5
      { start := 0, «end» := 2 } self5
  comb.Program.emit self6 machine.END 0 0 0 0
theorem curve.public.Program.write_weigh.sim {t₀} {d₀} (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_weigh self) (curve.public.Program.write_weigh (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_weigh curve.public.Program.write_weigh; sim

def curve.public.OPEN.steps : M ℕ := do
  let i ← Shadow.add 0 1
  let i1 ← Shadow.add i 1
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  let i6 ← Shadow.add i5 1
  let i7 ← Shadow.add i6 1
  Shadow.add i7 1
def curve.public.OPEN : M ℕ := ok 9
unseal M in
theorem curve.public.OPEN.sim : Sim E w fastp.curve.public.OPEN curve.public.OPEN fun _ => w :=
  .use (x := curve.public.OPEN.steps) (by unfold fastp.curve.public.OPEN curve.public.OPEN.steps; sim) rfl fun _ => rfl

def curve.public.band (c : Shadow.Field) : M ℕ := do
  if c.bits = 521
  then ok 88
  else ok 96
theorem curve.public.band.sim (c : field.Field) :
    Sim E w (fastp.curve.public.band c) (curve.public.band (abs c)) fun _ => w := by
  unfold fastp.curve.public.band curve.public.band; sim

def curve.public.side (c : Shadow.Field) : M ℕ := do
  Shadow.div c.bits 128
theorem curve.public.side.sim (c : field.Field) :
    Sim E w (fastp.curve.public.side c) (curve.public.side (abs c)) fun _ => w := by
  unfold fastp.curve.public.side curve.public.side; sim

def curve.public.ENTRIES : ℕ := 64

def curve.public.PIECE_BYTES : ℕ := 6

def curve.public.OFF : M Shadow.Run := Shadow.run 12 1
theorem curve.public.OFF.sim  :
    Sim E w (fastp.curve.public.OFF ) (curve.public.OFF ) fun _ => w := by
  unfold fastp.curve.public.OFF curve.public.OFF; sim

def curve.public.MET : M Shadow.Run := Shadow.run 13 1
theorem curve.public.MET.sim  :
    Sim E w (fastp.curve.public.MET ) (curve.public.MET ) fun _ => w := by
  unfold fastp.curve.public.MET curve.public.MET; sim

def curve.public.HEADS.steps : M ℕ := do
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
def curve.public.HEADS : M ℕ := ok 10
unseal M in
theorem curve.public.HEADS.sim : Sim E w fastp.curve.public.HEADS curve.public.HEADS fun _ => w :=
  .use (x := curve.public.HEADS.steps) (by unfold fastp.curve.public.HEADS curve.public.HEADS.steps; sim) rfl fun _ => rfl

def curve.public.HEADS_AT.steps : M ℕ := Shadow.add 4 1
def curve.public.HEADS_AT : M ℕ := ok 5
unseal M in
theorem curve.public.HEADS_AT.sim : Sim E w fastp.curve.public.HEADS_AT curve.public.HEADS_AT fun _ => w :=
  .use (x := curve.public.HEADS_AT.steps) (by unfold fastp.curve.public.HEADS_AT curve.public.HEADS_AT.steps; sim) rfl fun _ => rfl

def curve.public.BANDS_AT : ℕ := 32

def curve.public.part
  (c : Shadow.Field) (i : ℕ) (n : ℕ) : M Shadow.Run := do
  let i1 ← curve.public.band c
  let i2 ← Shadow.mul i1 i
  let i3 ← Shadow.add curve.public.BANDS_AT i2
  Shadow.run i3 n
theorem curve.public.part.sim (c : field.Field) (i : Std.Usize) (n : Std.Usize) :
    Sim E w (fastp.curve.public.part c i n) (curve.public.part (abs c) (abs i) (abs n)) fun _ => w := by
  unfold fastp.curve.public.part curve.public.part; sim

def curve.public.heads
  (c : Shadow.Field) (i : ℕ) : M Shadow.Run := do
  let i1 ← curve.public.side c
  let i2 ← Shadow.mul 12 i1
  let n ← Shadow.add i2 1
  let i3 ← curve.public.HEADS_AT
  let r ← curve.public.part c i3 0
  let i4 ← Shadow.mul n i
  let i5 ← Shadow.add r.at i4
  Shadow.run i5 n
theorem curve.public.heads.sim (c : field.Field) (i : Std.Usize) :
    Sim E w (fastp.curve.public.heads c i) (curve.public.heads (abs c) (abs i)) fun _ => w := by
  unfold fastp.curve.public.heads curve.public.heads; sim

def curve.public.Program.write_heads.PLACE : List ℕ :=
  [
    5, 3, 1, 6, 4, 2, 0
    ]

def curve.public.Program.write_heads_loop0_loop0.body
  (g : ℕ) (t : List Shadow.Run) (i : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i1 ← Shadow.divCeil self.field.bits 8
    let i2 ← machine.T0
    let i3 ← Shadow.mul machine.SLOT i2
    let i4 ← Shadow.mul 2 j
    let i5 ← Shadow.add i4 i
    let i6 ← Shadow.mul curve.public.APART i5
    let i7 ← machine.LOAD
    let self1 ← comb.Program.emit self i7 i1 i3 0 i6
    let r ← Shadow.index t i
    let i8 ← Shadow.rem j 7
    let i9 ← Shadow.index curve.public.Program.write_heads.PLACE i8
    let i10 ← Shadow.mul g i9
    let i11 ← Shadow.div j 7
    let i12 ← Shadow.add i10 i11
    let r1 ← comb.Run.elem r i12
    let self2 ← comb.Program.set self1 r1 i2
    ok (cont (iter1, self2))
theorem curve.public.Program.write_heads_loop0_loop0.body.sim {t₀} {d₀} (g : Std.Usize) (t : Std.Array machine.Run 2#usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop0_loop0.body g t i iter self) (curve.public.Program.write_heads_loop0_loop0.body (abs g) (abs t) (abs i) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop0_loop0.body curve.public.Program.write_heads_loop0_loop0.body; sim

def curve.public.Program.write_heads_loop0_loop0
  (iter : Range ℕ) (self : Shadow.Program) (g : ℕ)
  (t : List Shadow.Run) (i : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_heads_loop0_loop0.body g
      t i iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_heads_loop0_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (g : Std.Usize) (t : Std.Array machine.Run 2#usize) (i : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop0_loop0 iter self g t i) (curve.public.Program.write_heads_loop0_loop0 (abs iter) (abs self) (abs g) (abs t) (abs i)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop0_loop0 curve.public.Program.write_heads_loop0_loop0; sim

def curve.public.Program.write_heads_loop0.body
  (g : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (f : ℕ) (t : List Shadow.Run)
  (grown : List Shadow.Run) (third : List Shadow.Run) :
  M (ControlFlow ((Range ℕ) × Shadow.Program ×
    ℕ × (List Shadow.Run) × (List Shadow.Run) ×
    (List Shadow.Run)) (Shadow.Program × ℕ × (List Shadow.Run) × (List Shadow.Run) × (List Shadow.Run)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, f, t, grown, third))
  | some i =>
    let i1 ← Shadow.mul 7 g
    let i2 ← Shadow.add i1 1
    let i3 ← Shadow.mul 8 g
    let i4 ← Shadow.mul 4 g
    let (a, self1, f1) ←
      comb.Program.takes self f ([ i2, i3, i4 ])
    let r ← Shadow.index a 0
    let r1 ← Shadow.index a 1
    let r2 ← Shadow.index a 2
    let a1 ← update t i r
    let a2 ← update grown i r1
    let a3 ← update third i r2
    let self2 ←
      curve.public.Program.write_heads_loop0_loop0
        { start := 0, «end» := i1 } self1 g a1 i
    let r3 ← Shadow.index a1 i
    let i5 ← Shadow.mul 7 g
    let r4 ← comb.Run.elem r3 i5
    let r5 ← comb.UNITY
    let self3 ← comb.Program.mov self2 r4 r5
    ok (cont (iter1, self3, f1, a1, a2, a3))
theorem curve.public.Program.write_heads_loop0.body.sim {t₀} {d₀} (g : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (t : Std.Array machine.Run 2#usize) (grown : Std.Array machine.Run 2#usize) (third : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop0.body g iter self f t grown third) (curve.public.Program.write_heads_loop0.body (abs g) (abs iter) (abs self) (abs f) (abs t) (abs grown) (abs third)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop0.body curve.public.Program.write_heads_loop0.body; sim

def curve.public.Program.write_heads_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (f : ℕ) (g : ℕ) (t : List Shadow.Run)
  (grown : List Shadow.Run) (third : List Shadow.Run) :
  M (Shadow.Program × ℕ × (List Shadow.Run) × (List Shadow.Run) × (List Shadow.Run))
  := do
  loop
    (fun (iter1, self1, f1, t1, grown1, third1) =>
      curve.public.Program.write_heads_loop0.body g iter1 self1 f1 t1 grown1
      third1)
    (iter.end + 1) (iter, self, f, t, grown, third)
theorem curve.public.Program.write_heads_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (f : comb.Frame) (g : Std.Usize) (t : Std.Array machine.Run 2#usize) (grown : Std.Array machine.Run 2#usize) (third : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop0 iter self f g t grown third) (curve.public.Program.write_heads_loop0 (abs iter) (abs self) (abs f) (abs g) (abs t) (abs grown) (abs third)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop0 curve.public.Program.write_heads_loop0; sim

def curve.public.Program.cubic
  (self : Shadow.Program) (f : ℕ) (y : Shadow.Run) (x : Shadow.Run) :
  M Shadow.Program
  := do
  let (a, self1, _) ←
    comb.Program.takes self f ([ 1, x.n ])
  let k ← Shadow.index a 0
  let t ← Shadow.index a 1
  let r ← comb.UNITY
  let self2 ← comb.Program.add self1 k r r
  let self3 ← comb.Program.add self2 k k r
  let self4 ← comb.Program.mov self3 t k
  let self5 ← comb.Program.sqr self4 y x
  let self6 ← comb.Program.sub self5 y y t
  let self7 ← comb.Program.mul self6 y y x
  let self8 ← comb.Program.add self7 y y y
  let self9 ← comb.Program.add self8 y y y
  let i ← machine.T3
  let self10 ← comb.Program.set self9 k i
  let self11 ← comb.Program.mov self10 t k
  comb.Program.add self11 y y t
theorem curve.public.Program.cubic.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (y : machine.Run) (x : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.cubic self f y x) (curve.public.Program.cubic (abs self) (abs f) (abs y) (abs x)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.cubic curve.public.Program.cubic; sim

def curve.public.Program.write_heads_loop1.body
  (g : ℕ) (t : List Shadow.Run)
  (grown : List Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← Shadow.index grown i
    let i1 ← Shadow.mul 2 g
    let r1 ← comb.Run.slice r 0 i1
    let r2 ← Shadow.index t i
    let r3 ← comb.Run.slice r2 0 i1
    let self1 ← comb.Program.mov self r1 r3
    ok (cont (iter1, self1))
theorem curve.public.Program.write_heads_loop1.body.sim {t₀} {d₀} (g : Std.Usize) (t : Std.Array machine.Run 2#usize) (grown : Std.Array machine.Run 2#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop1.body g t grown iter self) (curve.public.Program.write_heads_loop1.body (abs g) (abs t) (abs grown) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop1.body curve.public.Program.write_heads_loop1.body; sim

def curve.public.Program.write_heads_loop1
  (iter : Range ℕ) (self : Shadow.Program) (g : ℕ)
  (t : List Shadow.Run) (grown : List Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_heads_loop1.body g t
      grown iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_heads_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (g : Std.Usize) (t : Std.Array machine.Run 2#usize) (grown : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop1 iter self g t grown) (curve.public.Program.write_heads_loop1 (abs iter) (abs self) (abs g) (abs t) (abs grown)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop1 curve.public.Program.write_heads_loop1; sim

def curve.public.Program.write_heads_loop2_loop0.body
  (g : ℕ) (all : List Shadow.Run)
  (grown : List Shadow.Run) (i : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i1 ← Shadow.rem j 2
    let i2 ← Shadow.mul i1 8
    let i3 ← Shadow.div j 2
    let i4 ← Shadow.add i2 i3
    let «to» ← Shadow.mul g i4
    let r ← Shadow.index all i
    let i5 ← Shadow.add «to» g
    let r1 ← comb.Run.slice r «to» i5
    let r2 ← Shadow.index grown i
    let i6 ← Shadow.mul g j
    let i7 ← Shadow.add i6 g
    let r3 ← comb.Run.slice r2 i6 i7
    let self1 ← comb.Program.mov self r1 r3
    ok (cont (iter1, self1))
theorem curve.public.Program.write_heads_loop2_loop0.body.sim {t₀} {d₀} (g : Std.Usize) (all : Std.Array machine.Run 2#usize) (grown : Std.Array machine.Run 2#usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop2_loop0.body g all grown i iter self) (curve.public.Program.write_heads_loop2_loop0.body (abs g) (abs all) (abs grown) (abs i) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop2_loop0.body curve.public.Program.write_heads_loop2_loop0.body; sim

def curve.public.Program.write_heads_loop2_loop0
  (iter : Range ℕ) (self : Shadow.Program) (g : ℕ)
  (all : List Shadow.Run) (grown : List Shadow.Run)
  (i : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_heads_loop2_loop0.body g
      all grown i iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_heads_loop2_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (g : Std.Usize) (all : Std.Array machine.Run 2#usize) (grown : Std.Array machine.Run 2#usize) (i : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop2_loop0 iter self g all grown i) (curve.public.Program.write_heads_loop2_loop0 (abs iter) (abs self) (abs g) (abs all) (abs grown) (abs i)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop2_loop0 curve.public.Program.write_heads_loop2_loop0; sim

def curve.public.Program.write_heads_loop2.body
  (g : ℕ) (all : List Shadow.Run)
  (t : List Shadow.Run) (grown : List Shadow.Run)
  (third : List Shadow.Run) (iter : Range ℕ)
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
      curve.public.Program.write_heads_loop2_loop0
        { start := 0, «end» := 8 } self g all grown i
    let r ← Shadow.index all i
    let i1 ← Shadow.mul 12 g
    let r1 ← comb.Run.elem r i1
    let r2 ← Shadow.index t i
    let i2 ← Shadow.mul 7 g
    let r3 ← comb.Run.elem r2 i2
    let self2 ← comb.Program.mov self1 r1 r3
    let r4 ← Shadow.index third i
    let i3 ← Shadow.mul 6 g
    let r5 ← comb.Run.slice r2 i3 i2
    let self3 ← comb.Program.mov self2 r4 r5
    ok (cont (iter1, self3))
theorem curve.public.Program.write_heads_loop2.body.sim {t₀} {d₀} (g : Std.Usize) (all : Std.Array machine.Run 2#usize) (t : Std.Array machine.Run 2#usize) (grown : Std.Array machine.Run 2#usize) (third : Std.Array machine.Run 2#usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop2.body g all t grown third iter self) (curve.public.Program.write_heads_loop2.body (abs g) (abs all) (abs t) (abs grown) (abs third) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop2.body curve.public.Program.write_heads_loop2.body; sim

def curve.public.Program.write_heads_loop2
  (iter : Range ℕ) (self : Shadow.Program) (g : ℕ)
  (all : List Shadow.Run) (t : List Shadow.Run)
  (grown : List Shadow.Run) (third : List Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_heads_loop2.body g all t
      grown third iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_heads_loop2.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (g : Std.Usize) (all : Std.Array machine.Run 2#usize) (t : Std.Array machine.Run 2#usize) (grown : Std.Array machine.Run 2#usize) (third : Std.Array machine.Run 2#usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop2 iter self g all t grown third) (curve.public.Program.write_heads_loop2 (abs iter) (abs self) (abs g) (abs all) (abs t) (abs grown) (abs third)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop2 curve.public.Program.write_heads_loop2; sim

def curve.public.Program.write_heads_loop3.body
  (g : ℕ) (all : List Shadow.Run) (z : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← comb.Run.elem z i
    let r1 ← Shadow.index all i
    let i1 ← Shadow.mul 12 g
    let r2 ← comb.Run.elem r1 i1
    let r3 ← comb.Run.elem r1 i1
    let self1 ← comb.Program.add self r r2 r3
    ok (cont (iter1, self1))
theorem curve.public.Program.write_heads_loop3.body.sim {t₀} {d₀} (g : Std.Usize) (all : Std.Array machine.Run 2#usize) (z : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop3.body g all z iter self) (curve.public.Program.write_heads_loop3.body (abs g) (abs all) (abs z) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop3.body curve.public.Program.write_heads_loop3.body; sim

def curve.public.Program.write_heads_loop3
  (iter : Range ℕ) (self : Shadow.Program) (g : ℕ)
  (all : List Shadow.Run) (z : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_heads_loop3.body g all z
      iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_heads_loop3.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (g : Std.Usize) (all : Std.Array machine.Run 2#usize) (z : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads_loop3 iter self g all z) (curve.public.Program.write_heads_loop3 (abs iter) (abs self) (abs g) (abs all) (abs z)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads_loop3 curve.public.Program.write_heads_loop3; sim

def curve.public.Program.write_heads
  (self : Shadow.Program) (f : ℕ) : M Shadow.Program := do
  let g ← curve.public.side self.field
  let r ← curve.public.heads self.field 0
  let r1 ← curve.public.heads self.field 1
  let (z, self1, f1) ← Shadow.take self f 2
  let r2 ← comb.NONE
  let t := List.replicate 2 r2
  let grown := List.replicate 2 r2
  let third := List.replicate 2 r2
  let (self2, f2, t1, grown1, third1) ←
    curve.public.Program.write_heads_loop0
      { start := 0, «end» := 2 } self1 f1 g t grown third
  let r3 ← Shadow.index t1 0
  let i ← Shadow.mul 7 g
  let x ← comb.Run.slice r3 0 i
  let r4 ← Shadow.index t1 1
  let n ← comb.Run.slice r4 0 i
  let r5 ← Shadow.index ([ r, r1 ]) 0
  let y ← comb.Run.slice r5 0 i
  let r6 ← Shadow.index ([ r, r1 ]) 1
  let nn ← comb.Run.slice r6 0 i
  let self3 ← comb.Program.add self2 n n n
  let self4 ← curve.public.Program.cubic self3 f2 y x
  let self5 ← comb.Program.sqr self4 nn n
  let self6 ← comb.Program.sub self5 y y nn
  let r7 ← comb.Run.elem y y.n
  let r8 ← curve.public.OFF
  let self7 ← comb.Program.mov self6 r7 r8
  let i1 ← Shadow.add y.n 1
  let r9 ← comb.Run.slice y 0 i1
  let self8 ← curve.public.Program.all_zero self7 r9
  let r10 ← comb.Run.elem y 0
  let r11 ← comb.NOUGHT
  let self9 ← comb.Program.sub self8 r8 r10 r11
  let self10 ←
    curve.public.Program.write_heads_loop1
      { start := 0, «end» := 2 } self9 g t1 grown1
  let r12 ← Shadow.index grown1 0
  let r13 ← Shadow.index grown1 1
  let r14 ← Shadow.index t1 0
  let i2 ← Shadow.mul 2 g
  let i3 ← Shadow.add x.n 1
  let r15 ← comb.Run.slice r14 i2 i3
  let r16 ← Shadow.index t1 1
  let r17 ← comb.Run.slice r16 i2 i3
  let self11 ←
    formulas.Program.grow self10 f2 ([ r12, r13, r15, r17 ])
      i2 2
  let self12 ←
    curve.public.Program.write_heads_loop2
      { start := 0, «end» := 2 } self11 g
      ([ r, r1 ]) t1 grown1 third1
  let r18 ← Shadow.index ([ r, r1 ]) 0
  let i4 ← Shadow.mul 8 g
  let r19 ← comb.Run.slice r18 0 i4
  let r20 ← Shadow.index ([ r, r1 ]) 1
  let r21 ← comb.Run.slice r20 0 i4
  let r22 ← Shadow.index third1 0
  let r23 ← Shadow.index third1 1
  let i5 ← Shadow.mul 12 g
  let i6 ← Shadow.add i5 1
  let r24 ← comb.Run.slice r18 i4 i6
  let i7 ← Shadow.add i5 1
  let r25 ← comb.Run.slice r20 i4 i7
  let (_, self13) ←
    formulas.Program.level self12 f2
      ([ r19, r21, r22, r23 ])
      ([ r24, r25 ]) 1
  let self14 ←
    curve.public.Program.write_heads_loop3
      { start := 0, «end» := 2 } self13 g
      ([ r, r1 ]) z
  let r26 ← comb.Run.elem z 1
  let self15 ← comb.Program.sub self14 r26 r26 r11
  let r27 ← curve.public.MET
  let self16 ← comb.Program.mul self15 r27 r27 r26
  let r28 ← Shadow.index ([ r, r1 ]) 0
  let i8 ← Shadow.mul 12 g
  let r29 ← comb.Run.slice r28 0 i8
  let r30 ← Shadow.index ([ r, r1 ]) 1
  let r31 ← comb.Run.slice r30 0 i8
  let self17 ← comb.Program.affine self16 r29 r31 z true
  comb.Program.emit self17 machine.END 0 0 0 0
theorem curve.public.Program.write_heads.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_heads self f) (curve.public.Program.write_heads (abs self) (abs f)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_heads curve.public.Program.write_heads; sim

def curve.public.TABLES.steps : M ℕ := do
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
def curve.public.TABLES : M ℕ := ok 11
unseal M in
theorem curve.public.TABLES.sim : Sim E w fastp.curve.public.TABLES curve.public.TABLES fun _ => w :=
  .use (x := curve.public.TABLES.steps) (by unfold fastp.curve.public.TABLES curve.public.TABLES.steps; sim) rfl fun _ => rfl

def curve.public.minus_row_loop.body
  (added : ℕ) (count : ℕ)
  (iter : Range ℕ) (number : ℕ) :
  M (ControlFlow ((Range ℕ) × ℕ) ℕ)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done number)
  | some i =>
    let i1 ← Shadow.sub count 1
    let i2 ← Shadow.sub i1 i
    let i3 ← Shadow.shr added i2
    let i4 ← num (i3 &&& 1)
    let i5 ← Shadow.sub 1 i4
    let i6 ← Shadow.shl i5 i
    let number1 ← num (number ||| i6)
    ok (cont (iter1, number1))
theorem curve.public.minus_row_loop.body.sim (added : Std.Usize) (count : Std.Usize) (iter : core.ops.range.Range Std.Usize) (number : Std.Usize) :
    Sim E w (fastp.curve.public.minus_row_loop.body added count iter number) (curve.public.minus_row_loop.body (abs added) (abs count) (abs iter) (abs number)) fun _ => w := by
  unfold fastp.curve.public.minus_row_loop.body curve.public.minus_row_loop.body; sim

def curve.public.minus_row_loop
  (iter : Range ℕ) (added : ℕ)
  (count : ℕ) (number : ℕ) :
  M ℕ
  := do
  loop
    (fun (iter1, number1) => curve.public.minus_row_loop.body added count iter1
      number1)
    (iter.end + 1) (iter, number)
theorem curve.public.minus_row_loop.sim (iter : core.ops.range.Range Std.Usize) (added : Std.Usize) (count : Std.Usize) (number : Std.Usize) :
    Sim E w (fastp.curve.public.minus_row_loop iter added count number) (curve.public.minus_row_loop (abs iter) (abs added) (abs count) (abs number)) fun _ => w := by
  unfold fastp.curve.public.minus_row_loop curve.public.minus_row_loop; sim

def curve.public.minus_row
  (added : ℕ) (count : ℕ) : M ℕ := do
  curve.public.minus_row_loop { start := 0, «end» := count } added count
    0
theorem curve.public.minus_row.sim (added : Std.Usize) (count : Std.Usize) :
    Sim E w (fastp.curve.public.minus_row added count) (curve.public.minus_row (abs added) (abs count)) fun _ => w := by
  unfold fastp.curve.public.minus_row curve.public.minus_row; sim

def curve.public.Program.write_entries_loop0_loop0_loop0.body
  (c : Shadow.Field) (g : ℕ) (eight : Shadow.Run) (i : ℕ)
  (table : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some low =>
    let r ← curve.public.heads c i
    let i1 ← num (low &&& 4)
    let low1 ← if i1 != 0
               then ok low
               else Shadow.sub 7 low
    let i2 ← curve.public.minus_row low1 2
    let i3 ← Shadow.add 8 i2
    let i4 ← Shadow.mul g i3
    let i5 ← Shadow.add i4 table
    let v ← comb.Run.elem r i5
    if i = 1
    then
      let i6 ← num (low &&& 4)
      if i6 = 0
      then
        let r1 ← comb.Run.elem eight low
        let r2 ← comb.NOUGHT
        let self1 ← comb.Program.sub self r1 r2 v
        ok (cont (iter1, self1))
      else
        let r1 ← comb.Run.elem eight low
        let self1 ← comb.Program.mov self r1 v
        ok (cont (iter1, self1))
    else
      let r1 ← comb.Run.elem eight low
      let self1 ← comb.Program.mov self r1 v
      ok (cont (iter1, self1))
theorem curve.public.Program.write_entries_loop0_loop0_loop0.body.sim {t₀} {d₀} (c : field.Field) (g : Std.Usize) (eight : machine.Run) (i : Std.Usize) (table : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_entries_loop0_loop0_loop0.body c g eight i table iter self) (curve.public.Program.write_entries_loop0_loop0_loop0.body (abs c) (abs g) (abs eight) (abs i) (abs table) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_entries_loop0_loop0_loop0.body curve.public.Program.write_entries_loop0_loop0_loop0.body; sim

def curve.public.Program.write_entries_loop0_loop0_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (c : Shadow.Field) (g : ℕ) (eight : Shadow.Run) (i : ℕ)
  (table : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) =>
      curve.public.Program.write_entries_loop0_loop0_loop0.body c g eight i
      table iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_entries_loop0_loop0_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (c : field.Field) (g : Std.Usize) (eight : machine.Run) (i : Std.Usize) (table : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_entries_loop0_loop0_loop0 iter self c g eight i table) (curve.public.Program.write_entries_loop0_loop0_loop0 (abs iter) (abs self) (abs c) (abs g) (abs eight) (abs i) (abs table)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_entries_loop0_loop0_loop0 curve.public.Program.write_entries_loop0_loop0_loop0; sim

def curve.public.SUM_X : ℕ := 0

def curve.public.NEXT_X.steps : M ℕ := do
  let i ← Shadow.add 0 1
  Shadow.add i 1
def curve.public.NEXT_X : M ℕ := ok 2
unseal M in
theorem curve.public.NEXT_X.sim : Sim E w fastp.curve.public.NEXT_X curve.public.NEXT_X fun _ => w :=
  .use (x := curve.public.NEXT_X.steps) (by unfold fastp.curve.public.NEXT_X curve.public.NEXT_X.steps; sim) rfl fun _ => rfl

def curve.public.Program.write_entries_loop0_loop0.body
  (first : ℕ) (n : ℕ) (c : Shadow.Field) (g : ℕ)
  (eight : Shadow.Run) (i : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some block =>
    let «at» ← Shadow.mul 8 block
    let i1 ← Shadow.add first «at»
    let table ← Shadow.div i1 curve.public.ENTRIES
    let i2 ← Shadow.div i1 8
    let high ← Shadow.rem i2 8
    let (r, i3) ←
      if «at» = 0
      then ok (iter1, 8)
      else
        do
        let i4 ← if high = 0
                 then ok 8
                 else ok 0
        ok (iter1, i4)
    let self1 ←
      curve.public.Program.write_entries_loop0_loop0_loop0
        { start := 0, «end» := i3 } self c g eight i table
    let u ← curve.public.minus_row high 3
    let i4 ← Shadow.add curve.public.SUM_X i
    let r1 ← curve.public.part c i4 n
    let i5 ← Shadow.add «at» 8
    let r2 ← comb.Run.slice r1 «at» i5
    let r3 ← curve.public.heads c i
    let i6 ← Shadow.mul g u
    let i7 ← Shadow.add i6 table
    let r4 ← comb.Run.elem r3 i7
    let self2 ← comb.Program.mov self1 r2 r4
    let i8 ← curve.public.NEXT_X
    let i9 ← Shadow.add i8 i
    let r5 ← curve.public.part c i9 n
    let r6 ← comb.Run.slice r5 «at» i5
    let self3 ← comb.Program.mov self2 r6 eight
    ok (cont (r, self3))
theorem curve.public.Program.write_entries_loop0_loop0.body.sim {t₀} {d₀} (first : Std.Usize) (n : Std.Usize) (c : field.Field) (g : Std.Usize) (eight : machine.Run) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_entries_loop0_loop0.body first n c g eight i iter self) (curve.public.Program.write_entries_loop0_loop0.body (abs first) (abs n) (abs c) (abs g) (abs eight) (abs i) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_entries_loop0_loop0.body curve.public.Program.write_entries_loop0_loop0.body; sim

def curve.public.Program.write_entries_loop0_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (first : ℕ) (n : ℕ) (c : Shadow.Field) (g : ℕ)
  (eight : Shadow.Run) (i : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_entries_loop0_loop0.body
      first n c g eight i iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_entries_loop0_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (first : Std.Usize) (n : Std.Usize) (c : field.Field) (g : Std.Usize) (eight : machine.Run) (i : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_entries_loop0_loop0 iter self first n c g eight i) (curve.public.Program.write_entries_loop0_loop0 (abs iter) (abs self) (abs first) (abs n) (abs c) (abs g) (abs eight) (abs i)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_entries_loop0_loop0 curve.public.Program.write_entries_loop0_loop0; sim

def curve.public.Program.write_entries_loop0.body
  (first : ℕ) (n : ℕ) (c : Shadow.Field) (g : ℕ)
  (eight : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Shadow.div n 8
    let self1 ←
      curve.public.Program.write_entries_loop0_loop0
        { start := 0, «end» := i1 } self first n c g eight i
    ok (cont (iter1, self1))
theorem curve.public.Program.write_entries_loop0.body.sim {t₀} {d₀} (first : Std.Usize) (n : Std.Usize) (c : field.Field) (g : Std.Usize) (eight : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_entries_loop0.body first n c g eight iter self) (curve.public.Program.write_entries_loop0.body (abs first) (abs n) (abs c) (abs g) (abs eight) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_entries_loop0.body curve.public.Program.write_entries_loop0.body; sim

def curve.public.Program.write_entries_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (first : ℕ) (n : ℕ) (c : Shadow.Field) (g : ℕ)
  (eight : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_entries_loop0.body first
      n c g eight iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_entries_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (first : Std.Usize) (n : Std.Usize) (c : field.Field) (g : Std.Usize) (eight : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_entries_loop0 iter self first n c g eight) (curve.public.Program.write_entries_loop0 (abs iter) (abs self) (abs first) (abs n) (abs c) (abs g) (abs eight)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_entries_loop0 curve.public.Program.write_entries_loop0; sim

def curve.public.RUN : ℕ := 8

def curve.public.before
  (h : Shadow.Run) (l : Shadow.Run) (i : ℕ) :
  M Shadow.Run
  := do
  let i1 ← num (Bool.toNat (i > curve.public.RUN))
  let r ← Shadow.index ([ h, l ]) i1
  let i2 ← Shadow.sub i curve.public.RUN
  comb.Run.slice r i2 i
theorem curve.public.before.sim (h : machine.Run) (l : machine.Run) (i : Std.Usize) :
    Sim E w (fastp.curve.public.before h l i) (curve.public.before (abs h) (abs l) (abs i)) fun _ => w := by
  unfold fastp.curve.public.before curve.public.before; sim

def curve.public.Program.row_loop0.body
  (h : Shadow.Run) (l : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← Shadow.mul curve.public.RUN j
    let i1 ← Shadow.add i curve.public.RUN
    let r ← comb.Run.slice l i i1
    let r1 ← curve.public.before h l i
    let r2 ← comb.Run.slice h i i1
    let self1 ← comb.Program.mul self r r1 r2
    ok (cont (iter1, self1))
theorem curve.public.Program.row_loop0.body.sim {t₀} {d₀} (h : machine.Run) (l : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.row_loop0.body h l iter self) (curve.public.Program.row_loop0.body (abs h) (abs l) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.row_loop0.body curve.public.Program.row_loop0.body; sim

def curve.public.Program.row_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (h : Shadow.Run) (l : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.row_loop0.body h l iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.row_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (h : machine.Run) (l : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.row_loop0 iter self h l) (curve.public.Program.row_loop0 (abs iter) (abs self) (abs h) (abs l)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.row_loop0 curve.public.Program.row_loop0; sim

def curve.public.Program.row_loop1.body
  (n : ℕ) (h : Shadow.Run) (l : Shadow.Run) (u : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← Shadow.mul curve.public.RUN j
    let i1 ← Shadow.sub n i
    let i2 ← Shadow.add i1 curve.public.RUN
    let r ← comb.Run.slice l i1 i2
    let r1 ← curve.public.before h l i1
    let self1 ← comb.Program.mul self r r1 u
    let r2 ← comb.Run.slice h i1 i2
    let self2 ← comb.Program.mul self1 u u r2
    ok (cont (iter1, self2))
theorem curve.public.Program.row_loop1.body.sim {t₀} {d₀} (n : Std.Usize) (h : machine.Run) (l : machine.Run) (u : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.row_loop1.body n h l u iter self) (curve.public.Program.row_loop1.body (abs n) (abs h) (abs l) (abs u) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.row_loop1.body curve.public.Program.row_loop1.body; sim

def curve.public.Program.row_loop1
  (iter : Range ℕ) (self : Shadow.Program) (n : ℕ)
  (h : Shadow.Run) (l : Shadow.Run) (u : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.row_loop1.body n h l u iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.row_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (n : Std.Usize) (h : machine.Run) (l : machine.Run) (u : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.row_loop1 iter self n h l u) (curve.public.Program.row_loop1 (abs iter) (abs self) (abs n) (abs h) (abs l) (abs u)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.row_loop1 curve.public.Program.row_loop1; sim

def curve.public.Program.row
  (self : Shadow.Program) (f : ℕ) (n : ℕ) :
  M Shadow.Program
  := do
  let r ← curve.public.part self.field 0 n
  let r1 ← curve.public.part self.field 1 n
  let r2 ← curve.public.part self.field 2 n
  let r3 ← curve.public.part self.field 3 n
  let r4 ← curve.public.part self.field 4 n
  let x ← Shadow.index ([ r, r1, r2, r3, r4 ]) 0
  let y ← Shadow.index ([ r, r1, r2, r3, r4 ]) 1
  let h ← Shadow.index ([ r, r1, r2, r3, r4 ]) 2
  let m ← Shadow.index ([ r, r1, r2, r3, r4 ]) 3
  let l ← Shadow.index ([ r, r1, r2, r3, r4 ]) 4
  let u ← comb.Run.slice l 0 curve.public.RUN
  let (q, self1, f1) ← Shadow.take self f 1
  let i ← machine.LESS
  let self2 ← comb.Program.linear self1 i h x h
  let i1 ← machine.MINUS
  let self3 ← comb.Program.linear self2 i1 m m y
  let i2 ← Shadow.div n curve.public.RUN
  let self4 ←
    curve.public.Program.row_loop0 { start := 1, «end» := i2 } self3 h l
  let i3 ← Shadow.sub n curve.public.RUN
  let r5 ← comb.Run.slice l i3 n
  let self5 ← formulas.Program.cofactors self4 f1 u q r5
  let r6 ← curve.public.MET
  let self6 ← comb.Program.mul self5 r6 r6 q
  let i4 ← machine.T3
  let self7 ← comb.Program.get self6 i4 q
  let self8 ← comb.Program.invert self7 i4 i4 machine.P true
  let self9 ← comb.Program.set self8 q i4
  let self10 ← comb.Program.mul self9 u u q
  let i5 ← Shadow.div n curve.public.RUN
  let self11 ←
    curve.public.Program.row_loop1 { start := 1, «end» := i5 } self10 n h
      l u
  let self12 ← comb.Program.mul self11 m m l
  let self13 ← comb.Program.add self12 l x x
  let self14 ← comb.Program.sub self13 l l h
  let self15 ← comb.Program.sqr self14 h m
  let self16 ← comb.Program.sub self15 h h l
  let self17 ← comb.Program.linear self16 i l h x
  let self18 ← comb.Program.mov self17 x h
  let self19 ← comb.Program.mul self18 m m l
  let self20 ← comb.Program.sub self19 y m y
  comb.Program.emit self20 machine.END 0 0 0 0
theorem curve.public.Program.row.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (n : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.row self f n) (curve.public.Program.row (abs self) (abs f) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.row curve.public.Program.row; sim

def curve.public.Program.write_entries
  (self : Shadow.Program) (f : ℕ) (first : ℕ) (n : ℕ) :
  M Shadow.Program
  := do
  let g ← curve.public.side self.field
  let eight ← Shadow.run 16 8
  let self1 ←
    curve.public.Program.write_entries_loop0
      { start := 0, «end» := 2 } self first n self.field g eight
  curve.public.Program.row self1 f n
theorem curve.public.Program.write_entries.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (first : Std.Usize) (n : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_entries self f first n) (curve.public.Program.write_entries (abs self) (abs f) (abs first) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_entries curve.public.Program.write_entries; sim

def curve.public.Program.write_batch_loop.body
  (i : ℕ) (k : ℕ) (all : ℕ)
  (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) (start : List ℕ) («at» : ℕ)
  :
  M (ControlFlow ((Range ℕ) × Shadow.Program × (Unit) × (List ℕ) × ℕ) (Shadow.Program × (Unit) × (List ℕ) × ℕ))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, words, start, «at»))
  | some j =>
    let i1 ← curve.public.TABLES
    let i2 ← Shadow.add i1 j
    let a ← update start i2 «at»
    let i3 ← Shadow.mul k j
    let i4 ← Shadow.sub all i3
    let i5 ← num (min k i4)
    let self1 ← curve.public.Program.write_entries self i i3 i5
    let (at1, self2, words1) ← Shadow.save self1 words «at»
    ok (cont (iter1, self2, words1, a, at1))
theorem curve.public.Program.write_batch_loop.body.sim {t₀} (B : E.Blind) (i : Std.Usize) (k : Std.Usize) (all : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 35#usize) («at» : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.write_batch_loop.body i k all iter self words start «at») (curve.public.Program.write_batch_loop.body (abs i) (abs k) (abs all) (abs iter) (abs self) (abs words) (abs start) (abs «at»)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.write_batch_loop.body curve.public.Program.write_batch_loop.body; sim

def curve.public.Program.write_batch_loop
  (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) (start : List ℕ) (i : ℕ)
  (k : ℕ) (all : ℕ) («at» : ℕ) :
  M (Shadow.Program × (Unit) × (List ℕ) ×
    ℕ)
  := do
  loop
    (fun (iter1, self1, words1, start1, at1) =>
      curve.public.Program.write_batch_loop.body i k all iter1 self1 words1
      start1 at1)
    (iter.end + 1) (iter, self, words, start, «at»)
theorem curve.public.Program.write_batch_loop.sim {t₀} (B : E.Blind) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 35#usize) (i : Std.Usize) (k : Std.Usize) (all : Std.Usize) («at» : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.write_batch_loop iter self words start i k all «at») (curve.public.Program.write_batch_loop (abs iter) (abs self) (abs words) (abs start) (abs i) (abs k) (abs all) (abs «at»)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.write_batch_loop curve.public.Program.write_batch_loop; sim

def curve.public.SIGNS.steps : M ℕ := do
  let i ← curve.public.TABLES
  Shadow.add i 3
def curve.public.SIGNS : M ℕ := ok 14
unseal M in
theorem curve.public.SIGNS.sim : Sim E w fastp.curve.public.SIGNS curve.public.SIGNS fun _ => w :=
  .use (x := curve.public.SIGNS.steps) (by unfold fastp.curve.public.SIGNS curve.public.SIGNS.steps; sim) rfl fun _ => rfl

def curve.public.PIECES.steps : M ℕ := do
  let i ← curve.public.TABLES
  let i1 ← Shadow.add i 3
  Shadow.add i1 1
def curve.public.PIECES : M ℕ := ok 15
unseal M in
theorem curve.public.PIECES.sim : Sim E w fastp.curve.public.PIECES curve.public.PIECES fun _ => w :=
  .use (x := curve.public.PIECES.steps) (by unfold fastp.curve.public.PIECES curve.public.PIECES.steps; sim) rfl fun _ => rfl

def curve.public.ROW.steps : M ℕ := do
  let i ← curve.public.TABLES
  let i1 ← Shadow.add i 3
  let i2 ← Shadow.add i1 1
  Shadow.add i2 1
def curve.public.ROW : M ℕ := ok 16
unseal M in
theorem curve.public.ROW.sim : Sim E w fastp.curve.public.ROW curve.public.ROW fun _ => w :=
  .use (x := curve.public.ROW.steps) (by unfold fastp.curve.public.ROW curve.public.ROW.steps; sim) rfl fun _ => rfl

def curve.public.CLOSE.steps : M ℕ := do
  let i ← curve.public.TABLES
  let i1 ← Shadow.add i 3
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  Shadow.add i4 1
def curve.public.CLOSE : M ℕ := ok 18
unseal M in
theorem curve.public.CLOSE.sim : Sim E w fastp.curve.public.CLOSE curve.public.CLOSE fun _ => w :=
  .use (x := curve.public.CLOSE.steps) (by unfold fastp.curve.public.CLOSE curve.public.CLOSE.steps; sim) rfl fun _ => rfl

def curve.public.JOIN.steps : M ℕ := do
  let i ← curve.public.TABLES
  let i1 ← Shadow.add i 3
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  Shadow.add i3 1
def curve.public.JOIN : M ℕ := ok 17
unseal M in
theorem curve.public.JOIN.sim : Sim E w fastp.curve.public.JOIN curve.public.JOIN fun _ => w :=
  .use (x := curve.public.JOIN.steps) (by unfold fastp.curve.public.JOIN curve.public.JOIN.steps; sim) rfl fun _ => rfl

def curve.public.SUM_Y.steps : M ℕ := Shadow.add 0 1
def curve.public.SUM_Y : M ℕ := ok 1
unseal M in
theorem curve.public.SUM_Y.sim : Sim E w fastp.curve.public.SUM_Y curve.public.SUM_Y fun _ => w :=
  .use (x := curve.public.SUM_Y.steps) (by unfold fastp.curve.public.SUM_Y curve.public.SUM_Y.steps; sim) rfl fun _ => rfl

def curve.public.CHAIN : ℕ := 4

def curve.public.Program.write_batch
  (self : Shadow.Program) (words : Unit)
  (start : List ℕ) :
  M (ℕ × Shadow.Program × (Unit) × (List ℕ))
  := do
  let k ← curve.public.band self.field
  let i ← curve.public.side self.field
  let all ← Shadow.mul curve.public.ENTRIES i
  let i1 ← Shadow.div k 8
  let rest ← Shadow.sub i1 curve.public.PIECE_BYTES
  let self1 ← curve.Program.begin self
  let r ← curve.public.OFF
  let r1 ← comb.NOUGHT
  let self2 ← comb.Program.mov self1 r r1
  let r2 ← curve.public.MET
  let r3 ← comb.UNITY
  let self3 ← comb.Program.mov self2 r2 r3
  let r4 ← comb.RESULT
  let r5 ← comb.Run.slice r4 2 4
  let self4 ← comb.Program.mov self3 r5 r3
  let self5 ←
    comb.Program.emit self4 machine.END 0 0 0 0
  let i2 ← curve.public.OPEN
  let i3 ← Shadow.index start i2
  let (i4, self6, words1) ← Shadow.save self5 words i3
  let i5 ← curve.public.HEADS
  let start1 ← update start i5 i4
  let self7 ← curve.public.Program.write_heads self6 comb.FIRST
  let i6 ← Shadow.index start1 i5
  let («at», self8, words2) ← Shadow.save self7 words1 i6
  let i7 ← Shadow.divCeil all k
  let (self9, words3, start2, at1) ←
    curve.public.Program.write_batch_loop { start := 0, «end» := i7 }
      self8 words2 start1 comb.FIRST k all «at»
  let i8 ← curve.public.SIGNS
  let start3 ← update start2 i8 at1
  let i9 ← machine.WADD
  let i10 ← machine.T0
  let i11 ← machine.T1
  let self10 ← curve.Program.word_op self9 i9 0 i10 i10 i11
  let i12 ← Shadow.divCeil self.field.bits 8
  let i13 ← Shadow.mul machine.SLOT i10
  let i14 ← machine.STORE
  let self11 ← comb.Program.emit self10 i14 i12 0 i13 0
  let self12 ←
    comb.Program.emit self11 machine.END 0 0 0 0
  let i15 ← Shadow.index start3 i8
  let (i16, self13, words4) ← Shadow.save self12 words3 i15
  let i17 ← curve.public.PIECES
  let start4 ← update start3 i17 i16
  let i18 ← Shadow.mul 8 curve.public.PIECE_BYTES
  let i19 ← Shadow.mul machine.SLOT i10
  let i20 ← Shadow.shlI 6 (8 : ℤ)
  let i21 ← machine.DIGITS
  let self14 ← comb.Program.emit self13 i21 i18 0 i19 i20
  let i22 ← Shadow.mul 8 rest
  let i23 ← Shadow.mul machine.SLOT i11
  let self15 ← comb.Program.emit self14 i21 i22 i18 i23 i20
  let self16 ←
    comb.Program.emit self15 machine.END 0 0 0 0
  let i24 ← Shadow.index start4 i17
  let (i25, self17, words5) ← Shadow.save self16 words4 i24
  let i26 ← curve.public.ROW
  let start5 ← update start4 i26 i25
  let self18 ← curve.public.Program.row self17 comb.FIRST k
  let i27 ← Shadow.index start5 i26
  let (i28, self19, words6) ← Shadow.save self18 words5 i27
  let i29 ← curve.public.CLOSE
  let start6 ← update start5 i29 i28
  let self20 ← comb.Program.get self19 i10 r
  let self21 ← comb.Program.get self20 i11 r2
  let self22 ←
    comb.Program.emit self21 machine.END 0 0 0 0
  let i30 ← Shadow.index start6 i29
  let (i31, self23, words7) ← Shadow.save self22 words6 i30
  let i32 ← curve.public.JOIN
  let start7 ← update start6 i32 i31
  let i33 ← curve.public.NEXT_X
  let r6 ← curve.public.part self.field i33 k
  let i34 ← curve.public.SUM_Y
  let r7 ← curve.public.part self.field i34 k
  let r8 ← curve.public.part self.field i34 k
  let self24 ← comb.Program.add self23 r6 r7 r8
  let r9 ← curve.public.part self.field curve.public.CHAIN 0
  let r10 ← curve.public.part self.field curve.public.SUM_X k
  let r11 ← curve.public.part self.field i33 k
  let self25 ← comb.Program.join self24 r9.at r4 r10 r11 true true
  let self26 ←
    comb.Program.emit self25 machine.END 0 0 0 0
  let i35 ← Shadow.index start7 i32
  let (i36, self27, words8) ← Shadow.save self26 words7 i35
  ok (i36, self27, words8, start7)
theorem curve.public.Program.write_batch.sim {t₀} (B : E.Blind) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 35#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.write_batch self words start) (curve.public.Program.write_batch (abs self) (abs words) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.write_batch curve.public.Program.write_batch; sim

def curve.public.LIFT.steps : M ℕ := do
  let i ← curve.public.TABLES
  let i1 ← Shadow.add i 3
  let i2 ← Shadow.add i1 1
  let i3 ← Shadow.add i2 1
  let i4 ← Shadow.add i3 1
  let i5 ← Shadow.add i4 1
  Shadow.add i5 1
def curve.public.LIFT : M ℕ := ok 19
unseal M in
theorem curve.public.LIFT.sim : Sim E w fastp.curve.public.LIFT curve.public.LIFT fun _ => w :=
  .use (x := curve.public.LIFT.steps) (by unfold fastp.curve.public.LIFT curve.public.LIFT.steps; sim) rfl fun _ => rfl

def curve.public.LIFTED : List ℕ :=
  [ 1, 4, 8, 16 ]

def curve.public.pitch (size : ℕ) : M ℕ := do
  let i ← Shadow.add size 8
  let i1 ← Shadow.div i 8
  Shadow.mul i1 8
theorem curve.public.pitch.sim (size : Std.Usize) :
    Sim E w (fastp.curve.public.pitch size) (curve.public.pitch (abs size)) fun _ => w := by
  unfold fastp.curve.public.pitch curve.public.pitch; sim

def curve.public.Program.write_lift_loop0.body
  (i : ℕ) (size : ℕ) (four : ℕ) (x : Shadow.Run)
  (sign : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i1 =>
    let i2 ← machine.T0
    let i3 ← Shadow.mul machine.SLOT i2
    let i4 ← curve.public.pitch size
    let i5 ← Shadow.mul i4 i1
    let i6 ← Shadow.add i5 1
    let i7 ← machine.LOAD
    let self1 ← comb.Program.emit self i7 size i3 0 i6
    let r ← comb.Run.elem x i1
    let self2 ← comb.Program.set self1 r i2
    let i8 ← Shadow.mul machine.SLOT i2
    let i9 ← Shadow.mul i4 i1
    let self3 ← comb.Program.emit self2 i7 1 i8 0 i9
    let i10 ← machine.CHECK
    let self4 ← curve.Program.word_op self3 i10 0 0 i i2
    let self5 ← curve.Program.word_op self4 i10 0 0 i2 four
    let r1 ← comb.Run.elem sign i1
    let self6 ← comb.Program.set self5 r1 i2
    ok (cont (iter1, self6))
theorem curve.public.Program.write_lift_loop0.body.sim {t₀} {d₀} (i : Std.Usize) (size : Std.Usize) (four : Std.Usize) (x : machine.Run) (sign : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift_loop0.body i size four x sign iter self) (curve.public.Program.write_lift_loop0.body (abs i) (abs size) (abs four) (abs x) (abs sign) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift_loop0.body curve.public.Program.write_lift_loop0.body; sim

def curve.public.Program.write_lift_loop0
  (i : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (size : ℕ) (four : ℕ) (x : Shadow.Run) (sign : Shadow.Run)
  :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_lift_loop0.body i size
      four x sign iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_lift_loop0.sim {t₀} {d₀} (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (size : Std.Usize) (four : Std.Usize) (x : machine.Run) (sign : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift_loop0 i iter self size four x sign) (curve.public.Program.write_lift_loop0 (abs i) (abs iter) (abs self) (abs size) (abs four) (abs x) (abs sign)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift_loop0 curve.public.Program.write_lift_loop0; sim

def curve.public.Program.squares_loop0.body
  (d : Shadow.Run) (iter : Range ℕ)
  (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some _ => let self1 ← comb.Program.sqr self d d
              ok (cont (iter1, self1))
theorem curve.public.Program.squares_loop0.body.sim {t₀} {d₀} (d : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.squares_loop0.body d iter self) (curve.public.Program.squares_loop0.body (abs d) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.squares_loop0.body curve.public.Program.squares_loop0.body; sim

def curve.public.Program.squares_loop0
  (iter : Range ℕ) (self : Shadow.Program)
  (d : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.squares_loop0.body d iter1
      self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.squares_loop0.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (d : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.squares_loop0 iter self d) (curve.public.Program.squares_loop0 (abs iter) (abs self) (abs d)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.squares_loop0 curve.public.Program.squares_loop0; sim

def curve.public.Program.squares_loop1.body
  (d : Shadow.Run) (iter : Range ℤ) (self : Shadow.Program)
  :
  M (ControlFlow ((Range ℤ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    nextI iter
  match o with
  | none => ok (done self)
  | some _ => let self1 ← comb.Program.sqr self d d
              ok (cont (iter1, self1))
theorem curve.public.Program.squares_loop1.body.sim {t₀} {d₀} (d : machine.Run) (iter : core.ops.range.Range Std.I32) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.squares_loop1.body d iter self) (curve.public.Program.squares_loop1.body (abs d) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.squares_loop1.body curve.public.Program.squares_loop1.body; sim

def curve.public.Program.squares_loop1
  (iter : Range ℤ) (self : Shadow.Program) (d : Shadow.Run)
  :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.squares_loop1.body d iter1
      self1)
    (iter.end.toNat + 1) (iter, self)
theorem curve.public.Program.squares_loop1.sim {t₀} {d₀} (iter : core.ops.range.Range Std.I32) (self : comb.Program) (d : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.squares_loop1 iter self d) (curve.public.Program.squares_loop1 (abs iter) (abs self) (abs d)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.squares_loop1 curve.public.Program.squares_loop1; sim

def curve.public.Program.squares
  (self : Shadow.Program) (d : Shadow.Run) (a : Shadow.Run) (k : ℕ)
  («by» : Shadow.Run) :
  M Shadow.Program
  := do
  let self1 ← comb.Program.sqr self d a
  let i ← Shadow.sub k 1
  let i1 ← Shadow.rem i 4
  let self2 ←
    curve.public.Program.squares_loop0 { start := 0, «end» := i1 } self1
      d
  if k > 4
  then
    let i2 ← Shadow.sub k 1
    let i3 ← Shadow.div i2 4
    let i4 ← machine.REPEAT
    let self3 ← comb.Program.emit self2 i4 i3 0 0 0
    let self4 ←
      curve.public.Program.squares_loop1 { start := (0 : ℤ), «end» := (4 : ℤ) }
        self3 d
    let i5 ← machine.NEXT
    let self5 ← comb.Program.emit self4 i5 0 0 0 0
    if «by».n > 0
    then comb.Program.mul self5 d d «by»
    else ok self5
  else if «by».n > 0
       then comb.Program.mul self2 d d «by»
       else ok self2
theorem curve.public.Program.squares.sim {t₀} {d₀} (self : comb.Program) (d : machine.Run) (a : machine.Run) (k : Std.Usize) («by» : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.squares self d a k «by») (curve.public.Program.squares (abs self) (abs d) (abs a) (abs k) (abs «by»)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.squares curve.public.Program.squares; sim

def curve.public.Program.root
  (self : Shadow.Program) (f : ℕ) (y : Shadow.Run) (a : Shadow.Run) :
  M Shadow.Program
  := do
  if self.field.bits = 521
  then let r ← comb.NONE
       curve.public.Program.squares self y a 519 r
  else
    let a1 := List.replicate 3 a.n
    let (a2, self1, _) ← comb.Program.takes self f a1
    let u ← Shadow.index a2 0
    let v ← Shadow.index a2 1
    let t ← Shadow.index a2 2
    let self2 ← curve.public.Program.squares self1 u a 1 a
    let self3 ← curve.public.Program.squares self2 v u 1 a
    let self4 ← curve.public.Program.squares self3 t v 3 v
    let self5 ← curve.public.Program.squares self4 y t 6 t
    let self6 ← curve.public.Program.squares self5 y y 3 v
    let self7 ← comb.Program.mov self6 v y
    let self8 ← curve.public.Program.squares self7 t v 15 v
    let self9 ← curve.public.Program.squares self8 y t 2 u
    let self10 ← comb.Program.mov self9 u y
    let self11 ← curve.public.Program.squares self10 y t 30 t
    let self12 ← curve.public.Program.squares self11 t y 60 y
    let self13 ← curve.public.Program.squares self12 y t 120 t
    let self14 ← curve.public.Program.squares self13 y y 15 v
    let self15 ← curve.public.Program.squares self14 y y 33 u
    let self16 ← curve.public.Program.squares self15 y y 64 a
    let r ← comb.NONE
    curve.public.Program.squares self16 y y 30 r
theorem curve.public.Program.root.sim {t₀} {d₀} (self : comb.Program) (f : comb.Frame) (y : machine.Run) (a : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.root self f y a) (curve.public.Program.root (abs self) (abs f) (abs y) (abs a)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.root curve.public.Program.root; sim

def curve.public.Program.write_lift_loop1.body
  (i : ℕ) (i1 : ℕ) (x : Shadow.Run) (a : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i2 =>
    let r ← comb.Run.elem a i2
    let self1 ← comb.Program.get self i r
    let i3 ← machine.REDUCE
    let self2 ← curve.Program.word_op self1 i3 0 i i i1
    let r1 ← comb.Run.elem x i2
    let self3 ← comb.Program.set self2 r1 i
    ok (cont (iter1, self3))
theorem curve.public.Program.write_lift_loop1.body.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (x : machine.Run) (a : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift_loop1.body i i1 x a iter self) (curve.public.Program.write_lift_loop1.body (abs i) (abs i1) (abs x) (abs a) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift_loop1.body curve.public.Program.write_lift_loop1.body; sim

def curve.public.Program.write_lift_loop1
  (i : ℕ) (i1 : ℕ) (iter : Range ℕ)
  (self : Shadow.Program) (x : Shadow.Run) (a : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_lift_loop1.body i i1 x a
      iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_lift_loop1.sim {t₀} {d₀} (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (x : machine.Run) (a : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift_loop1 i i1 iter self x a) (curve.public.Program.write_lift_loop1 (abs i) (abs i1) (abs iter) (abs self) (abs x) (abs a)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift_loop1 curve.public.Program.write_lift_loop1; sim

def curve.public.Program.write_lift_loop2.body
  (i : ℕ) (size : ℕ) (x : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i1 =>
    let i2 ← Shadow.mul machine.SLOT i
    let i3 ← curve.public.pitch size
    let i4 ← Shadow.mul i3 i1
    let i5 ← Shadow.add i4 1
    let i6 ← machine.LOAD
    let self1 ← comb.Program.emit self i6 size i2 0 i5
    let r ← comb.Run.elem x i1
    let self2 ← comb.Program.set self1 r i
    ok (cont (iter1, self2))
theorem curve.public.Program.write_lift_loop2.body.sim {t₀} {d₀} (i : Std.Usize) (size : Std.Usize) (x : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift_loop2.body i size x iter self) (curve.public.Program.write_lift_loop2.body (abs i) (abs size) (abs x) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift_loop2.body curve.public.Program.write_lift_loop2.body; sim

def curve.public.Program.write_lift_loop2
  (i : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (size : ℕ) (x : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_lift_loop2.body i size x
      iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_lift_loop2.sim {t₀} {d₀} (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (size : Std.Usize) (x : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift_loop2 i iter self size x) (curve.public.Program.write_lift_loop2 (abs i) (abs iter) (abs self) (abs size) (abs x)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift_loop2 curve.public.Program.write_lift_loop2; sim

def curve.public.Program.write_lift_loop3.body
  (i : ℕ) (size : ℕ) (x : Shadow.Run) (y : Shadow.Run)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some i1 =>
    let r ← comb.Run.elem x i1
    let self1 ← comb.Program.get self i r
    let i2 ← Shadow.mul 2 size
    let i3 ← Shadow.mul i2 i1
    let i4 ← Shadow.mul machine.SLOT i
    let i5 ← machine.STORE
    let self2 ← comb.Program.emit self1 i5 size i3 i4 0
    let r1 ← comb.Run.elem y i1
    let self3 ← comb.Program.get self2 i r1
    let i6 ← Shadow.mul i2 i1
    let i7 ← Shadow.add i6 size
    let i8 ← Shadow.mul machine.SLOT i
    let self4 ← comb.Program.emit self3 i5 size i7 i8 0
    ok (cont (iter1, self4))
theorem curve.public.Program.write_lift_loop3.body.sim {t₀} {d₀} (i : Std.Usize) (size : Std.Usize) (x : machine.Run) (y : machine.Run) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift_loop3.body i size x y iter self) (curve.public.Program.write_lift_loop3.body (abs i) (abs size) (abs x) (abs y) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift_loop3.body curve.public.Program.write_lift_loop3.body; sim

def curve.public.Program.write_lift_loop3
  (i : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (size : ℕ) (x : Shadow.Run) (y : Shadow.Run) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_lift_loop3.body i size x
      y iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_lift_loop3.sim {t₀} {d₀} (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (size : Std.Usize) (x : machine.Run) (y : machine.Run) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift_loop3 i iter self size x y) (curve.public.Program.write_lift_loop3 (abs i) (abs iter) (abs self) (abs size) (abs x) (abs y)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift_loop3 curve.public.Program.write_lift_loop3; sim

def curve.public.Program.write_lift
  (self : Shadow.Program) (n : ℕ) : M Shadow.Program := do
  let size ← Shadow.divCeil self.field.bits 8
  let i ← machine.WORK
  let four ← Shadow.add i 1
  let self1 ← curve.Program.begin self
  let (a, self2, f) ←
    comb.Program.takes self1 comb.FIRST
      ([ n, n, n, n, 1, n ])
  let x ← Shadow.index a 0
  let a1 ← Shadow.index a 1
  let y ← Shadow.index a 2
  let sign ← Shadow.index a 3
  let k ← Shadow.index a 4
  let t ← Shadow.index a 5
  let i1 ← machine.WADD
  let i2 ← machine.ONE
  let self3 ← curve.Program.word_op self2 i1 0 i i2 i2
  let self4 ← curve.Program.word_op self3 i1 0 four i i
  let self5 ←
    curve.public.Program.write_lift_loop0 i2 { start := 0, «end» := n }
      self4 size four x sign
  let self6 ← curve.public.Program.cubic self5 f a1 x
  let self7 ← curve.public.Program.root self6 f y a1
  let self8 ← comb.Program.sqr self7 x y
  let self9 ← comb.Program.sub self8 x x a1
  let self10 ← curve.public.Program.all_zero self9 x
  let r ← comb.Run.elem x 0
  let i3 ← machine.T0
  let self11 ← comb.Program.get self10 i3 r
  let self12 ← curve.Program.word_op self11 i1 0 i3 i3 i2
  let i4 ← machine.CHECK
  let self13 ← curve.Program.word_op self12 i4 0 0 i3 i
  let i5 ← machine.HALF_Y
  let self14 ← comb.Program.set self13 k i5
  let self15 ← comb.Program.mul self14 y y k
  let self16 ← comb.Program.mul self15 a1 y k
  let self17 ←
    curve.public.Program.write_lift_loop1 i3 i5
      { start := 0, «end» := n } self16 x a1
  let self18 ← comb.Program.sub self17 a1 a1 x
  let self19 ← comb.Program.add self18 a1 a1 a1
  let self20 ← comb.Program.add self19 a1 a1 a1
  let r1 ← comb.UNITY
  let self21 ← comb.Program.mov self20 t r1
  let self22 ← comb.Program.sub self21 a1 t a1
  let self23 ← curve.Program.word_op self22 i1 0 i3 four i2
  let self24 ← comb.Program.set self23 k i3
  let self25 ← comb.Program.mov self24 t k
  let self26 ← comb.Program.add self25 sign sign sign
  let self27 ← comb.Program.sub self26 sign t sign
  let self28 ← comb.Program.mul self27 y y a1
  let self29 ← comb.Program.mul self28 y y sign
  let self30 ←
    curve.public.Program.write_lift_loop2 i3 { start := 0, «end» := n }
      self29 size x
  let self31 ←
    curve.public.Program.write_lift_loop3 i3 { start := 0, «end» := n }
      self30 size x y
  comb.Program.emit self31 machine.END 0 0 0 0
theorem curve.public.Program.write_lift.sim {t₀} {d₀} (self : comb.Program) (n : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_lift self n) (curve.public.Program.write_lift (abs self) (abs n)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_lift curve.public.Program.write_lift; sim

def curve.public.Program.write_extra_loop0.body
  (i : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) (start : List ℕ) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × (Unit) × (List ℕ)) (Shadow.Program × (Unit) ×
    (List ℕ)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (self, words, start))
  | some i1 =>
    let i2 ← Shadow.index curve.public.LIFTED i1
    let self1 ← curve.public.Program.write_lift self i2
    let i3 ← Shadow.add i i1
    let i4 ← Shadow.index start i3
    let (i5, self2, words1) ← Shadow.save self1 words i4
    let i6 ← Shadow.add i i1
    let i7 ← Shadow.add i6 1
    let a ← update start i7 i5
    ok (cont (iter1, self2, words1, a))
theorem curve.public.Program.write_extra_loop0.body.sim {t₀} (B : E.Blind) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 35#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.write_extra_loop0.body i iter self words start) (curve.public.Program.write_extra_loop0.body (abs i) (abs iter) (abs self) (abs words) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.write_extra_loop0.body curve.public.Program.write_extra_loop0.body; sim

def curve.public.Program.write_extra_loop0
  (i : ℕ) (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) (start : List ℕ) :
  M (Shadow.Program × (Unit) × (List ℕ))
  := do
  loop
    (fun (iter1, self1, words1, start1) =>
      curve.public.Program.write_extra_loop0.body i iter1 self1 words1 start1)
    (iter.end + 1) (iter, self, words, start)
theorem curve.public.Program.write_extra_loop0.sim {t₀} (B : E.Blind) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 35#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.write_extra_loop0 i iter self words start) (curve.public.Program.write_extra_loop0 (abs i) (abs iter) (abs self) (abs words) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.write_extra_loop0 curve.public.Program.write_extra_loop0; sim

def curve.public.SHARED : List ℕ :=
  [
    2, 2, 3, 3, 3, 6, 6, 6,
    6, 6, 6
    ]

def curve.public.SHARES.steps : M ℕ := do
  let i ← curve.public.LIFT
  Shadow.add i 4
def curve.public.SHARES : M ℕ := ok 23
unseal M in
theorem curve.public.SHARES.sim : Sim E w fastp.curve.public.SHARES curve.public.SHARES fun _ => w :=
  .use (x := curve.public.SHARES.steps) (by unfold fastp.curve.public.SHARES curve.public.SHARES.steps; sim) rfl fun _ => rfl

def curve.public.first_share (count : ℕ) : M ℕ := do
  let i ← curve.public.SHARES
  let i1 ← Shadow.add i count
  let i2 ← Shadow.sub i1 1
  let i3 ← num (Bool.toNat (count = 2))
  Shadow.sub i2 i3
theorem curve.public.first_share.sim (count : Std.Usize) :
    Sim E w (fastp.curve.public.first_share count) (curve.public.first_share (abs count)) fun _ => w := by
  unfold fastp.curve.public.first_share curve.public.first_share; sim

def curve.public.columns_once (field : Shadow.Field) : M ℕ := do
  Shadow.divCeil field.bits 6
theorem curve.public.columns_once.sim (field : field.Field) :
    Sim E w (fastp.curve.public.columns_once field) (curve.public.columns_once (abs field)) fun _ => w := by
  unfold fastp.curve.public.columns_once curve.public.columns_once; sim

def curve.public.Program.write_share_loop.body
  (runs : List Shadow.Run) (share : ℕ)
  (iter : Range ℕ) (self : Shadow.Program) :
  M (ControlFlow ((Range ℕ) × Shadow.Program)
    Shadow.Program)
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done self)
  | some v =>
    let i ← Shadow.rem v share
    let self1 ←
      if i != 0
      then
        do
        let i1 ← curve.public.columns_once self.field
        let i2 ← num (Bool.toNat (v = 1))
        let i3 ← Shadow.sub i1 i2
        comb.Program.twice self i3
      else ok self
    let i1 ← Shadow.index comb.ONCE_PLACE v
    let self2 ← comb.Program.keep self1 runs i1
    if v = 0
    then
      let self3 ← comb.Program.twice self2 1
      let self4 ← comb.Program.keep self3 runs 6
      let self5 ← comb.Program.keep self4 runs 7
      ok (cont (iter1, self5))
    else ok (cont (iter1, self2))
theorem curve.public.Program.write_share_loop.body.sim {t₀} {d₀} (runs : Std.Array machine.Run 4#usize) (share : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_share_loop.body runs share iter self) (curve.public.Program.write_share_loop.body (abs runs) (abs share) (abs iter) (abs self)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_share_loop.body curve.public.Program.write_share_loop.body; sim

def curve.public.Program.write_share_loop
  (iter : Range ℕ) (self : Shadow.Program)
  (runs : List Shadow.Run) (share : ℕ) :
  M Shadow.Program
  := do
  loop
    (fun (iter1, self1) => curve.public.Program.write_share_loop.body runs
      share iter1 self1)
    (iter.end + 1) (iter, self)
theorem curve.public.Program.write_share_loop.sim {t₀} {d₀} (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (runs : Std.Array machine.Run 4#usize) (share : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_share_loop iter self runs share) (curve.public.Program.write_share_loop (abs iter) (abs self) (abs runs) (abs share)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_share_loop curve.public.Program.write_share_loop; sim

def curve.public.Program.write_share
  (self : Shadow.Program) (count : ℕ) (j : ℕ) :
  M Shadow.Program
  := do
  let r ← curve.public.STASH
  let runs ← curve.public.eights r
  let share ← Shadow.div 6 count
  let i ← Shadow.mul share j
  let i1 ← Shadow.add j 1
  let i2 ← Shadow.mul share i1
  let self1 ←
    curve.public.Program.write_share_loop { start := i, «end» := i2 } self runs
      share
  comb.Program.emit self1 machine.END 0 0 0 0
theorem curve.public.Program.write_share.sim {t₀} {d₀} (self : comb.Program) (count : Std.Usize) (j : Std.Usize) :
    Sim E ⟨self.m, self.field, t₀, d₀⟩ (fastp.curve.public.Program.write_share self count j) (curve.public.Program.write_share (abs self) (abs count) (abs j)) (upd false ⟨self.m, self.field, t₀, d₀⟩) := by
  unfold fastp.curve.public.Program.write_share curve.public.Program.write_share; sim

def curve.public.Program.write_extra_loop1.body
  (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) (start : List ℕ) :
  M (ControlFlow ((Range ℕ) × Shadow.Program × (Unit) × (List ℕ)) ((List ℕ) ×
    Shadow.Program × (Unit)))
  := do
  let (o, iter1) ←
    Shadow.next iter
  match o with
  | none => ok (done (start, self, words))
  | some i =>
    let count ← Shadow.index curve.public.SHARED i
    let i1 ← curve.public.SHARES
    let i2 ← Shadow.add i1 i
    let i3 ← curve.public.first_share count
    let i4 ← Shadow.sub i2 i3
    let self1 ← curve.public.Program.write_share self count i4
    let i5 ← Shadow.add i1 i
    let i6 ← Shadow.index start i5
    let (i7, self2, words1) ← Shadow.save self1 words i6
    let i8 ← Shadow.add i1 i
    let i9 ← Shadow.add i8 1
    let a ← update start i9 i7
    ok (cont (iter1, self2, words1, a))
theorem curve.public.Program.write_extra_loop1.body.sim {t₀} (B : E.Blind) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 35#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.write_extra_loop1.body iter self words start) (curve.public.Program.write_extra_loop1.body (abs iter) (abs self) (abs words) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.write_extra_loop1.body curve.public.Program.write_extra_loop1.body; sim

def curve.public.Program.write_extra_loop1
  (iter : Range ℕ) (self : Shadow.Program)
  (words : Unit) (start : List ℕ) :
  M ((List ℕ) × Shadow.Program × (Unit))
  := do
  loop
    (fun (iter1, self1, words1, start1) =>
      curve.public.Program.write_extra_loop1.body iter1 self1 words1 start1)
    (iter.end + 1) (iter, self, words, start)
theorem curve.public.Program.write_extra_loop1.sim {t₀} (B : E.Blind) (iter : core.ops.range.Range Std.Usize) (self : comb.Program) (words : Slice Std.U64) (start : Std.Array Std.Usize 35#usize) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.write_extra_loop1 iter self words start) (curve.public.Program.write_extra_loop1 (abs iter) (abs self) (abs words) (abs start)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.write_extra_loop1 curve.public.Program.write_extra_loop1; sim

def curve.public.Program.write_extra
  (self : Shadow.Program) (shapes : List Shadow.Shape)
  (words : Unit) :
  M ((List ℕ) × Shadow.Program × (Unit))
  := do
  let start := List.replicate 35 0
  let secret ← Shadow.index shapes 1
  let once ← Shadow.index shapes 2
  let alone ← Shadow.index shapes 3
  let self1 ← curve.Program.begin self
  let i ← machine.T0
  let self2 ← curve.Program.scalar self1 i 0
  let self3 ← curve.Program.wmul self2 i machine.HALF
  let self4 ← curve.Program.multiple self3 once i false true false
  let self5 ← curve.Program.store self4 true 1
  let i1 ← Shadow.index start curve.public.MULTIPLY
  let (i2, self6, words1) ← Shadow.save self5 words i1
  let i3 ← curve.public.BASES
  let start1 ← update start i3 i2
  let r ← comb.PLANE
  let i4 ← Shadow.add r.at r.n
  let (a, self7, f) ←
    comb.Program.takes self6 i4 ([ 2, 32 ])
  let above ← Shadow.index a 0
  let runs ← Shadow.index a 1
  let r1 ← curve.public.STASH
  let self8 ← comb.Program.mov self7 runs r1
  let a1 ← curve.public.eights runs
  let (_, self9) ← comb.Program.once_from self8 f a1 above
  let self10 ←
    comb.Program.emit self9 machine.END 0 0 0 0
  let i5 ← Shadow.index start1 i3
  let (i6, self11, words2) ← Shadow.save self10 words1 i5
  let i7 ← curve.public.HALVES
  let start2 ← update start1 i7 i6
  let i8 ← machine.ZERO
  let i9 ← Shadow.index start2 i7
  let i10 ← machine.T2
  let i11 ← machine.T1
  let r2 ← comb.RESULT
  let (i12, self12) ←
    comb.Program.sum self11 alone ([ i10, i11 ]) r2 true
      { once with offset := i8 } true
  let i13 ← Shadow.add i9 i12
  let i14 ← curve.public.HALVES_SUM
  let start3 ← update start2 i14 i13
  let r3 ← comb.Run.elem r2 2
  let i15 ← machine.T3
  let self13 ← comb.Program.get self12 i15 r3
  let self14 ←
    comb.Program.emit self13 machine.END 0 0 0 0
  let i16 ← Shadow.index start3 i7
  let (i17, self15, words3) ← Shadow.save self14 words2 i16
  let i18 ← curve.public.EQUAL
  let start4 ← update start3 i18 i17
  let r4 ← comb.SECOND
  let xn ← comb.Run.slice r4 0 2
  let r5 ← comb.Run.elem xn 0
  let self16 ← comb.Program.set self15 r5 i
  let r6 ← comb.Run.elem xn 1
  let self17 ← comb.Program.set self16 r6 i11
  let self18 ← comb.Program.add self17 r6 r6 r6
  let r7 ← comb.Run.slice r2 2 4
  let self19 ← comb.Program.mul self18 xn xn r7
  let r8 ← comb.Run.slice r2 0 2
  let self20 ← comb.Program.sub self19 xn xn r8
  let self21 ← curve.public.Program.all_zero self20 xn
  let self22 ← comb.Program.get self21 i15 r5
  let r9 ← comb.Run.elem r2 2
  let self23 ← comb.Program.get self22 i10 r9
  let self24 ←
    comb.Program.emit self23 machine.END 0 0 0 0
  let i19 ← Shadow.index start4 i18
  let (i20, self25, words4) ← Shadow.save self24 words3 i19
  let i21 ← curve.public.EIGHT_KEYS
  let start5 ← update start4 i21 i20
  let r10 ← curve.public.PARKED
  let x ← comb.Run.slice r10 0 8
  let n ← comb.Run.slice r10 8 16
  let z ← comb.Run.slice r10 16 32
  let self26 ← curve.Program.begin self25
  let i22 ← Shadow.index start5 i21
  let («at», self27, words5) ←
    curve.public.Program.eight_sums self26 secret 0 3 words4 i22
  let r11 ← comb.Run.slice r10 8 24
  let r12 ← comb.Run.slice r10 8 24
  let r13 ← comb.Run.slice z 8 16
  let self28 ← comb.Program.mul self27 r11 r12 r13
  let r14 ← comb.Run.slice z 0 8
  let self29 ← comb.Program.sqr self28 r14 r14
  let self30 ← comb.Program.mul self29 x x r14
  let r15 ← comb.Run.elem r2 0
  let i23 ← machine.HALF_Y
  let self31 ← comb.Program.set self30 r15 i23
  let r16 ← comb.Run.elem r2 0
  let self32 ← comb.Program.mul self31 n n r16
  let self33 ← curve.public.Program.store_eight self32
  let (i24, self34, words6) ← Shadow.save self33 words5 «at»
  let i25 ← curve.public.EIGHT_SIGNATURES
  let start6 ← update start5 i25 i24
  let self35 ← curve.Program.begin self34
  let i26 ← Shadow.index start6 i25
  let (at1, self36, words7) ←
    curve.public.Program.eight_sums self35 secret 1 2 words6 i26
  let self37 ← curve.public.Program.eight_signatures self36
  let (i27, self38, words8) ← Shadow.save self37 words7 at1
  let i28 ← curve.public.RANGE
  let start7 ← update start6 i28 i27
  let self39 ← curve.public.Program.write_range self38
  let i29 ← Shadow.index start7 i28
  let (i30, self40, words9) ← Shadow.save self39 words8 i29
  let i31 ← curve.public.WEIGH
  let start8 ← update start7 i31 i30
  let self41 ← curve.public.Program.write_weigh self40
  let i32 ← Shadow.index start8 i31
  let (i33, self42, words10) ← Shadow.save self41 words9 i32
  let i34 ← curve.public.OPEN
  let start9 ← update start8 i34 i33
  let (i35, self43, words11, start10) ←
    curve.public.Program.write_batch self42 words10 start9
  let i36 ← curve.public.LIFT
  let a2 ← update start10 i36 i35
  let (self44, words12, start11) ←
    curve.public.Program.write_extra_loop0 i36
      { start := 0, «end» := 4 } self43 words11 a2
  curve.public.Program.write_extra_loop1
    { start := 0, «end» := 11 } self44 words12 start11
theorem curve.public.Program.write_extra.sim {t₀} (B : E.Blind) (self : comb.Program) (shapes : Std.Array comb.Shape 4#usize) (words : Slice Std.U64) :
    Sim E ⟨self.m, self.field, t₀, words.val⟩ (fastp.curve.public.Program.write_extra self shapes words) (curve.public.Program.write_extra (abs self) (abs shapes) (abs words)) (upd true ⟨self.m, self.field, t₀, words.val⟩) := by
  unfold fastp.curve.public.Program.write_extra curve.public.Program.write_extra; sim

end NistP.Small.Aeneas.Shadow
