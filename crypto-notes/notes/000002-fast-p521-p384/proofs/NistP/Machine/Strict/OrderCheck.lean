import NistP.Machine.Strict.Check
import NistP.Machine.Strict.Order
/-! # The order of instructions: the check -/
namespace Isa.Strict
open Isa.Core X86

/-- The run of the check, with the instructions that it visits. -/
def runPcs (C : Cfg) : Nat → St → Option (St × List Nat)
  | 0, S => some (S, [])
  | fuel + 1, S =>
    if S.done then some (S, []) else
    match step C S with
    | some S' => (runPcs C fuel S').map fun (Sf, ps) => (Sf, S.pc :: ps)
    | none => none

def runRev (C : Cfg) : Nat → St → List Nat → Option (St × List Nat)
  | 0, S, l => some (S, l.reverse)
  | fuel + 1, S, l =>
    if S.done then some (S, l.reverse) else
    match step C S with
    | some S' => runRev C fuel S' (S.pc :: l)
    | none => none

theorem runRev_eq (C : Cfg) : ∀ (fuel : Nat) (S : St) (l : List Nat),
    runRev C fuel S l = (runPcs C fuel S).map fun r => (r.1, l.reverse ++ r.2)
  | 0, _, _ => by simp [runRev, runPcs]
  | fuel + 1, S, l => by
    unfold runRev runPcs
    split
    · simp
    · cases step C S with
      | none => rfl
      | some S' => simp only [runRev_eq C fuel S', Option.map_map]; congr; funext r; simp

def runFast (C : Cfg) (fuel : Nat) (S : St) : Option (St × List Nat) := runRev C fuel S []

@[csimp] theorem runPcs_fast : @runPcs = @runFast := by
  funext C fuel S; simp [runFast, runRev_eq]

/-- The order check for one floor of the stack. -/
def checkOrderAt (isF : Instr → Bool) (p : Program) (g : Sig) (m r fuel : Nat) (loads : Bool) : Bool :=
  let C := Cfg.of p g m r
  match runPcs C fuel (C.start g.entry) with
  | some (S, ps) =>
    let is := ps.filterMap (C.code[·]?)
    S.final C && (is.foldlM (fenceStep isF) (true, false)).isSome && (!loads || (is.foldlM (loadStep isF) fun _ => false).isSome)
  | none => false

abbrev Row := Option (Bool × Bool) × Option (Bool × Bool) × Option (Bool × Bool) × Option (Bool × Bool)

/-- `fenceStep` at an instruction, for the four states. -/
def fenceRow (isF : Instr → Bool) (i : Instr) : Row :=
  (fenceStep isF (false, false) i, fenceStep isF (false, true) i, fenceStep isF (true, false) i, fenceStep isF (true, true) i)

def byRow : Bool × Bool → Row → Option (Bool × Bool)
  | (false, false), r => r.1
  | (false, true), r => r.2.1
  | (true, false), r => r.2.2.1
  | (true, true), r => r.2.2.2

/-- What `loadStep` needs of an instruction: a fence, the registers of the address and the write mask, for each result whether a load marks it and what it reads, and what is left undefined. -/
structure LoadRow where
  fence : Bool
  addr : List Loc
  sets : List (Loc × Bool × List Loc)
  undef : List Loc

def loadRow (isF : Instr → Bool) (i : Instr) : LoadRow :=
  match sem i with
  | none => ⟨isF i, [], [], []⟩
  | some μ => ⟨isF i, match μ.acc with | some x => if 0 < x.size then x.addr.gprs ++ (if i.mask != 0 then [24 + i.mask] else []) else [] | none => [],
      μ.sets.map fun e => if i.zeroIdiom then (e.1, false, []) else
        (e.1, μ.acc.any (·.load) && e.2.readsLoaded && (e.1 < 20 || (24 ≤ e.1 && e.1 < 32)), e.2.gprs), μ.undef⟩

def putBit (m l : Nat) (v : Bool) : Nat := if m.testBit l == v then m else m ^^^ 2 ^ l

theorem testBit_putBit (m l : Nat) (v : Bool) : (putBit m l v).testBit = fun k => if k = l then v else m.testBit k := by
  funext k
  unfold putBit
  by_cases h : k = l
  · subst h; cases e : m.testBit k <;> cases v <;> simp [e, Nat.testBit_xor]
  · have : ¬ l = k := fun e => h e.symm
    split <;> simp [h, this, Nat.testBit_xor, Nat.testBit_two_pow]

/-- `loadStep` with the marks as the bits of a number. -/
def byLoadRow (m : Nat) (r : LoadRow) : Option Nat :=
  if r.fence then some 0 else if r.addr.any m.testBit then none else
  some (r.undef.foldl (putBit · · false) (r.sets.foldl (fun a e => putBit a e.1 (e.2.1 || e.2.2.any m.testBit)) m))

theorem foldl_bits {α : Type} (f : α → Nat) (v : α → Bool) : ∀ (l : List α) (a : Nat),
    (l.foldl (fun a e => putBit a (f e) (v e)) a).testBit = l.foldl (fun m e k => if k = f e then v e else m k) a.testBit
  | [], _ => rfl
  | e :: l, a => by rw [List.foldl_cons, List.foldl_cons, foldl_bits f v l, testBit_putBit]

theorem byLoadRow_eq (isF : Instr → Bool) (m : Nat) (i : Instr) :
    (byLoadRow m (loadRow isF i)).map Nat.testBit = loadStep isF m.testBit i := by
  have zero : Nat.testBit 0 = fun _ => false := funext Nat.zero_testBit
  unfold byLoadRow loadRow loadStep
  cases sem i with
  | none => cases isF i <;> simp [zero]
  | some μ =>
    cases isF i
    · have a : (match μ.acc with | some x => if 0 < x.size then x.addr.gprs ++ (if i.mask != 0 then [24 + i.mask] else []) else [] | none => []).any m.testBit =
          μ.acc.any fun x => 0 < x.size && (x.addr.gprs.any m.testBit || i.mask != 0 && m.testBit (24 + i.mask)) := by
        cases μ.acc with
        | none => rfl
        | some x => by_cases h : 0 < x.size <;> cases (i.mask != 0) <;> simp [h]
      simp only [Bool.false_eq_true, if_false, a]
      split
      · rfl
      · rw [Option.map_some, foldl_bits (fun l => l) (fun _ => false), foldl_bits, List.foldl_map]
        cases i.zeroIdiom <;> rfl
    · simp [zero]

theorem foldlM_loads (isF : Instr → Bool) : ∀ (l : List Instr) (m : Nat),
    ((l.map (loadRow isF)).foldlM byLoadRow m).isSome = (l.foldlM (loadStep isF) m.testBit).isSome
  | [], _ => rfl
  | i :: l, m => by
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons, ← byLoadRow_eq]
    cases byLoadRow m (loadRow isF i) with
    | none => rfl
    | some k => exact foldlM_loads isF l k

def checkOrderAtFast (isF : Instr → Bool) (p : Program) (g : Sig) (m r fuel : Nat) (loads : Bool) : Bool :=
  let C := Cfg.of p g m r
  match runPcs C fuel (C.start g.entry) with
  | some (S, ps) =>
    let rows := C.code.map (fenceRow isF)
    S.final C && ((ps.filterMap (rows[·]?)).foldlM byRow (true, false)).isSome &&
      (!loads || (let rows := C.code.map (loadRow isF); (ps.filterMap (rows[·]?)).foldlM byLoadRow 0).isSome)
  | none => false

@[csimp] theorem checkOrderAt_fast : @checkOrderAt = @checkOrderAtFast := by
  funext isF p g m r fuel loads
  have row : (fun s i => byRow s (fenceRow isF i)) = fenceStep isF := by
    funext ⟨a, b⟩ i; cases a <;> cases b <;> rfl
  simp only [checkOrderAt, checkOrderAtFast, Array.getElem?_map]
  split
  · rw [← List.map_filterMap, List.foldlM_map, row, ← List.map_filterMap, foldlM_loads, show Nat.testBit 0 = fun _ => false from funext Nat.zero_testBit]
  · rfl

def checkOrder (isF : Instr → Bool) (p : Program) (g : Sig) (m fuel : Nat) (loads : Bool) : Bool :=
  m % 16 == 0 && 0 < m && g.args.length ≤ 6 && g.stack < 2 ^ 32 &&
    (List.range m).all fun r => (r + g.stack) % 16 != 8 || checkOrderAt isF p g m r fuel loads

end Isa.Strict
