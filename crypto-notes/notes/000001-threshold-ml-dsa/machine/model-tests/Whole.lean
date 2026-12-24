import MoulinBinary.Lift
import MoulinBinary.ControlRun
import MoulinBinary.BinKit
import MoulinBinary.Src
import MoulinBinary.Binaries
import MoulinBinary.Shown
import SpongeEnd.Place
import Sponge.Machine
import DataX64
import DataA64
/-! A whole call of make on the processor model, beside the erased run and the transducer. Argument: x64 or a64. DataX64 and DataA64 are
computable copies of the hints, made by whole.sh. -/
open Threshold Threshold.Processor Isa Isa.Core
open Threshold.Lang hiding W

abbrev Move := Option (Events × State × List Nat × List Nat)
def meaning (f : Mem → Env) (m : Mem) (ip : W) : Option (Instr × Micro × W) := do
  let (i, nx) ← (f m).code ip
  pure (i, ← sem (i.seenBy Machine.observer), nx)
/-- Control.step, with rights and instruction given. -/
def step' (c : Processor.Call) (R : Rights) (len : Nat) (y : Sym → W) (s : State) (i : Instr) (μ : Micro) (nx : W) : Move := do
  let (t, e) ← μ.step y nx (c.junk s).reg s
  let rs := μ.sets.map (·.1) ++ μ.undef
  guard ((Machine.listed i ∧ Machine.plain i (load s.mem s.rip.toNat 4)) ∧ inside [(c.P.code, len)] s.rip.toNat (nx - s.rip).toNat ∧ R.allow (val s c.T.sp) (val t c.T.sp) e ∧
    ∀ l ∈ rs, t.reg l = s.reg l ∨ l ∈ c.T.seen ∨ l ∈ c.T.upper ∧ t.reg l = 0)
  pure ([.leak (Machine.words e)], { t with reg := fun l => if l = Machine.parity then Machine.shadow i e (c.junk s).reg s else t.reg l },
    Machine.parity :: rs, Control.stored e)
example (c : Processor.Call) (f s) : ((meaning f s.mem s.rip).bind fun x => step' c c.rights c.I.bytes.length (f s.mem).sym s x.1 x.2.1 x.2.2) = Control.step c f s := by
  unfold meaning Control.step
  cases (f s.mem).code s.rip with
  | none => rfl
  | some x => simp only [Option.bind_eq_bind, Option.bind_some]; cases sem (x.1.seenBy Machine.observer) <;> rfl
def up (R : Array W) (M : ByteArray) (ip : W) : State := ⟨(R.getD · 0), fun a => .ofNat 8 (M.get! a.toNat).toNat, ip⟩
/-- The run by Call.move with the code of the hash functions, or by Call.moveOn with π at k. Calls out and π get c, which lacks the range
of the code. The code is read once, since no step may write to it. -/
partial def go (c : Processor.Call) (G : Rights) (code : Array (Thunk (Option (Instr × Micro × W)))) (k : Nat) (π : Bytes → Array Nat)
    (R : Array W) (M : ByteArray) (ip : W) (acc : Array (Ev Store)) : Array (Ev Store) :=
  let s := up R M ip
  if ip.toNat = c.P.back then acc ++ (c.last s).toArray else
  match (match (c.P.caller.drop 1).idxOf? ip.toNat with
    | some j => (c.out (j + 1) s).map fun x => (x.1, x.2, .range Loc.count, [])
    | none => if ip.toNat = c.P.code + k then
        let a := load s.mem (val s c.T.fp + 8) 8
        let y := π (bytes s.mem a 200)
        (c.permute (fun _ i => .ofNat 256 (rd y i)) s).map fun x => (x.1, x.2, .range Loc.count, .range' a 200)
      else (code[ip.toNat - c.P.code]?.bind (·.get)).bind fun x => step' c G code.size (fun _ => 0) s x.1 x.2.1 x.2.2 : Move) with
  | some (l, ⟨reg, mem, ip⟩, rs, ms) =>
    let rs := rs.map fun l => (l, reg l)
    let ms := ms.map fun a => (a, (mem (.ofNat 64 a)).toNat.toUInt8)
    go c G code k π (rs.foldl (fun R x => R.set! x.1 x.2) R) (ms.foldl (fun M x => M.set! x.1 x.2) M) ip (acc ++ l.toArray)
  | none => acc.push .fault
/-- Tr.feed as a loop. -/
partial def feed {σ : Type} (t : Tr) (e : Array (Ev σ)) (i : Nat) (acc : Array (Ev σ)) : Array (Ev σ) :=
  match t with
  | .done => acc
  | .put l k => feed k e i (acc.push (.leak l))
  | .get k => if h : i < e.size then
      (match e[i] with | .leak l => feed (k (some l)) e (i + 1) acc | x => feed (k none) e (i + 1) (acc.push x)) else acc
def flat {σ : Type} : Ev σ → Nat × List Nat
  | .leak w => (0, w) | .hash .. => (1, []) | .reveal w => (2, w) | .commit _ => (3, []) | .reply a _ => (4, a) | .fault => (5, [])
def word (v : Nat) : Bytes := (List.range 8).map fun k => v >>> (8 * k) % 256
def kf (x : Bytes) : Array Nat :=
  let l := Keccak.f (Keccak.xorBlock (Array.replicate 25 0) x); ((List.range 200).map (Keccak.byte l)).toArray
/-- Keccak-f, but with another seed of the noise on the block of G for the seed d. -/
def kf' (d x : Bytes) : Array Nat :=
  if x.take 34 = d ++ [3, 6] then (kf x).mapIdx fun i v => if 32 ≤ i ∧ i < 64 then v ^^^ 0xA5 else v else kf x

def main (args : List String) : IO Unit := do
  let arm := args == ["a64"]
  let (B, p) := (moulin JCode.entry arm, JCode.entry .make)
  let (T, len) := (B.T, B.I.bytes.length)
  let io := (len + 15) / 16 * 16 + 64
  let co := io + 64 + (B.entry .make).2 + 64
  let over := if T.link = none then 8 else 0
  let top := co + 256 + B.I.stack - over
  let back := top + 1000
  let as := [io, io + 64, co, 0, co, 0, co, 0, co, 0, co, 0, co, 128]
  let regs : Array W := (Array.range Loc.count).map fun r => .ofNat 64 (if r = T.sp then top else if T.link = some r then back else
    ((T.args.zip as).lookup r).getD (if r ∈ T.free then 170 else 5))
  let P : Processor.Place := ⟨0, io, io + 64, .replicate 6 co, [7, back + 1, back + 2, back + 3], back, (regs.getD · 0)⟩
  let (D, keeps, V) := if arm then (MoulinA64C.data, MoulinA64C.keeps, Small.A64.view) else (MoulinX64C.data, MoulinX64C.keeps, Small.X64.full)
  let coins := (List.range 128).map fun i => (7 * i * i + i + 31) % 256
  let c := B.call JCode.entry .make P [[], [], [], [], [], coins] id false
  let mut m : Array Nat := B.I.bytes.toArray ++ Array.replicate (top + 200 - len) 0x5A
  m := splice (splice m io (P.caller.flatMap word).toArray) co coins.toArray
  if T.link = none then m := splice m top (word back).toArray
  m := splice m (top + over) ((as.drop T.args.length).flatMap word).toArray
  let M : ByteArray := ⟨m.map (·.toUInt8)⟩
  let code := (Array.range len).map fun a => Thunk.mk fun _ => meaning T.fetch (up regs M 0).mem (.ofNat 64 a)
  let run (k π) := go { c with I := { c.I with bytes := [] } } c.rights code k π regs M (.ofNat 64 (B.entry .make).1) #[]
  let u := (settle ([], []) (run (2 ^ 63) kf).toList).toArray
  let key (l : Array (Nat × List Nat)) := (l.filter (·.1 == 4)).toList.map (·.2)
  IO.println s!"model: {u.size} events, fault {u.any (flat · == (5, []))}, swept {u.back?.map flat == some (0, c.swept)}"
  IO.println s!"seed {coins.take 64} key {key (u.map flat)}"
  let e := ((eraseEntry p [] [] [] 0 0 128).feed (m := Id) keccakOracle ((noLeak u.toList).map open_)).1.toArray
  let image := D.image.bytes.toArray
  let ops := (Array.range len).map fun a => Thunk.mk fun _ => Small.Bridge.Lift.op D.T image a
  let v := feed (Small.Bridge.Lift.shows V (ops[·]?.bind (·.get)) (fun _ => D.held keeps D.wide Small.srcMoulin p) () P c.lens) e 0 #[]
  IO.println s!"erased run: {e.size} events; transducer: {v.size} events, equal to the model {v.map flat == u.map flat}"
  let (a, b) := ((run (Moulin.Perm.moulinK arm) kf).map flat, (run (Moulin.Perm.moulinK arm) (kf' (coins.take 32))).map flat)
  IO.println s!"two functions: leaks equal {a.filter (·.1 == 0) == b.filter (·.1 == 0)}, keys equal {key a == key b}, key over Keccak-f as above {key a == key (u.map flat)}"
