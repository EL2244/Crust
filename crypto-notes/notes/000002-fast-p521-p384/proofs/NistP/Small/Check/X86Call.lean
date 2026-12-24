import NistP.Small.Check.Over
import NistP.Small.Check.Expect
import NistP.Small.Check.Pace
/-! # The calls of the machines of machine_x86_64.S (part of the statements) -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

structure Field where
  name : String      -- ifma521, ..
  limbs : Nat
  lanes : Nat        -- 0: general registers
  words : Nat
  deriving Inhabited

def Field.ifma (F : Field) : Bool := ["ifma384", "ifma521", "ifma128384", "ifma128521"].contains F.name

def field (name : String) : Field :=
  match name with
  | "ifma521" => ⟨name, 11, 4, 9⟩ | "ifma384" => ⟨name, 8, 4, 6⟩ | "ifma128521" => ⟨name, 11, 2, 9⟩ | "ifma128384" => ⟨name, 8, 2, 6⟩ | "mulx521" => ⟨name, 9, 0, 9⟩ | "avx2384" => ⟨name, 8, 4, 6⟩ | "avx2521" => ⟨name, 9, 4, 9⟩ | _ => ⟨name, 6, 0, 6⟩

def margin := 16384
def decodeWords : List Nat → List Nat
  | w :: v :: r => if w % 256 = 18 ∨ w % 256 = 23 ∨ w % 256 = 24 then w :: decodeWords r else w :: decodeWords (v :: r)
  | l => l

/-- The run reads the word CHOICE (169): it has an instruction from BASE on, or END n with n > 1. -/
def routed (r : Run) : Bool := (decodeWords r.prog).any fun w => 31 ≤ w % 256 || w % 256 == 0 && 2 ≤ w / 256 % 256
/-- The stack below the frame: END n, n > 1, clears as many pages as byte n − 2 of CHOICE says and 256 bytes; runs on public data have room for both routines. -/
def depth (r : Run) : Nat :=
  let (c, n) := ((r.consts.lookup 169).getD 0, (decode (r.prog.getLastD 0)).n)
  if r.opens then 32768 else if !r.secret then max margin (4096 * max (c % 256) (c / 256 % 256)) else if n < 2 then margin else 4096 * (c / 256 ^ (n - 2) % 256) + 256
/-- The words CPU (109) and MODE (129), which the machine does not read, may hold anything; so may CHOICE where the run does not read it, and PACE (119) without IFMA, where it is public: the entry asks for the code by it. -/
def call (p : Program) (F : Field) (r : Run) : Call :=
  let consts := r.consts.filter fun e => e.1 != 109 && e.1 != 129 && (F.ifma || e.1 != 119) && (routed r || e.1 != 169)
  { r with consts, keeps := (if F.ifma then [] else [119]) ++ (if routed r then [] else [169]) ++ r.keeps, shown := if F.ifma then [] else [119], entry := (p.labels.lookup ("fastprun_" ++ if !r.secret && r.opens then "open384" else F.name)).getD 0, stack := depth { r with consts } + 120 }

/-- The state of a comb writer: T0 to T3 and the elements (of twelve words, nine). -/
def state (D : Dump) : List Nat := List.range' (slot 17) 40 ++ (List.range' fieldAt (memoryWords - fieldAt)).filter fun k => D.form.unit != 12 || (k - fieldAt) % 4 != 3
def inState (D : Dump) : Arg → Arg
  | .elem c l => .elem c (l.map fun k => 40 + if D.form.unit = 12 then (k - fieldAt) / 4 * 3 + (k - fieldAt) % 4 else k - fieldAt) | .data k l => .data k (l.map (· - slot 17)) | a => a
def writerRun (D : Dump) (prog : List Nat) : Run := { prog, consts := D.constants.zipIdx.map (·.swap), memIn := state D, memOut := state D }
def writerGiven : List Given := [0, 1, 2, 3].map fun i => .data 0 (number9 (slot i)) (10 + i)

/-- The values of PACE, in groups that compute alike: on IFMA bit 1 takes eight elements at a time, with loops of their own unless bit 3 is set, and with bit 4 two inversions are one unit, which takes PACE as an argument; the others ask for code or wait. -/
def Field.paces (F : Field) : List (List Nat) :=
  if F.ifma then if F.lanes = 4 then [0, 128].flatMap fun h => [[0, 1, 4, 5, 8, 9, 12, 13], [2, 3, 6, 7], [10, 11, 14, 15]].map (·.map (h + ·)) ++ (List.range' (h + 16) 16).map ([·])
    else [0, 16, 128, 144].map (List.range' · 16) else [pacesOf 2]

def Field.every (F : Field) (l : List Nat) : List (List Nat × Nat) := (if F.ifma then [0, 16, 128, 144].map (List.range' · 16) else [pacesOf 2]).flatMap fun vs => l.map (vs, ·)
def Field.each (F : Field) (l : List Nat) : List (List Nat × Nat) := F.paces.flatMap fun vs => (l.filter fun i => vs.headD 0 < 16 || i == 2).map (vs, ·)      -- the high bits are set for signing alone

def secrets : List Nat := [0, 1, 2, 12]
def publics : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18]

end NistP.Small.X86
