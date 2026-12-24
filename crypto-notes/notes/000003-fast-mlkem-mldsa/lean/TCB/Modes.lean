import TCB.Routine
import TCB.Steps
/-!
# Entry and exit code

`enter` sets MXCSR to 0x1fbf or sets DIT; `leave` restores the saved mode and clears registers. These routines take their
arguments in registers, and all their inputs are public. The statement for `copy` follows.
-/
namespace PQ.Edge
open Isa
open Isa.Core
open Isa.X86

/-- The inputs are in the registers `ins`; `post` gives the contents of the changed registers, and no other register changes.
On x86-64 eight bytes below the return address may be overwritten. -/
def contract (a64 : Bool) (ins : List Loc) (post : List (Loc × Val)) (nD entry : Nat) : Contract :=
  let regs := ins.zipIdx.map fun e => (Place.reg e.1, Val.inp e.2)
  let post := post.map fun e => (Place.reg e.1, e.2)
  if a64 then
    { entry, regions := [], aligns := [], pre := regs ++ [(.reg A64.link, .inp ins.length)],
      post := post ++ [(.reg A64.link, .inp ins.length)],
      exit := .inp ins.length, pub := List.range ins.length }
  else
    { entry, regions := [⟨nD, 0, 8, true⟩, ⟨nD, 8, 16, false⟩], aligns := [(nD, 16, 0)],
      pre := (.reg rsp, .ptr nD 8) :: regs ++ [(.cell nD 1, .inp ins.length)],
      post := post ++ [(.reg rsp, .ptr nD 16), (.cell nD 0, .any)], exit := .inp ins.length, pub := List.range ins.length }

def Leaf (p : Program) (name : String) (a64 : Bool) (ins : List Loc) (post : List (Loc × Val))
    (P : List W → Prop) (f : List W → List W) : Prop :=
  ∃ entry, p.labels.lookup name = some entry ∧
    ∀ env, Loaded env p → Meets env p (contract a64 ins post p.data.length entry) f P

def zero (l : List Loc) : List (Loc × Val) := l.map (·, .c 0)
def vectors (l : List Nat) (lanes : Nat) : List Loc := l.flatMap fun n => (List.range lanes).map (Loc.v n)

/-- rcx, rdx, rsi, rdi, r8 to r11, the flags, and the given number of lanes of the first 16 vector registers. -/
def clearedLow (lanes : Nat) : List (Loc × Val) :=
  (Loc.zf, .c 1) :: zero ([1, 2, 6, 7, 8, 9, 10, 11, Loc.cf, Loc.sf, Loc.of] ++ vectors (List.range 16) lanes)

def clearedSse2 := clearedLow 2
def clearedAvx2 := clearedLow 8

def clearedAvx512 : List (Loc × Val) := clearedAvx2 ++ zero (vectors (List.range' 16 16) 8 ++ (List.range 8).map Loc.k)

/-- x1 to x17, the flags, FPSR, v0 to v7 and v16 to v31. -/
def clearedA64 : List (Loc × Val) :=
  (A64.zLoc, .c 1) :: (A64.cLoc, .c 1) :: zero ([A64.nLoc, A64.vLoc, A64.fpsrLoc] ++ (List.range' 1 17).map A64.xLoc ++
    vectors (List.range 8 ++ List.range' 16 16) 4)

/-- MXCSR is set to 0x1fbf, and the previous value is returned. -/
def EntersX86 (p : Program) (name : String) : Prop :=
  Leaf p name false [Loc.mxcsr] [(rax, .out 0), (Loc.mxcsr, .c 0x1fbf)] (fun _ => True) fun x => [(x.getD 0 0).ext 0 16]

/-- MXCSR is set to the saved value with the six exception flags set; the second argument is returned. -/
def LeavesX86 (p : Program) (name : String) (cleared : List (Loc × Val)) : Prop :=
  Leaf p name false [argReg 0, argReg 1] ((rax, .out 0) :: (Loc.mxcsr, .out 1) :: cleared)
    (fun x => (x.getD 0 0).toNat < 2 ^ 16) fun x => [(x.getD 1 0).ext 0 32, x.getD 0 0 ||| 63]

def EntersA64 (p : Program) (name : String) : Prop :=
  Leaf p name true [A64.ditLoc] [(A64.ret, .out 0), (A64.ditLoc, .c 1)] (fun x => (x.getD 0 0).toNat < 2)
    fun x => [x.getD 0 0 <<< 24]

def LeavesDit (p : Program) (name : String) : Prop :=
  Leaf p name true [A64.argReg 0, A64.argReg 1] ((A64.ret, .out 0) :: (A64.ditLoc, .out 1) :: clearedA64)
    (fun _ => True) fun x => [(x.getD 1 0).ext 0 32, (x.getD 0 0).ext 24 1]

def LeavesNeon (p : Program) (name : String) : Prop :=
  Leaf p name true [A64.argReg 1] ((A64.ret, .out 0) :: clearedA64) (fun _ => True) fun x => [(x.getD 0 0).ext 0 32]

def branches : Mn → Bool
  | .s .jmp | .s (.jcc _) | .s .call | .a .b | .a .bl | .a (.bcond _) | .a (.cbz ..) | .a (.tbz ..) => true
  | _ => false

/-- The mnemonics from a label to the first return; empty if a branch or call is among them. -/
def text (p : Program) (name : String) : List Mn :=
  let l := ((p.code.drop ((p.labels.lookup name).getD p.code.length)).map (·.mn)).takeWhile fun m => m != .s .ret && m != .a .ret
  if l.any branches then [] else l

/-- The event accesses only the `n` bytes from `a` on. -/
def Within (e : Event) (a : W) (n : Nat) : Prop := (e.addr - a).toNat + e.size ≤ n

/-- `copy(to, from, n)` for `n ≥ 32`, where `to` lies at least 32 bytes below `from` or above the whole source. The leakage is a
function of the addresses and of `n`. -/
def Copies (p : Program) (name : String) (a64 : Bool) : Prop :=
  let g : Sig := { a64, params := [], mx := false }
  ∃ entry, p.labels.lookup name = some entry ∧ ∀ env, Loaded env p → ∃ T : W → W → Nat → W → List Event,
    ∀ (s : State) u (to «from» sp : W) n, s.rip = env.sym (.code entry) →
      s.reg (g.arg 0) = to → s.reg (g.arg 1) = «from» → s.reg (g.arg 2) = BitVec.ofNat 64 n → s.reg g.sp = sp →
      32 ≤ n → to.toNat + n < 2 ^ 64 → «from».toNat + n < 2 ^ 64 → (to.toNat + 32 ≤ «from».toNat ∨ «from».toNat + n ≤ to.toNat) →
      (a64 = false → sp.toNat + 8 ≤ 2 ^ 64 ∧ (sp.toNat + 8 ≤ to.toNat ∨ to.toNat + n ≤ sp.toNat)) →
      ∃ s', Steps env u s s' (T to «from» n sp) ∧
        s'.rip = (if a64 then s.reg A64.link else s.mem.word sp 8 0) ∧ s'.reg g.sp = (if a64 then sp else sp + 8) ∧
        (∀ l ∈ g.saved ++ g.fixed, s'.reg l = s.reg l) ∧
        (∀ a, s'.mem a = if (a - to).toNat < n then s.mem («from» + (a - to)) else s.mem a) ∧
        ∀ e ∈ T to «from» n sp, e.size = 0 ∨ Within e to n ∨ e.isStore = false ∧ (Within e «from» n ∨ a64 = false ∧ Within e sp 8)

end PQ.Edge
