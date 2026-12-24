import NistP.Small.Check.Over
import NistP.Small.Check.Pace
import Isa.Found
import Isa.AbiInfer
import Isa.AbiJobs
import NistP.Machine.Strict.OrderCheck
/-!
# A caller for each secret program

The stub stands for the C around a run.  It takes out, in0, in1, the given cells and the tables (those that the run has), probes its frame page by page (it lies anywhere on a multiple of 16),
fills the memory that the run works on with the caller's r10, writes program and constants and copies tables and given cells into it, calls the machine, and clears its copy of the tables and of given elements (the public denominator of a peer's tables).
After the call it touches neither flags nor vector registers.
-/
namespace NistP.Small.Stub
open Isa Isa.Core Isa.X86 Isa.Sym

def args (r : Run) : List Isa.Arg :=
  [⟨r.out, true⟩, ⟨r.in0, false⟩, ⟨r.in1, false⟩, ⟨8 * r.memIn.length, false⟩, (⟨8 * r.tables, false⟩ : Isa.Arg)].filter (0 < ·.size)
def pages (r : Run) : Nat := (8 * (memoryWords + r.tables + r.prog.length + 1) + 4095) / 4096
def stack (r : Run) : Nat := 8 + 4096 * pages r + 8 + 16384 + 128
def name (field : String) (i : Nat) : String := s!"stub_{field}_{i}"

def lines (code : List String) : String := String.join (code.map fun l => (if l.startsWith "FASTP" || l.endsWith ":" then l else "  " ++ l) ++ "\n")

/-- The words that the run works on, and eight elements more: first word and count. -/
def used (F : Form) (r : Run) : List (Nat × Nat) :=
  let k := ((((Tape.start r).run F r (.c 0) r.prog).dirty.toList.zipIdx.filter fun x => x.1 && fieldAt ≤ x.2).map fun x => (x.2 - fieldAt) % if F.step = 1 then memoryWords else F.step).foldl max 0 + 1 + 8 * F.unit
  if F.step = 1 then [(0, fieldAt + k)] else (0, fieldAt) :: (List.range F.limbs).map fun j => (fieldAt + F.step * j, k)

/-- What follows the entry, which brings PACE in r11. -/
def body (field : String) (i : Nat) (F : Form) (r : Run) : String := Id.run do
  let n := s!"{field}_{i}"
  let reg (k : Nat) := ["%rdi", "%rsi", "%rdx", "%rcx", "%r8"].getD (([r.out, r.in0, r.in1, r.memIn.length, r.tables].take k).countP (0 < ·)) ""
  let loop (l : String) (bytes : Nat) (body : Nat → List String) := [s!"movl ${bytes}, %eax", s!"L{n}_{l}:"] ++ [32, 64, 96, 128].flatMap body ++ ["subq $128, %rax", s!"jne L{n}_{l}"]
  let whole := r.tables / 16 * 128
  let put (reg : String) (at' w : Nat) := [s!"movabsq ${w}, {reg}", s!"movq {reg}, {at'}(%rsp)"]
  let b := 16 * ((r.prog.length + 1) / 2)      -- the program, then the memory and the tables
  let m := b + 8 * memoryWords
  lines <| [s!"L{n}:", "pushq %rbx", "movq %rsp, %rbx", s!"movl ${pages r}, %eax", s!"L{n}_probe:", "leaq -4096(%rsp), %rsp", "movq %r10, (%rsp)",
      "decq %rax", s!"jne L{n}_probe", "vmovq %r10, %xmm0", "vpbroadcastq %xmm0, %ymm0"] ++
    (used F r).flatMap (fun x => loop s!"fill{x.1}" ((x.2 + 15) / 16 * 128) fun k => [s!"vmovdqu %ymm0, {(b + 8 * x.1 - k : Int)}(%rsp,%rax,1)"]) ++
    loop "tables" whole (fun k => [s!"vmovdqu -{k}({reg 4},%rax,1), %ymm0", s!"vmovdqu %ymm0, {m - k}(%rsp,%rax,1)"]) ++
    (List.range (r.tables % 16)).flatMap (fun k => [s!"vmovq {whole + 8 * k}({reg 4}), %xmm0", s!"vmovq %xmm0, {m + whole + 8 * k}(%rsp)"]) ++
    r.consts.flatMap (fun c => if c.1 = 119 then [s!"movq %r11, {b + 952}(%rsp)"] else put "%r10" (b + 8 * c.1) c.2) ++ r.prog.zipIdx.flatMap (fun w => put "%rax" (8 * w.2) w.1) ++
    r.memIn.zipIdx.flatMap (fun e => [s!"vmovq {8 * e.2}({reg 3}), %xmm0", s!"vmovq %xmm0, {b + 8 * e.1}(%rsp)"]) ++
    ["movq %rdi, %r9", if r.in1 = 0 then "xorl %r8d, %r8d" else "movq %rdx, %r8", "movq %rsi, %rcx", s!"leaq {m}(%rsp), %rdx", s!"leaq {b}(%rsp), %rsi",
      "movq %rsp, %rdi", s!"call fastprun_{field}"] ++
    (r.memIn.filter (fieldAt ≤ ·)).map (s!"movq $0, {b + 8 * ·}(%rsp)") ++ ["movl %eax, %edx", "movl $0, %eax", s!"leaq {m}(%rsp), %rdi",
      s!"movl ${r.tables}, %ecx", "rep stosq", "movl %edx, %eax", "movl $0, %edx", "movq %rbx, %rcx", "movq 0(,%rcx,1), %rbx", "leaq 8(%rcx), %rsp", "ret"]

/-- Cases below 64: program 0, 1, 2 or 12 by i % 4, with i / 4 in the word PACE.  The 48 others: signing with its further values of PACE. -/
def pace (i : Nat) : Nat := if i < 64 then i / 4 else (pacesOf 2).getD (i - 48) 0
def kind (i : Nat) : Nat := if i < 64 then i % 4 else 2
def case (D : Dump) (i : Nat) : Run := (D.paced (pace i)).run (if kind i = 3 then 12 else kind i)

def file (field : String) (D : Dump) : String :=
  "#include \"fastp_asm.h\"\n/* Written by Stub.file. */\n" ++ String.join ((List.range 112).map fun i => let n := name field i
    lines [s!"FASTP_TEXT {n}", s!"FASTP_FUNC {n}", s!"movl ${pace i}, %r11d", s!"jmp L{field}_{kind i}"] ++ (if i < 4 then body field i D.form (case D i) else "") ++ lines [s!"FASTP_END {n}"])

def sig (p : Program) (field : String) (i : Nat) (r : Run) : Sig :=
  { entry := (p.labels.lookup (name field i)).getD 0, args := args r, stack := stack r, «alias» := true, clears := true }

/-- The number of steps to the exit (a search). -/
partial def stepsTo (p : Program) (j : Job) (exit : Val) : Except String Nat := do
  let g := j.cfg p
  let some S0 := j.init p | throw "start"
  let mut (S, G, n) := (S0, Guard.init j S0, 0)
  while toVal j.nArg S.rip != exit do
    let some x := stepG g S G | throw s!"step {n}: refused at {match S.rip with | .code i => where_ p i | _ => ""}"
    (S, G, n) := (x.1, x.2, n + 1)
  return n

/-- The two parts of the stub, cut at the first STORE (a search). -/
def search (p : Program) (uses : List Use) (g : Sig) : Except String (Job × Job) := do
  let nD := p.data.length
  let aligns := [(nD, 16, (8 + 16 - g.stack % 16) % 16)]
  let cells (out : Bool) := (g.args.zipIdx.filter (·.1.out == out)).flatMap fun a => (List.range (cellsOf a.1.size)).map (Place.cell (nD + 1 + a.2))
  let ins := cells false ++ [.reg Loc.mxcsr, .reg 10]
  let moved := .cell nD (g.stack / 8) :: [3, 5, 12, 13, 14, 15].map Place.reg
  let cut := (p.labels.lookup "Lu_store").getD 0
  let j1 : Job := { entry := g.entry, regions := g.regions1 nD, aligns, pre := g.pre1 nD ++ (ins ++ moved).zipIdx.map (fun e => (e.1, .inp e.2)),
                    nArg := ins.length, pub := [], outs := [], steps := 0, uses, want := some [] }
  let j1 := { j1 with steps := ← stepsTo p j1 (.code cut) }
  let some (c1, _) := check p j1 | throw "the first part"
  let fixed := c1.post.filter fun | (_, .c _) | (_, .ptr ..) | (_, .code _) => true | _ => false
  let data := c1.post.filter fun | (.reg l, .any) => !isFlag l | (_, .any) | (_, .low ..) => true | (_, .inp i) => i < ins.length | _ => false
  let rest := (c1.post.filter fun | (_, .inp i) => ins.length ≤ i | _ => false) ++ [(.cell nD (g.stack / 8), .any)]
  let lows := data.zipIdx.filterMap fun | ((pl, .low _ hi), k) => some (pl, Val.low k hi) | _ => none
  let j2 : Job := { entry := cut, regions := g.regions2 nD, aligns, pre := fixed ++ (data ++ rest).zipIdx.map (fun e => (e.1.1, .inp e.2)) ++ lows,
                    nArg := data.length, pub := [], outs := cells true ++ [.reg 0], steps := 0, uses, want := some [] }
  let j2 := { j2 with steps := ← stepsTo p j2 (.inp (data.length + rest.length - 1)) }
  let some (c2, _) := check p j2 | throw "the second part"
  if !abiCheck g nD 16 8 c1 c2 then throw (explain g nD c1 c2)
  pure ({ j1 with uses := [] }, { j2 with uses := [] })

/-- The units of d but those that touch the caller's buffers, which end within a word. -/
def uses (p : Program) (d : Done) : List Use :=
  let l := ((p.labels.lookup "Lu_load").getD 0, (p.labels.lookup "Lu_load_done").getD 0)
  d.uses.reverse.filter fun u => u.c.entry < l.1 || l.2 < u.c.entry

def sysOk (p : Program) (d : Done) (g : Sig) : Except String (Job × Job) → Bool
  | .error _ => false
  | .ok j => (check p { j.1 with uses := uses p d }).any fun x => (check p { j.2 with uses := uses p d }).any fun y =>
    d.calls x.2 && d.calls y.2 && abiCheck g p.data.length 16 8 x.1 y.1

/-- The floor of the stack is 8 modulo 16, and END rounds the stack pointer to 64. -/
def ordered (p : Program) (g : Sig) : Bool := [8, 24, 40, 56].all (Strict.checkOrderAt Isa.Core.Instr.isLfence p g 64 · 100000000 true)

def joins (p : Program) (d : Done) (g : Sig) : Bool := foundOk (fun _ => search p (uses p d) g) (sysOk p d g)
def orders (p : Program) (name : String) (g : Sig) : Bool :=
  g.stack % 16 == 0 && g.stack < 2 ^ 32 && g.args.length ≤ 6 && ordered p g && p.labels.lookup name == some g.entry && p.forSecrets g.entry

end NistP.Small.Stub
