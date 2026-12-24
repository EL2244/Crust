import NistP.Small.X86.StrictSound
import NistP.Small.X86.StubShape
import NistP.Small.X86.StubText
/-! # Callers for the further programs on secrets (part of the statements) -/
namespace NistP.Small.Extra.Stubs
open Isa Isa.Core Isa.X86 Isa.Sym

/-- Cases below 32: program 20 or 21 with any PACE below 16.  The 24 others: as fastp_sign8, for digests of 32, 48 and 64 bytes, with COLD (4) in PACE as in each first run. -/
def kind (i : ℕ) : ℕ := if i < 32 then i % 2 else 2 + (i - 32) % 3
def pace (i : ℕ) : ℕ := if i < 32 then i / 2 else 4 + (i - 32) / 3 % 4 + 8 * ((i - 32) / 12)
/-- Program 22, behind it the program that reads eight digests of n bytes and three words for registers.  The digests have the place of the given cells among the arguments. -/
def signing (D : Dump) (n : ℕ) : Run := { D.run 22 with prog := (D.run 22).prog ++ ((D.strided n).run 98).prog ++ [0, 0, 0], memIn := .replicate n 0 }
def case (D : Dump) (i : ℕ) : Run := if i < 32 then (D.paced (pace i)).run (20 + kind i) else signing (D.paced (pace i)) (16 * kind i)

/-- The stub of Check/Stub with two calls: it reads the digests, drops COLD and signs.  The stores of drain are left out. -/
def signer (field : String) (k : ℕ) (F : Form) (r : Run) : String :=
  let (n, b) := (8 * r.prog.length, 16 * ((r.prog.length + 1) / 2))
  let kept := [("%r12", "%rdi"), ("%r13", "%rsi"), ("%r14", "%rdx")].zipIdx
  (((Stub.body field k F { r with memIn := [] }).replace "(%rcx,%rax" "(%r8,%rax").replace "(%rcx), %xmm0" "(%r8), %xmm0").replace
    (Stub.lines ["movq %rdi, %r9", "movq %rdx, %r8", "movq %rsi, %rcx"]) (Stub.lines <|
      kept.flatMap (fun (x, j) => [s!"movq {x.1}, {n - 24 + 8 * j}(%rsp)", s!"movq {x.2}, {x.1}"]) ++
      ["xorl %r9d, %r9d", "xorl %r8d, %r8d", "xorl %edx, %edx", s!"leaq {b}(%rsp), %rsi", s!"leaq {n - 224}(%rsp), %rdi", s!"call fastprun_{field}", s!"andq $-5, {b + 952}(%rsp)",
        "movq %r12, %r9", "movq %r14, %r8", "movq %r13, %rcx", "movq %rsp, %rax"] ++ kept.map fun (x, j) => s!"movq {n - 24 + 8 * j}(,%rax,1), {x.1}")

/-- As Stub.file -/
def file (field : String) (D : Dump) : String :=
  "#include \"fastp_asm.h\"\n/* Written by Extra.Stubs.file. */\n" ++ String.join ((List.range 56).map fun i => let n := Stub.name field i
    Stub.lines [s!"FASTP_TEXT {n}", s!"FASTP_FUNC {n}", s!"movl ${pace i}, %r11d", s!"jmp L{field}_{kind i}"] ++
      (if i ∈ [0, 1, 32, 33, 34] then (if i < 32 then Stub.body else signer) field (kind i) D.form (case D i) else "") ++ Stub.lines [s!"FASTP_END {n}"])

/-- As Reading.stubLines -/
def text (f : String) (D : Dump) : List String :=
  (((file f D).splitOn "\n").drop 2).filterMap fun l => if l.startsWith "FASTP_TEXT " then none else some (l.replace "FASTP_FUNC " "FASTP_LOCAL ")

open X86.StubCalls in
/-- As callsOn, for signer: constants and programs, the call on the program that reads the digests, with these as input, then the call on program 22. -/
def signsOn (p : Program) (names : List (String × ℕ)) (f : String) (k : ℕ) (r : Run) : Bool :=
  (names.lookup s!"L{f}_{k}").any fun l => (p.labels.lookup s!"fastprun_{f}").any fun m =>
    let (n, b) := (8 * r.prog.length, 16 * ((r.prog.length + 1) / 2))
    let code := p.code.drop l
    let before := code.takeWhile (·.mn != .s .call)
    let s := setUp { r with memIn := [] }
    let (call, zero) : Instr × (ℕ → Instr) := ({ mn := .s .call, ops := [.label (.code m)] }, fun x => { mn := .s .xor, ops := [.r x 32, .r x 32] })
    let first := s.take (s.length - 6) ++ [(12, 7), (13, 6), (14, 2)].zipIdx.flatMap (fun (x, j) => [mov (onStack (n - 24 + 8 * j) 8) (.r x.1 64), mov (.r x.1 64) (.r x.2 64)]) ++
      [zero 9, zero 8, zero 2, { mn := .s .lea, ops := [.r 6 64, onStack b 0] }, { mn := .s .lea, ops := [.r 7 64, onStack (n - 224) 0] }]
    let second := [call, { mn := .s .and, ops := [onStack (b + 952) 8, .imm (-5)] }, mov (.r 9 64) (.r 12 64), mov (.r 8 64) (.r 14 64), mov (.r 1 64) (.r 13 64), mov (.r 0 64) (.r 4 64)] ++
      [12, 13, 14].zipIdx.map (fun (x, j) => mov (.r x 64) (.mem { index := some (0, 1), disp := BitVec.ofNat 64 (n - 24 + 8 * j), size := 8 })) ++ s.drop (s.length - 3) ++ [call]
    let a := before.length - first.length
    before.drop a == first && (code.drop before.length).take second.length == second &&
      ((before.take a).zipIdx l).all fun x => x.1.mn != .s .jmp && x.1.mn != .s .ret && (target x.1).all (fun j => l ≤ j && j ≤ x.2) &&
        x.1.ops.all fun | .r a _ => a != 11 && a != 1 | _ => true

/-- Each stub sets its value of PACE and jumps to a body that writes programs and constants of the dump and calls the entry of the field. -/
def Calls (p : Program) (names : List (String × ℕ)) (f : String) (D : Dump) : Prop :=
  (∀ i < 56, X86.StubCalls.entersAt p names f i (pace i) (kind i) = true) ∧ (∀ k < 2, X86.StubCalls.callsOn p names f k (case D k) = true) ∧ ∀ k < 3, signsOn p names f (2 + k) (case D (32 + k)) = true

/-- STATUS: what the bodies write and pass depends on PACE through r11 alone. -/
theorem setUp_paced (D : Dump) (v w i n : ℕ) : X86.StubCalls.setUp ((D.paced v).run i) = X86.StubCalls.setUp ((D.paced w).run i) ∧
    X86.StubCalls.setUp { signing (D.paced v) n with memIn := [] } = X86.StubCalls.setUp { signing (D.paced w) n with memIn := [] } := by
  have c (f : ℕ × ℕ → List Instr) (a : List Instr) :
      ((D.paced v).constants.zipIdx.map (·.swap)).flatMap (fun c => if c.1 = 119 then a else f c) =
      ((D.paced w).constants.zipIdx.map (·.swap)).flatMap (fun c => if c.1 = 119 then a else f c) := by
    simp only [List.flatMap, List.map_map, Dump.paced]
    congr 1
    refine List.ext_getElem (by simp) fun j _ _ => ?_
    by_cases e : j = 119
    · simp [e]
    · simp [e, List.getElem_set_ne (Ne.symm e)]
  have s (u) : (D.paced u).strided n = (D.strided n).paced u := rfl
  simp only [signing, s, Dump.run_paced, X86.StubCalls.setUp]
  exact ⟨by rw [c], by rw [c]⟩

theorem drop_behind {p : Program} {n} (h : p.code.length = n) (code names e) : (Stub.more p code names).code.drop e = if n ≤ e then code.drop (e - n) else (p.code ++ code).drop e := by
  subst h; split
  · rw [Stub.more, List.drop_append, List.drop_of_length_le ‹_›]; rfl
  · rfl

end NistP.Small.Extra.Stubs
