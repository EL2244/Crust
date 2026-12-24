import NistP.Edge.Isa.Features
import NistP.Small.Check.Flat
import NistP.Small.Check.Judge
/-! # Detection: what the code of a field needs, what stands for the processor's answers, drivers (part of the statements); checks -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Llvm

/-- The instructions that may follow instruction i: the places of code to which it jumps or calls, and the next one unless it is jmp, ret or ud2. -/
def next (x : Isa.Core.Instr) (i : Nat) : List Nat :=
  (x.ops.filterMap fun | .label (.code j) => some j | _ => none) ++ if x.mn == .s .jmp || x.mn == .s .ret || x.mn == .s .ud then [] else [i + 1]
def after (code : Array Isa.Core.Instr) (i : Nat) : List Nat := code[i]?.elim [] (next · i)

def machine (f : String) : Nat := ["portable384", "portable521", "mulx384", "mulx521", "avx2384", "avx2521", "ifma384", "ifma521", "neon384", "neon521", "sve384", "sve521", "words384", "ifma128384", "ifma128521"].idxOf f
/-- A machine writes its number to its output.  The answers lie in W from word 16 on: eax, ebx, ecx, edx of the leaves 0, 1 and 7, then XCR0; or AT_HWCAP and AT_HWCAP2 of getauxval, MIDR_EL1, and the answer to
PR_SVE_GET_VL.  Other questions are stuck.  Word 29 is set if XGETBV runs without OSXSAVE, or MIDR_EL1 is read without HWCAP_CPUID, where they fault. -/
def views (_ f : String) : Option (List Code → Code) :=
  let word (i : Code) := Code.load 8 (cell i)
  let cpuid (order : List Nat) (leaf sub : Code) :=
    let first := Code.ite leaf (.ite (b64 .xor leaf (k 1)) (.ite (b64 .or (b64 .xor leaf (k 7)) sub) .stop (k 24)) (k 20)) (k 16)
    seqs (order.zipIdx.map fun x => .store 8 (cell (k (3 + x.2))) (.cast (u 64) (u 32) (word (b64 .add first (k x.1)))))
  let gate (a : Code) := [must (b64 .eq a (k 0)), .store 8 (cell (k 29)) (b64 .or (word (k 29)) (b64 .xor (b64 .and (b64 .shr (word (k 22)) (k 27)) (k 1)) (k 1)))]
  let clang := "\"  xchgq  %rbx,$" ++ "{1:q}\\0A  cpuid\\0A  xchgq  %rbx,$" ++ "{1:q}\"\"={ax},=r,={cx},={dx},0,"
  let flags := "~{dirflag},~{fpsr},~{flags}\""
  if f == "\"mov $" ++ "{0:q}, rbx\\0Acpuid\\0Axchg $" ++ "{0:q}, rbx\"\"=&r,=&{ax},=&{cx},=&{dx},1,2,~{memory}\"" then some fun | [l, s] => cpuid [1, 0, 2, 3] l s | _ => .stop
  else if f == clang ++ "2," ++ flags then some fun | [l, s] => cpuid [0, 1, 2, 3] l s | _ => .stop
  else if f == clang ++ flags then some fun | [l] => cpuid [0, 1, 2, 3] l (k 1) | _ => .stop
  else if f == "@llvm.x86.xgetbv" then some fun | [a] => seqs (gate a ++ [word (k 28)]) | _ => .stop
  else if f == "\"xgetbv\"\"={ax},={dx},{cx}," ++ flags then some fun
    | [a] => seqs (gate a ++ [.store 8 (cell (k 3)) (.cast (u 64) (u 32) (word (k 28))), .store 8 (cell (k 4)) (b64 .shr (word (k 28)) (k 32))])
    | _ => .stop
  else if f == "\"barrier\"\"r\"" then some fun | [a, o] => .copy false (flat "fastp_at" [word (k 30)]) (at' a o) (word (k 31)) | _ => .stop
  else if f.startsWith "@machine_" then some fun | [_, _, _, _, _, _, _, _, _, _, a, o] => .seq (flat ".put" [Llvm.join [a, o], k (machine (f.drop 9).toString), k 1]) (k 0) | _ => .stop
  else if ["384::P384, 6", "521::P521, 9"].any (f == s!"@\"fastp::words::run::<fastp::p{·}>\"") then some fun | [_, _, _, _, _, _, _, _, _, _, a, o, _] => .seq (flat ".put" [Llvm.join [a, o], k (f.endsWith "9>\"").toNat, k 1]) (k 1) | _ => .stop
  else if Rust.empty.contains f then Rust.views "" "" "" true "" f
  else if f == "@getauxval" then some fun | [a] => .ite (b64 .xor a (k 16)) (.ite (b64 .xor a (k 26)) .stop (word (k 17))) (word (k 16)) | _ => .stop
  else if ["\"mrs $0, midr_el1\"\"=r\"", "\"mrs $" ++ "{0}, midr_el1\"\"=&r\""].contains f then some fun
    | [] => seqs [.store 8 (cell (k 29)) (b64 .xor (b64 .and (b64 .shr (word (k 16)) (k 11)) (k 1)) (k 1)), .store 8 (cell (k 3)) (word (k 18))]
    | _ => .stop
  else if f == "@prctl" then some fun | a :: _ => .ite (b64 .xor a (k 51)) .stop (.cast (u 64) (u 32) (word (k 19))) | _ => .stop
  else none

/-- Runs body in a fresh memory; W and B are variables 0 and 1 there, the two arguments 2 and 3. -/
def world (name : String) (objects words vars : Nat) (body : List Code) : List (String × Func) :=
  [(name ++ "'", ⟨4, vars, seqs (Rust.fresh objects ++ body)⟩),
   (name, ⟨2, 4, .scope 2 (k (8 * (32 + room + words))) 8 (.scope 3 (k 4096) 1 (.ret (calls (name ++ "'") [.get 2, .get 3, .get 0, .get 1])))⟩)]
def within (text : String) (more : Nat → List (String × Func)) : Program := let r := Llvm.read text 0 views; ⟨more r.2.1 ++ r.1.funcs, r.1.data⟩

/-- ask: from 13 answers to word 29 and the result of f, or of f on bits and the first answer (the bits of split, which index arrays, are tested and written back).  A call of prctl is read as one with fixed parameters. -/
def asking (text f : String) (bits := 0) (split : List Nat := []) : Program := within (text.replace "call i32 (i32, ...) @prctl" "call i32 @prctl" |>.replace "call noundef i32 (i32, ...) @prctl" "call noundef i32 @prctl"
    |>.replace "@prctl(i32 noundef, ...)" "@prctl(i32, i64, i64, i64, i64)") fun n =>
  world "ask" n 24000 5 [.copy false (cell (k 16)) (.get 2) (k 104), .store 8 (cell (k 29)) (k 0), .set 4 (.load 8 (cell (k 16))),
    seqs (split.map fun b => .ite (b64 .and (.get 4) (k (2 ^ b))) (.set 4 (b64 .or (.get 4) (k (2 ^ b)))) (.set 4 (b64 .and (.get 4) (k (2 ^ 64 - 1 - 2 ^ b))))),
    .set 4 (flat f (if bits = 0 then [] else [k bits, .get 4])), .store 8 (.get 3) (.load 8 (cell (k 29))), .ret (.get 4)]
def ask : Sum := ⟨"ask", [.arr 0 true false, .arr 1 false true], [⟨8, 104, false⟩, ⟨8, 8, true⟩], false, true, 0, none⟩

/-- two: f of two words. -/
def pairing (text f : String) (words := 64) : Program := within text fun n => world "two" n words 4 [.ret (flat f [.load 8 (.get 2), .load 8 (.step 8 (u 64) (.get 2) (k 1))])]
def two : Sum := ⟨"two", [.arr 0 true false, .arr 1 false false], [⟨8, 16, false⟩, ⟨8, 8, false⟩], false, true, 0, none⟩

/-- small: function kind of small.rs, from n bytes to an object of m bytes (in W if wide), which holds the second part of the input before. -/
def moving (text : String) (size kind n m : Nat) (wide : Bool) : Program := within text fun o =>
  world "small" o 40000 7 [.set 4 (flat "fastp_born" [k n, k 1]), .set 5 (flat "fastp_born" [k m, k (!wide).toNat]), .ite (k n) (.copy false (flat "fastp_at" [.get 4]) (.get 2) (k n)) .unset,
    .copy false (flat "fastp_at" [.get 5]) (.get 3) (k m), .set 6 (flat s!"@small{size}" [k kind, .get 4, k 0, k n, .get 5, k 0]), .copy false (.get 3) (flat "fastp_at" [.get 5]) (k m), .ret (.get 6)]
def small (n m : Nat) (wide : Bool) : Sum := ⟨"small", [.arr 0 true false, .arr 1 true true], [⟨1, n, false⟩, ⟨if wide then 8 else 1, m, true⟩], false, true, 0, none⟩

/-- small: drops a secret, or a peer (kind 6) with words of n bytes.  The result is what its bytes are at the empty assembly that is given its address and may read all memory; without that, ones. -/
def dropping (text : String) (size : Nat) (kind := 2) (n := size) : Program :=
  let mark (t a : String) := t.replace ("asm sideeffect " ++ a ++ ", \"r,~{memory}\"") "asm sideeffect \"barrier\", \"r\""
  within (mark (mark text ("inteldialect \"/* $" ++ "{0:q} */\"")) ("\"/* $" ++ "{0} */\"")) fun o =>
  world "small" o 40000 6 [.set 4 (flat "fastp_born" [k n, k (kind == 2).toNat]), .set 5 (flat "fastp_born" [k n, k (kind == 2).toNat]), flat ".fill" [.get 4, k 255, k n], .store 8 (cell (k 30)) (.get 4), .store 8 (cell (k 31)) (k n),
    .copy false (flat "fastp_at" [.get 5]) (.get 3) (k n), flat s!"@small{size}" [k kind, k 0, k 0, k n, .get 5, k 0], .copy false (.get 3) (flat "fastp_at" [.get 4]) (k n), .ret (k 0)]

/-- The result of f on two numbers, and the address of a function. -/
def result (P : Program) (l : List (Nat × Nat)) : List (Option Edge.Val) :=
  let m (a b : Nat) : Mem := ((P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Edge.Block)).toArray.push
    ⟨(Init.cells (.val 8 (.int a)) ++ Init.cells (.val 8 (.int b))).toArray, false, 8, none⟩)
  l.map fun x => match run P (fun _ _ _ => none) 10000 "two" [.ptr ⟨P.data.length, 0, 16, 0⟩, .ptr ⟨P.data.length, 0, 16, 0⟩] ⟨#[], m x.1 x.2, []⟩ with | some (.ok v, _) => some v | _ => none
def address (text f : String) : Nat := (Llvm.read text 0 views).2.2.getD f 1

/-! ## Checks (not trusted: Small/Cpu/Sound.lean) -/

def reach (code : Array Isa.Core.Instr) (entry : Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate (code.size + 1) false
  let mut todo := [entry]
  for _ in [0:4 * code.size] do
    let i :: r := todo | break
    todo := r
    if !seen.getD i true then seen := seen.set! i true; todo := after code i ++ r
  return seen
/-- The bits of what reach finds (a search). -/
def reached (p : Isa.Core.Program) (entry : Nat) : Nat := (reach p.code.toArray entry).foldr (fun b n => 2 * n + b.toNat) 0
def needsBy (p : Isa.Core.Program) (entry : Nat) (l : List Isa.Feature) (s : Nat) : Bool :=
  s.testBit entry && s < 2 ^ p.code.length && p.code.zipIdx.all fun x => !s.testBit x.2 || (next x.1 x.2).all s.testBit && (Isa.needs x.1).any (·.all l.contains)
def needsOk (p : Isa.Core.Program) (entry : Nat) (l : List Isa.Feature) : Bool := needsBy p entry l (reached p entry)

/-- The values that a word may have, if they are few. -/
abbrev Few := Option (List W)
def few (l : List W) : Few := if l.length ≤ 4096 then some l.eraseDups else none
def atom (s : Array Few) : Atom → Few | .c v => some [v] | .n i => s.getD i none
def slice (s : Array Few) (x : Slice) : Option (List Nat) :=
  match atom s x.src with
  | some l => some (l.map fun v => v.toNat >>> x.lo % 2 ^ x.len).eraseDups
  | none => if x.len ≤ 4 then some (List.range (2 ^ x.len)) else none
def slices (s : Array Few) : List Slice → Option (List Nat)
  | [] => some [0]
  | x :: r => do
    let a ← slice s x
    let b ← slices s r
    guard (a.length * b.length ≤ 4096)
    pure (a.flatMap fun v => b.map (v + 2 ^ x.len * ·))
def values (s : Array Few) : Stmt → Few
  | .op o a b c => match atom s a, atom s b, atom s c with
    | some x, some y, some z => few (x.flatMap fun u => y.flatMap fun v => z.map (o.eval u v))
    | _, some y, some z => if o = .mux then few (y ++ z) else if o = .eqz ∨ o = .ltu then some [0, 1] else none
    | _, _, _ => if o = .eqz ∨ o = .ltu then some [0, 1] else none
  | .cat l => (slices s l).bind fun v => few (v.map (BitVec.ofNat 64))
  | _ => none
def sets (g : Fn) : Array Few := g.body.foldl (fun s x => s ++ Array.replicate x.width (values s x)) (Array.replicate g.nIn none)

/-- If len bits of input i from lo on are v, result j has none of the bits of mask. -/
structure Case where
  (i len v lo j : Nat) (mask : W)

def Case.ok (c : Case) (π : List Bool) (h : Fn) : Bool :=
  c.len ≤ 64 && (fix h c.i c.len c.v c.lo).any fun g => wfBody g.nIn g.body && g.body.all (·.width == 1) &&
    let s := sets g
    ((g.outs.zip π).any (fun z => (atom s z.1).any (·.all fun w => (w != 0) != z.2)) || (g.outs[π.length + c.j]?.bind (atom s)).any (·.all (· &&& c.mask == 0)))

/-- If for each (i, len, v, lo) the len bits of input i from lo on are v, the bits of mask in the value are want. -/
structure Sets where
  fixed : List (Nat × Nat × Nat × Nat)
  (mask want : W)

def fixAll : List (Nat × Nat × Nat × Nat) → Fn → Option Fn
  | [], h => some h
  | c :: r, h => if c.2.1 ≤ 64 then (fix h c.1 c.2.1 c.2.2.1 c.2.2.2).bind (fixAll r) else none
def Sets.ok (c : Sets) (π : List Bool) (h : Fn) : Bool :=
  (fixAll c.fixed h).any fun g => wfBody g.nIn g.body && g.body.all (·.width == 1) &&
    let s := sets g
    ((g.outs.zip π).any (fun z => (atom s z.1).any (·.all fun w => (w != 0) != z.2)) || (g.outs[π.length + 1]?.bind (atom s)).any (·.all (· &&& c.mask == c.want)))

/-- As Sets, where besides input i under the mask m, shifted down by s bits, is not v, for each (i, m, v, s) of apart. -/
structure Other extends Sets where
  apart : List (Nat × W × W × Nat) := []
  safe : Bool := true      -- and nothing faults

def apartFn (a : Nat × W × W × Nat) : Fn := ⟨13, [.op .and (.n a.1) (.c a.2.1) (.c 0), .op .shr (.n 13) (.c (.ofNat 64 a.2.2.2)) (.c 0), .op .xor (.n 14) (.c a.2.2.1) (.c 0)], [.n 15]⟩
/-- The words of g that are such differences -/
def differences (g : Fn) (apart : List (Nat × W × W × Nat)) : List Nat := (g.body.zipIdx g.nIn).filterMap fun x => match x.1 with
  | .op .xor _ (.c v) _ => if apart.any (fun a => a.2.2.1 == v && a.1 < 13 && a.2.2.2 < 64 && Word.sameFn .nil 0 { g with outs := [.n x.2] } (apartFn a)) then some x.2 else none
  | _ => none
/-- The lowest bit of a word that begins with a constant, or of the conjunction of two such words -/
def lowCat (g : Fn) : Atom → Option Bool
  | .n j => if g.nIn ≤ j then match g.body[j - g.nIn]? with | some (.cat (⟨.c v, lo, _ + 1⟩ :: _)) => some (v.toNat.testBit lo) | _ => none else none
  | _ => none
def lowBit (g : Fn) (j : Nat) : Option Bool :=
  if g.nIn ≤ j then match g.body[j - g.nIn]? with
    | some (.op .and a b _) => if lowCat g a == some false || lowCat g b == some false then some false else if lowCat g a == some true && lowCat g b == some true then some true else none
    | _ => none else none
def settle (low : Nat → Option Bool) : Slice → Slice
  | x@⟨.n j, 0, 1⟩ => match low j with | some b => ⟨.c (.ofNat 64 b.toNat), 0, 1⟩ | none => x
  | x => x
def valuesBut (low : Nat → Option Bool) (z : List Nat) (s : Array Few) : Stmt → Few
  | .cat l => values s (.cat (l.map (settle low)))
  | x@(.op .eqz (.n j) _ _) => if z.contains j then some [0] else values s x
  | x@(.op .mux (.n j) b _) => if z.contains j then atom s b else values s x
  | x => values s x
def Other.ok (c : Other) (π : List Bool) (h : Fn) : Bool :=
  (fixAll c.fixed h).any fun g => wfBody g.nIn g.body && g.body.all (·.width == 1) &&
    let z := differences g c.apart
    let s := g.body.foldl (fun s x => s ++ Array.replicate x.width (valuesBut (lowBit g) z s x)) (Array.replicate g.nIn none)
    ((g.outs.zip π).any (fun y => (atom s y.1).any (·.all fun w => (w != 0) != y.2) || !y.2 && z.any (y.1 == .n ·)) ||
      (!c.safe || (g.outs[π.length]?.bind (atom s)).any (·.all (· == 0))) && (g.outs[π.length + 1]?.bind (atom s)).any (·.all (· &&& c.mask == c.want)))

/-- The paths below π, each with its function; those below a branch test the same word. -/
def leaves (P : Program) (u : Sum) : Nat → List Bool → Option (List (List Bool × Fn))
  | 0, _ => none
  | n + 1, π => match pathFn (pathEnv P Text.rules [] u π) u 1000000 with
    | some h => some [(π, h)]
    | none => do
      let l := (← leaves P u n (π ++ [true])) ++ (← leaves P u n (π ++ [false]))
      let word (h : Fn) : Fn := { h with outs := [h.outs.getD π.length (.c 0)] }
      guard (l.all fun x => π.length < x.2.outs.length && Word.sameFn .nil 0 (word x.2) (word (l.headD default).2))
      pure l
def casesOk (P : Program) (u : Sum) (cases : List Case) : Bool := (leaves P u 40 []).any (·.all fun x => cases.all (·.ok x.1 x.2))
def setsOk (P : Program) (u : Sum) (cases : List Sets) : Bool := (leaves P u 40 []).any (·.all fun x => cases.all (·.ok x.1 x.2))
def othersOk (P : Program) (u : Sum) (cases : List Other) : Bool := (leaves P u 40 []).any (·.all fun x => cases.all (·.ok x.1 x.2))
def equals (P : Program) (u : Sum) (g : Fn) : Bool := (pathFn (pathEnv P Text.rules [] u []) u 1000000).any (Word.sameFn .nil 0 · g)

end NistP.Small.Cpu
