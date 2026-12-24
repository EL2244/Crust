import NistP.Small.Check.Text
import NistP.Small.Check.Macro
import NistP.Small.Check.SeamLanes
import NistP.Small.Check.Pace
/-! # The functions of fastp.h over the assembly: what stands for a run (part of the statements), and the check -/
namespace NistP.Small.Text
open NistP.Edge NistP.Edge.Sym

/-- Function a calls routines; with divisions it then asks for no loops (32) and, on secrets, no INVERT (64), and MIXED gives RUNS (256). -/
def _root_.NistP.Small.Dump.byRoutine (D : Dump) (a : Nat) : Bool := if a = 1 then D.has 3 else if a = 3 then D.sums && D.has 3 else a < 3 && D.has 2
def _root_.NistP.Small.Dump.spared (D : Dump) (a : Nat) : Nat := if D.divides then if a = 3 then 32 else 96 else 0

/-- PACE in the first runs of function a under cpu: COLD (4) goes after the first; on kept tables of P-384 PACED (1) goes and MIXED gives WIDE (2), and PACED under a key; of P-521 MIXED gives PACED, and SHORT gives WIDE, and PACED under a key; in sign IFMA gives PAIRED (16) and AVX2 WIDE_PAIR (128).  With routines MIXED gives RUNS (256), and PACED for BASE. -/
def paces (D : Dump) (cpu a : Nat) : List Nat :=
  let p := Prep.paceOf cpu
  let mixed := cpu / 8192 % 2
  if D.byRoutine a ∨ a = 3 ∧ (D.has 3 ∨ D.has 6) then
    let q := (if a = 0 ∨ a = 2 then p ||| mixed else p) + (if D.byRoutine a then D.spared a else 0) + (if D.divides ∨ a = 3 then mixed * 256 else 0) + (if a = 2 then cpu / 32 % 2 * 128 else 0); (q + 4) :: .replicate 2 q else
  let p := if a = 1 ∨ a = 3 then p else if D.form.size = 48 then (p ||| cpu / 8192 % 2 * 2) &&& 14 else p ||| cpu / 1024 % 2 * 2 ||| cpu / 8192 % 2
  let p := if a = 4 then p ||| (if D.form.size = 48 then mixed else cpu / 1024 % 2) else p
  let p := if a = 2 then p ||| cpu % 2 * 16 ||| cpu / 32 % 2 * 128 else p
  (p + 4) :: .replicate (if a = 4 then 3 else 16) p

/-- The text that BASE loads stands as zeros; that of the other curve has one word. -/
def texts (D : Dump) : String := s!"const uint64_t fastp_text{D.form.bits}[] = \{[{D.ahead}] = 0}, fastp_text{905 - D.form.bits}[] = \{0};\n"

/-- The values of PACE in all runs of function a over routines; verify may begin anew. -/
def among (D : Dump) (cpu a : Nat) : List Nat := (paces D cpu a ++ if a ∈ [3, 4] then [4, 0].map (Prep.paceOf cpu + ·) ++ paces D cpu 3 else []).eraseDups

/-- PACE / 16 has to be in l: tests of those of its bits on which that depends -/
def within : List Nat → List Nat → String
  | [], l => if l = [] then "__builtin_trap();" else ""
  | b :: bits, l =>
    let (on, off) := ((l.filter (·.testBit b)).map (· - 2 ^ b), l.filter (!·.testBit b))
    if on.all off.contains && off.all on.contains then within bits off else s!"if (m[PACE] >> {4 + b} & 1) \{ {within bits on} } else \{ {within bits off} }"

/-- The machine of a field as the C code sees it: it knows the programs, asks for the constants (but those of free) and for the memory apart from the other arguments, hands all words
on which the call depends to fastp_machine i and fastp_left i outside, lays down the results of the first, and puts the words of the second into all memory but
the cells that the run keeps and, after a public run, the constants that it asked for and PACE (119).  fastp_paced runs before each call (counted, ahead): PACE has to be paces[k] in call k, and in all calls one of among or, without these, below 256; unless it is free, PACE / 16 has to be in highs i in run i (99: END 1 alone). -/
def shim (symbol : String) (runs : List (Nat × Run)) (free paces : List Nat) (among : List Nat := []) (highs : Nat → List Nat := fun i => (pacesOf i).map (· / 16)) : String :=
  let high (i : Nat) := if free.contains 119 then "" else s!"  {within (List.range 5) (highs i)}\n"
  "typedef int outside(const uint64_t *in, uint64_t *out);
typedef void others(const uint64_t *in, uint64_t *out);
uint64_t fastp_control(void);
static int same(const uint64_t *a, const uint64_t *b, int n) { for (int i = 0; i < n; i++) if (a[i] != b[i]) return 0; return 1; }
static void words_apart(uint64_t *restrict m, const uint64_t *x) { (void)m, (void)x; }
static void bytes_apart(uint64_t *restrict m, const uint8_t *x) { (void)m, (void)x; }
static void gather(uint64_t *z, const uint8_t *b, int n) { for (int i = 0; i < n; i++) z[i / 8] = (i % 8 ? z[i / 8] : 0) | (uint64_t)b[i] << i % 8 * 8; }
static int perform(outside *f, others *g, const uint64_t *at, const uint64_t *constants, int fixed, int before, int spans, int after, int lost, int words, int n0, int n1, int n,
                   uint64_t *in, uint64_t *results, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) {
  uint64_t left[MEMORY], *more = in + before + words + (n0 + 7) / 8 + (n1 + 7) / 8;
  const uint64_t *to = at + 2 * (fixed + spans), *rest = to + 2 * after;
  if (words) words_apart(m, tables);
  if (n0) bytes_apart(m, in0);
  if (n1) bytes_apart(m, in1);
  if (n) bytes_apart(m, out);
  holding(m, constants, at, fixed);
  gathered(in, m, at + 2 * fixed, spans);
  copy(in + before, tables, words), gather(in + before + words, in0, n0), gather(in + before + words + (n0 + 7) / 8, in1, n1);
  more[0] = fastp_control();
  copy(more + 1, m, MEMORY), gather(more + 1 + MEMORY, out, n);
  int status = f(in, results);
  g(in, left);
  for (int i = 0; i < lost; i++) copy(m + rest[2 * i], left + rest[2 * i], (int)rest[2 * i + 1]);
  scattered(m, results + (n + 7) / 8, to, after);
  unpack(out, results, n);
  return status;
}\n" ++ array "paces" (paces ++ [0]) ++ s!"void fastp_paced(uint64_t *count, const uint64_t *m) \{
  uint64_t k = *count;
  if ({if among = [] then "m[PACE] > 255" else "(" ++ " && ".intercalate (among.map fun v => s!"m[PACE] != {v}") ++ ")"} || (k < {paces.length} && m[PACE] != paces[k])) __builtin_trap();
  *count = k + 1;
}\n" ++ String.join (runs.map fun (i, r) =>
    let kept := Std.HashSet.ofList (r.keeps ++ if r.secret then [] else 119 :: (r.consts.map (·.1)).filter (!free.contains ·))
    let consts := r.consts.filter (!(119 :: free).contains ·.1)
    let lost := (List.range memoryWords).filter (!kept.contains ·)
    array s!"program{i}" r.prog ++ array s!"at{i}" (flatSpans (consts.map (·.1)) ++ flatSpans r.memIn ++ flatSpans r.memOut ++ flatSpans lost) ++ array s!"constants{i}" (consts.map (·.2)) ++
    s!"outside fastp_machine{i};
others fastp_left{i};
static int run{i}(uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) \{
  uint64_t in[{r.nArg + 1 + memoryWords + cellsOf r.out}], results[{1 + cellsOf r.out + r.memOut.length}];
{high i}  return perform(fastp_machine{i}, fastp_left{i}, at{i}, constants{i}, {(spans (consts.map (·.1))).length}, {r.memIn.length}, {(spans r.memIn).length}, {(spans r.memOut).length}, {(spans lost).length},
                 {r.tables}, {r.in0}, {r.in1}, {r.out}, in, results, m, tables, in0, in1, out);
}\n") ++ s!"int {symbol}(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) \{\n  words_apart(m, program);
  if (program[0] == 256) \{ /* END 1 alone (Wipes) */
  {high 99}    holding(m, constants{(runs.headD default).1}, at{(runs.headD default).1}, {(spans (((runs.headD default).2.consts.filter (!(119 :: free).contains ·.1)).map (·.1))).length});
    __builtin_memset(m, 0, 8 * FIELD_AT);
    return 0;
  }\n" ++
    String.join ((runs.filter (!·.2.opens)).map fun (i, r) => s!"  if (same(program, program{i}, {r.prog.length})) return run{i}(m, tables, in0, in1, out);\n") ++ "  __builtin_trap();\n}\n" ++
    String.join ((runs.filter (·.2.opens)).map fun (i, r) => s!"int fastp_run_open384(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out)
\{
  words_apart(m, program);
  if (!same(program, program{i}, {r.prog.length})) __builtin_trap();
  return run{i}(m, tables, in0, in1, out);
}\n")

/-- The word behind the curve, which no type of the code reaches, counts the calls of the machine.  fastp_before asks that the memory begins skew words into the work area: rest bytes before its end. -/
def joint (skew : Nat) (driver : String) : String :=
  [("  fastp_curve c;\n", s!"  uint64_t all[{curveWords + 1}];\n  fastp_curve *c = fastp_curve_at(all);\n  all[{curveWords}] = 0;\n"),
    ("&c", "c"), ("c.opaque", "c->opaque"), ("static int call(", "fastp_curve *fastp_curve_at(uint64_t *p);\nstatic int call(")].foldl (fun t e => t.replace e.1 e.2) driver ++
  s!"void fastp_paced(uint64_t *count, const uint64_t *m);
int fastp_before(uint64_t *all, const uint64_t *m, uint64_t rest) \{
  if (rest != {8 * (workWords - skew)}) __builtin_trap();
  fastp_paced(all + {curveWords}, m);
  return 0;
}\n"

/-- Calls through the member run of a field, at' bytes into it, get the value of fastp_before as one more argument; the first parameter of the caller has to be the curve. -/
def seventh (at' : Nat) : Code → Code
  | .call f@(.load 8 (.step 1 _ _ (.num n))) l@(.arg p (.arg m@(.narrow x _) (.arg t (.arg a (.arg b (.arg o .nil)))))) =>
    .call f (if n = at' then .arg p (.arg m (.arg t (.arg a (.arg b (.arg o (.arg (.call (.fn "fastp_before") (.arg (.get 0) (.arg m (.arg (.span x) .nil)))) .nil)))))) else l)
  | .call f@(.fn "fastp_run_open384") (.arg p (.arg m@(.narrow x _) (.arg t (.arg a (.arg b (.arg o .nil)))))) =>
    .call f (.arg p (.arg m (.arg t (.arg a (.arg b (.arg o (.arg (.call (.fn "fastp_before") (.arg (.get 0) (.arg m (.arg (.span x) .nil)))) .nil)))))))
  | .cast s t a => .cast s t (seventh at' a)
  | .seq a b => .seq (seventh at' a) (seventh at' b)
  | .ite c a b => .ite (seventh at' c) (seventh at' a) (seventh at' b)
  | .loop a b => .loop (seventh at' a) (seventh at' b)
  | .scope x n k b => .scope x n k (seventh at' b)
  | .set x a => .set x (seventh at' a)
  | .ret a => .ret (seventh at' a)
  | c => c
/-- What stands for a machine takes seven arguments, so that no other call reaches it. -/
def ahead (P : Program) : Program :=
  { P with funcs := P.funcs.map (fun f => (f.1, if f.1.startsWith "fastp_run_" then { f.2 with params := 7, vars := max 7 f.2.vars } else if P.funcs.any (·.1.startsWith "fastp_run_") then { f.2 with body := seventh 8 f.2.body } else f.2)) ++ [("fastp_curve_at", ⟨1, 1, .ret (.get 0)⟩)] }

/-- The runs that function a may ask for: on secrets only its own program, the run that reads the digest, and in ecdh those that make the comb of the point. -/
def allowed (D : Dump) (a i : Nat) : Bool :=
  match a with
  | 0 => i == 0 | 1 => (if D.has 3 then [16, 1] else [9, if D.method = 0 then 10 else 17, 1]).contains i | 2 => i == 2 || 100 ≤ i | 5 => i == 12
  | _ => 100 ≤ i || !(D.run i).secret

def givenOver (D : Dump) (a n : Nat) : List Given :=
  let t := tableWords D a
  ((List.range 8).flatMap fun h => Dump.bytesGiven (9 * h) h (if h = 2 then n else if h = 7 then 1 else D.form.size)) ++ (if t.1 = 0 then [] else D.tablesGiven 72 (D.comb 1)) ++
    Seam.publicGiven D (fun key => 72 + key * t.2.1) (if a = 3 then 1 else if a = 4 then 2 else 0)

/-- The function that follows that of a run has the status last. -/
def turned (id nIn k : Nat) : Isa.Fn := ⟨nIn, [.app id ((List.range nIn).map .n) k], (List.range' (nIn + 1) (k - 1)).map .n ++ [.n nIn]⟩

/-- Calls of these become calls of the runs (a search). -/
def turn (run : Nat → Option Nat) (g : Isa.Fn) : Isa.Fn := Id.run do
  let mut place : Array Nat := Array.range g.nIn
  let mut out := #[]
  for s in g.body do
    let i := place.size
    let move : Isa.Atom → Isa.Atom := fun | .n i => .n place[i]! | a => a
    match s with
    | .app f l k =>
      if f > 0 && (run (f - 1)).isSome then out := out.push (.app (f - 1) (l.map move) k); place := place ++ Array.range' (i + 1) (k - 1) ++ #[i]
      else out := out.push (.app f (l.map move) k); place := place ++ Array.range' i k
    | .op o a b c => out := out.push (.op o (move a) (move b) (move c)); place := place.push i
    | .cat l => out := out.push (.cat (l.map fun x => { x with src := move x.src })); place := place.push i
    | .sel x l => out := out.push (.sel (move x) (l.map move)); place := place.push i
    | .assert a => out := out.push (.assert (move a))
  return ⟨g.nIn, out.toList, g.outs.map fun | .n i => .n place[i]! | a => a⟩

/-- The word function of a path.  aids: the numbers of the functions that may be inlined to compare; seam: the first of those for table and pick. -/
def across (P : Program) (D : Dump) (T : Word.Table) (sums : List Sum) (z : Aids) (seam : Nat) (aids : Nat → Bool) (run : Nat → Option Nat) (a length : Nat) (π : List Bool) : Option Isa.Fn := do
  let n := min length D.form.size
  let u := entry D a length
  let g ← statusFirst π.length (← pathFn (pathEnv P rules (sums.filter fun v => a < 3 || v.name != "fastp_set_bytes") u π) u 1000000)
  let h := Seam.polish D seam run (fun key => 72 + key * (tableWords D a).2.1) (polish z (turn run ((sizes D a n).elim g (loads z · g))))
  let h ← Word.flatten .nil 0 h
  guard (Word.sameFn (Word.pickTable aids T 0) 4 g h)
  pure h

def acrossOk (P : Program) (D : Dump) (T : Word.Table) (sums : List Sum) (z : Aids) (seam : Nat) (aids : Nat → Bool) (run : Nat → Option Nat) (wide : Nat → Nat)
    (le : Nat → Nat → Bool) (means : Nat → List Lane) (a length : Nat) : Bool :=
  let n := min length D.form.size
  (Expect.paths (Expect.api unit D.consts a n)).all fun π => (across P D T sums z seam aids run a length π).any fun h =>
    h.body.all (fun | .app f _ k => k == wide f | _ => true) && D.pathOk a n (givenOver D a n) le means run π h

end NistP.Small.Text
