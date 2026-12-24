import Lang.PrintC
/-! Prints a C program that compares the semantics of C statements with a compiler: random entries with assignments, arrays, branches, loops, calls,
reveals and replies. Tame entries keep to what C defines, and the semantics has to give them a run without fault. The others take one kind of liberty.
Each entry has to show the events of the semantics, up to the fault if there is one. exprs.sh runs it with and without sanitizers. -/
open MlDsa MlDsa.Lang MlDsa.Lang.C

inductive Kind | tame | arithmetic | index | span | overlap | scope | loop | ret
  deriving DecidableEq, Inhabited
def kinds : Array (Kind × String) := #[(.tame, "tame"), (.arithmetic, "arithmetic"), (.index, "index"), (.span, "span"), (.overlap, "overlap"),
  (.scope, "scope"), (.loop, "loop"), (.ret, "return")]
/-- An array in reach. Arrays with the same root may share places. -/
structure A where
  (n : Nat) (w : W) (size : Option Nat) (root : Nat)
  deriving Inhabited
/-- vars: the declared variables; here: those of this block; fixed: counters. Variable x has the type types[(x + turn) % 5]. -/
structure Scope where
  (kind : Kind) (io top : Bool) (turn : Nat) (vars here fixed : List Nat) (arrs : List A)
structure G where
  (seed : Nat) (names : Nat := 0) (defs : Array String := #[])
abbrev M := StateM G
instance : Inhabited E := ⟨.lit 0⟩
instance : Inhabited S := ⟨.skip⟩
instance : Inhabited B := ⟨.add⟩
instance : Inhabited Ty := ⟨.u8⟩
instance : Inhabited Scope := ⟨⟨.tame, false, false, 0, [], [], [], []⟩⟩

def objects := 15
def edges : List Nat := [0, 1, 2, 3, 7, 8, 31, 32, 127, 128, 255, 256, 46341, 65535, 65536, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63, 2 ^ 64 - 1]
def types : List Ty := [.u8, .u16, .u32, .u64, .u128]
def draw (n : Nat) : M Nat := modifyGet fun g => let s := (g.seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64; (s / 2 ^ 33 % n, { g with seed := s })
def pick {α : Type} [Inhabited α] (l : List α) : M α := return l[← draw l.length]!
def chance (n : Nat) : M Bool := return (← draw n) == 0
def number : M Nat := modifyGet fun g => (g.names, { g with names := g.names + 1 })
/-- The liberty k is taken here. -/
def Scope.free (c : Scope) (k : Kind) (n := 4) : M Bool := return c.kind == k && (← chance n)
def Scope.ty (c : Scope) (x : Nat) : Ty := types[(x + c.turn) % 5]!
def Scope.var (c : Scope) (x : Nat) : E := .var s!"v{x}" (c.ty x) x
def Scope.obj (c : Scope) (x : Nat) (new : Bool) : Obj := ⟨s!"v{x}", c.ty x, x, new⟩
def Scope.inner (c : Scope) : Scope := { c with here := [] }
def Scope.add (c : Scope) (x : Nat) : Scope := { c with vars := x :: c.vars, here := x :: c.here, fixed := c.fixed.erase x }
def A.name (a : A) : String := s!"a{a.n}"
def A.len (a : A) : E := match a.size with | some n => .lit n | none => .len s!"a{a.n}_len" a.n
def below (e : E) (n : Nat) : E := .bin .mod e (.lit n)
def minus (n : Nat) : E := .bin .sub (.lit 0) (.lit n)

/-- An index into a, which is in range if a is not empty. -/
def index (c : Scope) (a : A) (e : E) (n : Nat) : M E := do
  if ← c.free .index n then pick [a.len, a.len, minus 1, .bin .mod e (.bin .add a.len (.lit 1)), .bin .add a.len (.lit 1)] else pure (.bin .mod e a.len)
def filled (a : A) : E := .bin .lt (.lit 0) a.len
/-- Without liberties the value is defined and not negative. -/
def expr (c : Scope) : Nat → M E
  | 0 => do
    match ← draw 8 with
    | 0 => if c.arrs.isEmpty then pure (.lit 5) else return (← pick c.arrs).len
    | 1 | 2 => .lit <$> pick edges
    | _ => if c.vars.isEmpty then .lit <$> pick edges else c.var <$> pick c.vars
  | n + 1 => do
    let (x, y, z) := (← expr c n, ← expr c n, ← expr c n)
    let t ← pick [Ty.u32, .u64, .u128]
    let raw ← c.free .arithmetic 3
    let wide := if raw then x else .cast t x
    match ← draw 16 with
    | 0 | 1 => pure x
    | 2 | 3 | 4 =>
      if c.arrs.isEmpty then return x
      let a ← pick c.arrs
      let g := E.get a.name (.of a.w) a.n (← index c a x 12)
      pure (if a.size.isSome then g else .cond (filled a) g y)
    | 5 => pure (.tab "t" .u32 #[5, 2 ^ 31, 2 ^ 32 - 1] (below x (if ← c.free .index 6 then 4 else 3)))
    | 6 => return .cast (← pick (if raw then .int :: types else types)) x
    | 7 => pure (.not wide)
    | 8 => pure (.cond x y z)
    | 9 => return .bin (← pick [.lt, .le, .eq, .ne, .land, .lor]) x y
    | 10 => return .bin (← pick [.div, .mod]) wide (if raw then y else .bin .or y (.lit 1))
    | 11 => return .bin (← pick [.shl, .shr]) wide (below y (if raw then 40 else t.bits))
    | _ => return .bin (← pick [.mul, .add, .sub, .and, .xor, .or]) wide y
def value (c : Scope) : M E := do expr c (← draw 3)
/-- Operator and right side for a place of type t. -/
def right (c : Scope) (t : Ty) : M (Option B × E) := do
  let e ← value c
  if ← chance 2 then return (none, e)
  let o ← pick [B.mul, .div, .mod, .add, .sub, .shl, .shr, .and, .xor, .or]
  if ← c.free .arithmetic 2 then return (o, e)
  pure (o, match o with
    | .div | .mod => .bin .or e (.lit 1) | .shl | .shr => below e t.bits
    | .mul => .cast .u32 e | .add | .sub => if t.bits ≤ 16 then below e 70000 else e | _ => e)
/-- A part of a, with its length if that is fixed. -/
def part (c : Scope) (a : A) : M (Span × Option Nat) := do
  let (e, f) := (← value c, ← value c)
  if ← c.free .span 3 then
    let n ← draw 8
    return (⟨a.name, a.n, ← pick [below e 3, minus 1, a.len, .lit 0], ← pick [.lit n, a.len, minus 1, below f 8], true⟩, none)
  match a.size with
  | some n =>
    let o ← draw (n + 1)
    let l ← draw (n - o + 1)
    let off := if ← chance 2 then .lit o else below e (o + 1)
    if l > 0 && (← chance 2) then pure (⟨a.name, a.n, off, .lit l, false⟩, l)
    else pure (⟨a.name, a.n, off, if ← chance 2 then .lit l else below f (l + 1), true⟩, none)
  | none =>
    let off := E.bin .mod e (.bin .add a.len (.lit 1))
    let rest := E.bin .sub a.len off
    pure (⟨a.name, a.n, off, if ← chance 2 then rest else .bin .mod f (.bin .add rest (.lit 1)), true⟩, none)
/-- A variable to assign to, or to declare, with the scope for the right side and the scope after it. -/
def target (c : Scope) : M (Option (Obj × Scope × Scope)) := do
  let old := if ← c.free .loop 3 then c.fixed else c.vars.filter (!c.fixed.contains ·)
  let outer := if ← c.free .scope 2 then old.filter (!c.here.contains ·) else []
  let new := if outer.isEmpty then (List.range objects).filter (!c.vars.contains ·) else outer
  if !new.isEmpty && (old.isEmpty || (← chance 2)) then
    let x ← pick new
    let hidden := { c with vars := c.vars.filter (· != x) }
    pure (some (c.obj x true, if ← c.free .scope 12 then { c with vars := [x] } else hidden, c.add x))
  else if old.isEmpty then pure none else return some (c.obj (← pick old) false, c, c)
def locals (first n : Nat) : M (List A) := (List.range n).mapM fun k => return ⟨first + k, ← pick [.u8, .u8, .u16, .u32, .u64], some (1 + (← draw 7)), ← number⟩
def A.arr (a : A) : Arr := ⟨a.name, a.w, .pub, a.size, false⟩
def shown (y : Span) : Span := { y with shown := true }
/-- Reveals all variables and entries. -/
def dump (c : Scope) : S :=
  let y : Obj := ⟨"y", .u64, objects, true⟩
  let one (e : E) := S.ite (.lit 1) (.reveal y e) .skip
  let entries (a : A) := S.for "i" (objects + 1) (.lit 0) a.len none (.reveal y (.get a.name (.of a.w) a.n (.var "i" .u64 (objects + 1))))
  let halves (x) := [one (c.var x), one (.bin .shr (.cast .u128 (c.var x)) (.lit 64))]
  (c.vars.eraseDups.flatMap halves ++ c.arrs.map entries).foldr .seq .skip

mutual
partial def block (c : Scope) (depth n : Nat) : M (S × Scope) := do
  if n = 0 then return (.skip, c)
  let (a, c) ← stmt c depth
  let (b, c) ← block c depth (n - 1)
  pure (if n = 1 then a else .seq a b, c)
partial def nested (c : Scope) (depth : Nat) : M S := return (← block c.inner (depth - 1) (← draw 4)).1
partial def stmt (c : Scope) (depth : Nat) : M (S × Scope) := do
  let bytes := c.arrs.filter (·.w == .u8)
  let often := match c.kind with | .span | .overlap => [8, 16] | .index => [4] | .loop => [13] | .scope => [0, 10] | .ret => [9, 16] | _ => [0]
  let k ← if ← chance 3 then pick often else draw 18
  match if depth = 0 then k % 10 else k with
  | 0 | 1 | 2 | 3 =>
    let some (x, r, c') ← target c | pure (.skip, c)
    let (o, e) ← right r x.t
    pure (.set x (if x.new then none else o) e, c')
  | 4 | 5 | 6 =>
    if c.arrs.isEmpty then return (.skip, c)
    let a ← pick c.arrs
    let (o, e) ← right c (.of a.w)
    let s := S.put a.name (.of a.w) a.n (← index c a (← value c) 5) o e
    pure (if a.size.isSome then s else .ite (filled a) s .skip, c)
  | 7 =>
    if !c.io then return (.skip, c)
    let some (x, r, c') ← target c | pure (.skip, c)
    pure (.reveal x (← value r), c')
  | 8 =>
    if !c.io || bytes.isEmpty then return (.skip, c)
    let a ← pick bytes
    let b ← if ← c.free .overlap 2 then pure a else pick bytes
    if ← chance 3 then return (.reply (shown (← part c a).1) (shown (← part c b).1), c)
    if a.root == b.root && c.kind != .overlap then return (.skip, c)
    let (y, z) := ((← part c a).1, shown (← part c b).1)
    let fits := E.bin .le z.len (.bin .sub (.cast .u64 a.len) y.off)
    pure (if ← c.free .span 2 then .reveals y z else .ite fits (.reveals y z) .skip, c)
  | 9 => if (c.top && (← chance 4)) || (← c.free .ret 2) then return (.ite (below (← value c) 2) .ret .skip, c) else pure (.skip, c)
  | 10 | 11 | 12 =>
    let e ← value c
    return (.ite (if ← chance 3 then e else below e 2) (← nested c depth) (← if ← chance 3 then (·.1) <$> stmt c.inner (depth - 1) else nested c depth), c)
  | 13 | 14 | 15 =>
    let again ← c.free .scope 8
    let free := (List.range objects).filter fun x => c.ty x == .u64 && (again || !c.vars.contains x)
    if free.isEmpty then return (.skip, c)
    let i ← pick free
    let d := { c with vars := i :: c.vars, here := [], fixed := i :: c.fixed }
    let lo ← value (if ← c.free .scope 30 then { d with vars := [i] } else { c with vars := c.vars.filter (· != i) })
    let hi ← value d
    let last := s!"end{← number}"
    let last := if ← chance 2 then some last else none
    let (lo, hi) ← if ← c.free .loop 2 then pick [(.lit (2 ^ 64 - 2), .bin .shl (.cast .u128 (.lit 1)) (.lit 64)), (.lit (2 ^ 64 - 3), minus 1),
        (minus 2, .bin .sub (below hi 2) (.lit 1)), (.lit 0, .bin .add (.bin .shl (.cast .u128 (.lit 1)) (.lit 64)) (.lit 2))]
      else if ← chance 8 then pure (.bin .sub (.lit (2 ^ 64 - 1)) (below lo 3), .lit (2 ^ 64 - 1)) else pure (below lo 3, below hi 5)
    pure (.for s!"v{i}" i lo hi last (← nested d depth), c)
  | _ =>
    let name := s!"f{← number}"
    let k ← draw 4
    let srcs ← if c.arrs.isEmpty then pure [] else (List.range (← draw 4)).mapM fun _ => pick c.arrs
    let srcs := if ← chance 3 then srcs.map fun _ => srcs[0]! else srcs
    let parts ← srcs.mapM (part c)
    let only ← srcs.mapM fun a => return (← chance 2) && (c.kind == .overlap || (srcs.filter (·.root == a.root)).length == 1)
    let ps : List A := (srcs.zip parts).zipIdx.map fun ((a, _, n), j) => ⟨j, a.w, n, a.root⟩
    let ls ← locals ps.length (← draw 3)
    let result := c.kind != .ret && !(← chance 3)
    let g : Scope := ⟨c.kind, c.io && (← chance 2), false, ← draw 5, .range k, .range k, [], ps ++ ls⟩
    let (body, g') ← block g (depth - 1) (1 + (← draw 4))
    let body := if g.io && (← chance 3) then .seq body (dump g') else body
    let res ← if result then (do pure (some (← pick types, ← value g'))) else pure none
    let heads := (if g.io then ["const mldsa_io *io"] else []) ++ (List.range k).map (fun x => (g.obj x true).text) ++ (ps.zip only).map fun (a, o) =>
      let r := if o then "restrict " else ""
      match a.size with | some n => s!"{ty a.w} {a.name}[{r}{n}]" | none => s!"{ty a.w} *{r}{a.name}, uint64_t {a.name}_len"
    let text := [s!"static {res.elim "void" (·.1.text)} {name}({if heads.isEmpty then "void" else commas heads}) \{"] ++
      ls.map (fun a => s!"  {dim a.arr} = \{0};") ++ body.lines "  " ++ res.elim [] (fun r => [s!"  return {r.2.text};"]) ++ ["}"]
    modify fun s => { s with defs := s.defs.push ("\n".intercalate text) }
    let call (r : Scope) (x : Option Obj) : M S := do
      let args ← (List.range k).mapM fun _ => value r
      pure (.call ⟨name, g.io, (List.range k).map g.ty, only, objects + 2, ls.map (·.arr)⟩ body res x args (parts.map (·.1)))
    match ← target c with
    | some (x, r, c') =>
      if result && !(← chance 4) then return (← call r x, c') else return (← call c none, c)
    | none => return (← call c none, c)
end

/-- The events as words, without what is shown, up to the fault. A byte array has at most 7 entries, so 8 revealed bytes are one word. -/
def words : Events → List Nat
  | .reveal l :: r => 1 :: l.length :: l ++ words r
  | .reply a b :: r => 2 :: a.length :: a ++ b.length :: b ++ words r
  | .fault :: _ | [] => []
  | _ :: r => words r
def braces (l : List Nat) : String := s!"\{{commas ((l ++ [0]).map (s!"{·}u"))}}"
/-- The run stays below n events. -/
def short (n : Nat) (c : S) (ls : List Arr) (ins : List Bytes) : Bool :=
  let emit (_ : Ev) : StateT Nat Option Unit := fun k => if k < n then some ((), k + 1) else none
  ((c.exec (fun _ => pure fun _ => 0) emit true (ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length ls)
    ⟨.replicate (objects + 2) junk, (ins.map (·.toArray) ++ ls.map fun l => zeros (l.size.getD 0)).toArray⟩).run 0).isSome

def entry (n : Nat) : M (String × String) := do
  let k := [0, 0, 0, 1, 2, 3, 4, 5, 5, 6, 7][n % 11]!
  let ins ← [0, 1].mapM fun _ => do (List.range (← draw 8)).mapM fun _ => do if ← chance 2 then draw 256 else pick [0, 1, 127, 128, 255]
  let ls ← locals 2 3
  let c : Scope := ⟨kinds[k]!.1, true, true, ← draw 5, [], [], [], [⟨0, .u8, none, ← number⟩, ⟨1, .u8, none, ← number⟩] ++ ls⟩
  let (body, c) ← block c 3 (2 + (← draw 6))
  let body := S.seq body (dump c)
  let ls := ls.map (·.arr)
  let ends := short 1500 body ls ins
  let events := if ends then body.timed (objects + 2) ls (fun _ _ => 0) ins else []
  let w := words events
  let text := [s!"static void e{n}(const mldsa_io *io, uint8_t *a0, uint64_t a0_len, uint8_t *a1, uint64_t a1_len) \{"] ++
    ls.map (fun a => s!"  {dim a} = \{0};") ++ body.lines "  " ++ ["}"]
  let verdict := if !ends then 2 else if events.any (· matches .fault) then 1 else 0
  pure ("\n".intercalate text, s!"  \{e{n}, {k}, {verdict}, {w.length}, (const uint64_t[]){braces w}, " ++
    commas (ins.map fun b => s!"{b.length}, (const uint8_t[]){braces b}") ++ "},")

def runner : String := "static struct { uint64_t at; int wrong; } *seen;
static const row *now;
/* A second for the events, then 20 ms for a run that goes on after the fault. */
static void timer(void) { struct itimerval t = {{0, 0}, {!now->verdict || seen->at < now->n, 20000}}; setitimer(ITIMER_VIRTUAL, &t, 0); }
static void word(uint64_t w) { if (seen->at < now->n ? now->words[seen->at] != w : now->verdict == 0) seen->wrong = 1; if (++seen->at == now->n) timer(); }
static void bytes(const uint8_t *p, uint64_t n) { word(n); for (uint64_t i = 0; i < n; i++) word(p[i]); }
static void on_reveal(void *ctx, uint8_t *p, uint64_t n) {
  uint64_t x = 0;
  word(1);
  if (n != 8) { bytes(p, n); return; }
  for (int i = 0; i < 8; i++) x |= (uint64_t)p[i] << (8 * i);
  word(1); word(x);
}
static void on_reply(void *ctx, const uint8_t *p, uint64_t n, const uint8_t *q, uint64_t k) { word(2); bytes(p, n); bytes(q, k); }
static uint8_t *copy(const uint8_t *p, uint64_t n) { return memcpy(malloc(n), p, n); }
const char *__asan_default_options(void) { return \"detect_leaks=0:symbolize=0:handle_segv=0\"; }
int main(void) {
  int bad = 0, all[8] = {0}, run[8] = {0}, refused[8] = {0}, stopped[8] = {0};
  const mldsa_io io = {0, on_reveal, on_reply};
  seen = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  for (now = rows; now < rows + sizeof rows / sizeof *rows; now++) {
    int k = now->kind, status, wrong = k == 0 && now->verdict != 0;
    all[k]++; run[k] += now->verdict == 0; refused[k] += now->verdict == 1;
    if (now->verdict == 0 || (CHECKED && now->verdict == 1)) {
      seen->at = seen->wrong = 0;
      if (!fork()) {
        if (now->verdict) close(2);
        timer();
        now->entry(&io, copy(now->a0, now->n0), now->n0, copy(now->a1, now->n1), now->n1);
        _exit(0);
      }
      wait(&status);
      stopped[k] += now->verdict && status && !(WIFSIGNALED(status) && WTERMSIG(status) == SIGVTALRM);
      wrong |= seen->wrong || seen->at < now->n || (status && !now->verdict);
    }
    if (wrong) bad = printf(\"e%d (%s)\\n\", (int)(now - rows), names[k]);
  }
  for (int k = 0; CHECKED && k < 8; k++) printf(\"%s: %d of %d entries run, %d fault, %d of these trap\\n\", names[k], run[k], all[k], refused[k], stopped[k]);
  puts(bad ? \"statements: FAILED\" : \"statements: PASSED\");
  return bad != 0;
}"

def main : IO Unit := do
  let (es, g) := Id.run (((List.range 440).mapM entry).run ⟨1, 0, #[]⟩)
  IO.println (prelude.replace "#include \"mldsa.h\"" "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>
#include <sys/mman.h>\n#include <sys/time.h>\n#include <sys/wait.h>\n#include <unistd.h>\ntypedef unsigned __int128 mldsa_u128;
typedef struct { void *ctx; void (*reveal)(void *, uint8_t *, uint64_t); void (*reply)(void *, const uint8_t *, uint64_t, const uint8_t *, uint64_t); } mldsa_io;")
  IO.println "static const uint32_t t[3] = {5, 0x80000000u, 0xffffffffu};"
  for d in g.defs.toList ++ es.map (·.1) do IO.println d
  IO.println s!"static const char *const names[] = \{{commas (kinds.toList.map fun k => s!"\"{k.2}\"")}};
typedef struct \{ void (*entry)(const mldsa_io *, uint8_t *, uint64_t, uint8_t *, uint64_t); int kind, verdict; uint64_t n; const uint64_t *words;
  uint64_t n0; const uint8_t *a0; uint64_t n1; const uint8_t *a1; } row;
static const row rows[] = \{\n{"\n".intercalate (es.map (·.2))}\n};\n{runner}"
