import Lang.CToStmt
/-! Printer to C99. Premise on the target: int has 32 bits (asserted in the text). Bodies are printed from the trees of Lang/CToStmt. -/
namespace Threshold.Lang.C

def ty (w : W) : String := (Ty.of w).text
def hasLoop : Stmt → Bool
  | .seq a b | .ite _ a b => hasLoop a || hasLoop b
  | .for .. | .xof .. => true
  | .call _ b .. => hasLoop b
  | _ => false
def localBytes (h : Head) : Nat := (h.locals.map fun a => a.size.getD 0 * a.w.bits / 8).sum
/-- Bytes of local arrays, and 16 for each variable, along the deepest chain of calls. -/
def depth : Stmt → Nat
  | .seq a b | .ite _ a b => max (depth a) (depth b)
  | .for _ _ _ b => depth b
  | .call g b .. => localBytes g + 16 * g.vars.length + depth b
  | _ => 0
/-- The stack that is overwritten after an entry. -/
def burnt (p : Proc) : Nat := 16 * p.head.vars.length + depth p.body + 8192
def params (p : Proc) (entry : Bool) : String :=
  let h := p.head
  -- no restrict where the calling program is called, since it may reach the arrays by pointers of its own
  let only (a : Arr) := if a.out && !entry && !usesIo p.body then "restrict " else ""
  let arr (a : Arr) : String := (if a.out then "" else "const ") ++ match a.size with
    | some (n + 1) => s!"{ty a.w} {name a.name}[{only a}{n + 1}]"
    | some 0 => s!"{ty a.w} *{name a.name}"
    | none => s!"{ty a.w} *{only a}{name a.name}, uint64_t {a.name}_len"
  let ps := (if entry then ["const prog_io *io", "prog_work *work"] else if usesIo p.body then ["const prog_io *io"] else []) ++
    (h.vars.take h.nargs).map (fun v => s!"{ty v.w} {name v.name}") ++ h.params.map arr
  if ps.isEmpty then "void" else ", ".intercalate ps
def dim (a : Arr) : String := s!"{ty a.w} {name a.name}[{max 1 (a.size.getD 0)}]"

def proc (p : Proc) : String :=
  let h := p.head
  let res := result h p.res
  let r := res.elim "void" (·.1.text)
  let kind := if localBytes h ≥ 1024 then "PROG_APART " else if hasLoop p.body then "" else "inline "
  "\n".intercalate ([s!"static {kind}{r} {global h.name}({params p false}) \{"] ++ h.locals.map (fun a => s!"  {dim a} = \{0};") ++
    (toS h (List.range h.nargs) p.body).1.lines "  " ++ res.elim [] (fun r => [s!"  return {r.2.text};"]) ++ ["}", ""])

/-- The local arrays of an entry lie in the workspace. It is zeroed before and after, the stack that was used is overwritten, and so are
the written arguments: only what was committed outlasts a call, and what is left in pub is no valid store. -/
def entry (p : Proc) : String :=
  let h := p.head
  let n := name h.name
  let args := "io" :: "work" :: h.params.map fun a => if a.size.isSome then name a.name else s!"{name a.name}, {a.name}_len"
  "\n".intercalate ([s!"static PROG_APART void prog_{h.name}_body({params p true}) \{", "  (void)io; (void)work;"] ++
    h.locals.map (fun a => s!"  {ty a.w} *const {name a.name} = work->{n}.{name a.name};") ++ (toS h [] p.body).1.lines "  " ++
    ["}", s!"void prog_{h.name}({params p true}) \{", s!"  wipe(&work->{n}, sizeof work->{n});",
     s!"  prog_{h.name}_body({", ".intercalate args});", s!"  wipe(&work->{n}, sizeof work->{n});",
     s!"  burn({burnt p});"] ++
    (h.params.zipIdx.filter (·.1.out)).map (fun (a, j) => s!"  wipe({name a.name}, {(lenOf h j).text});") ++
    [s!"  if ({(lenOf h 0).text} != 0) {name (h.arr 0).name}[0] = 255;", "}", ""])

def table (T : Table) : String :=
  let per := if T.w == .u64 then 4 else 12
  let rows := (List.range ((T.data.size + per - 1) / per)).map fun r =>
    "  " ++ ", ".intercalate ((T.data.extract (per * r) (per * r + per)).toList.map fun n => (E.lit n).text)
  s!"static const {ty T.w} {global T.name}[{max 1 T.data.size}] = \{\n{if rows.isEmpty then "  0" else ",\n".intercalate rows}\n};\n"

def helpers (l : List Fn) : String := String.join (l.map (·.text ++ "\n"))
def prelude : String := "#include \"prog.h\"
#include <limits.h>
#if !defined(__x86_64__) && !defined(__aarch64__) && !defined(PROG_ANY_TARGET)
#error \"On other targets compilers were seen to branch on secrets. Define PROG_ANY_TARGET to build all the same.\"
#endif
#if defined(__GNUC__)
#pragma GCC diagnostic ignored \"-Wunused-function\"
#pragma GCC diagnostic ignored \"-Wunused-parameter\"
#endif
typedef char prog_int_has_32_bits[INT_MAX == 2147483647 ? 1 : -1];

/* Value barriers: the compiler learns nothing of the value that passes. They are a best effort; timing is tested on each binary. */
#if defined(__GNUC__)
static inline uint32_t hide32(uint32_t x) { __asm__(\"\" : \"+r\"(x)); return x; }
static inline uint64_t hide64(uint64_t x) { __asm__(\"\" : \"+r\"(x)); return x; }
static inline void wipe(void *p, uint64_t n) { __builtin_memset(p, 0, n); __asm__ __volatile__(\"\" : : \"r\"(p) : \"memory\"); }
static inline void settle(const void *p, const void *q) { __asm__ __volatile__(\"\" : : \"r\"(p), \"r\"(q) : \"memory\"); }
#define PROG_APART __attribute__((noinline))
#else
static inline void settle(const void *p, const void *q) { (void)p; (void)q; }
#define PROG_APART
static inline uint32_t hide32(uint32_t x) { volatile uint32_t y = x; return y; }
static inline uint64_t hide64(uint64_t x) { volatile uint64_t y = x; return y; }
static inline void wipe(void *p, uint64_t n) { volatile uint8_t *q = p; for (uint64_t i = 0; i < n; i++) q[i] = 0; }
#endif
static PROG_APART void burn(uint64_t n) { uint8_t stack[n]; wipe(stack, n); }
" ++ helpers [ctLt32, ctEq32, ctLt64, ctEq64, ctLe32, ctNe32, ctLe64, ctNe64] ++ "/* a if c = 1, b if c = 0 */
" ++ helpers [ctSel32, ctSel64, mulhi .u8, mulhi .u16, mulhi .u32] ++ "#if defined(__SIZEOF_INT128__) && !defined(PROG_NO_INT128)
__extension__ typedef unsigned __int128 prog_u128;
" ++ helpers [mulhi .u64] ++ "#else
" ++ helpers [mulhiMid, mulhiLong] ++ "#endif
" ++ helpers [rotl .u8, rotl .u16, rotl .u32, rotl .u64] ++ "
static inline void patch(uint8_t *restrict dst, const uint8_t *src, uint64_t n) { for (uint64_t i = 0; i < n; i++) dst[i] = src[i]; }
static inline void reveal(const prog_io *io, uint8_t *dst, const uint8_t *src, uint64_t n) {
  patch(dst, src, n);
  io->reveal(io->ctx, dst, n);
}
static inline int commit(const prog_io *io, uint8_t *pub, uint64_t pub_len, const uint8_t *sec, uint64_t sec_len) {
  settle(pub, sec);
  return io->commit(io->ctx, pub, pub_len, sec, sec_len);
}
static inline void reveal32(const prog_io *io, uint32_t *restrict dst, const uint32_t *src, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) dst[i] = src[i];
  io->reveal32(io->ctx, dst, n);
}
static inline uint64_t reveal64(const prog_io *io, uint64_t x) {
  uint8_t b[8];
  for (int i = 0; i < 8; i++) b[i] = (uint8_t)(x >> (8 * i));
  io->reveal(io->ctx, b, 8);
  x = 0;
  for (int i = 0; i < 8; i++) x |= (uint64_t)b[i] << (8 * i);
  return x;
}
"

def header (P : Program) : String := "#ifndef PROG_H
#define PROG_H
#include <stdint.h>

/* Filled by the caller. The arrays passed to an entry are disjoint, and no pointer is null.
   An entry zeroes pub and sec when it ends: the store is what the last commit was given.
   The callbacks read only their arguments, change nothing in them (tests alone write through the pointers) and call no entry. */
typedef struct prog_io {
  void *ctx;
  /* returns 1 when the store is durable; on 0 the entry ends at once */
  int (*commit)(void *ctx, uint8_t *pub, uint64_t pub_len, const uint8_t *sec, uint64_t sec_len);
  /* these bytes turn public; the caller does nothing */
  void (*reveal)(void *ctx, uint8_t *p, uint64_t len);
  void (*reply)(void *ctx, const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
  void (*reveal32)(void *ctx, uint32_t *p, uint64_t words);
} prog_io;

/* Only for programs that are not linked with their own Keccak: out gets the first len bytes of the output on the joined parts. */
enum { PROG_SHAKE256, PROG_SHAKE128, PROG_CSHAKE };
void prog_xof(int dom, uint8_t *out, uint64_t len, uint64_t parts, const uint8_t *const *in, const uint64_t *in_len);

/* The local arrays of the entries. Owned by the caller, any content, for one call at a time. */
typedef union prog_work {
  uint64_t align_;
" ++ String.join (P.entries.map fun p => s!"  struct \{ uint8_t none_;{String.join (p.head.locals.map (s!" {dim ·};"))} } {name p.head.name};\n") ++
  "} prog_work;\n#define PROG_WORK_BYTES sizeof(prog_work)\n" ++
  s!"/* The stack that a call needs, without the callbacks. */\n#define PROG_STACK_BYTES {(P.entries.map burnt).foldl max 0 + 1024}\n\n" ++
  String.join (P.entries.map fun p => s!"void prog_{p.head.name}({params p true});\n") ++ "#endif\n"

def source (P : Program) : String :=
  "\n".intercalate ([prelude] ++ P.tables.map table ++ P.procs.map proc ++ P.entries.map entry)

/-- For test drivers: every procedure and entry behind one signature. -/
def dispatch (P : Program) : String :=
  let one (p : Proc) (entry : Bool) : String × String :=
    let h := p.head
    let as := (if entry then ["io", "work"] else if usesIo p.body then ["io"] else []) ++ (List.range h.nargs).map (fun i => s!"({ty (h.var i).w})v[{i}]") ++
      (List.range h.params.length).map fun j => if (h.arr j).size.isSome then s!"a[{j}]" else s!"a[{j}], n[{j}]"
    let c := s!"{if entry then "prog_" ++ h.name else global h.name}({", ".intercalate as})"
    let ps := h.params.map fun a => s!"\{{a.w.bits / 8}, {if a.out then 1 else 0}, {match a.size with | some n => toString n | none => "-1"}}"
    (s!"static uint64_t prog_call_{h.name}(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n) \{\n  (void)io; (void)work; (void)v; (void)a; (void)n;\n  " ++
      (if entry || p.res == .lit 0 then s!"{c};\n  return 0;\n}\n" else s!"return {c};\n}\n"),
     s!"  \{\"{h.name}\", {if entry then 1 else 0}, {h.nargs}, {h.params.length}, \{{", ".intercalate (ps ++ ["{0, 0, 0}"])}}, prog_call_{h.name}},\n")
  let all := P.procs.map (one · false) ++ P.entries.map (one · true)
  "#include \"prog.c\"\n/* v: scalars; a: arrays; n: their lengths in words. Each array: bytes a word, written or not, size (-1: any). */
typedef struct { const char *name; int entry, nargs, narrs; struct { int bytes, out; long size; } arr[33];
  uint64_t (*call)(const prog_io *io, prog_work *work, const uint64_t *v, void *const *a, const uint64_t *n); } prog_proc;\n" ++
  String.join (all.map (·.1)) ++ "const prog_proc prog_procs[] = {\n" ++ String.join (all.map (·.2)) ++ "  {0, 0, 0, 0, {{0, 0, 0}}, 0}\n};\n"

def manifest (P : Program) : String :=
  let lab : Lab → String | .pub => "pub" | .sec => "sec" | .any => "any"
  let arr (a : Arr) := s!"\{\"name\": \"{a.name}\", \"bits\": {a.w.bits}, \"size\": {match a.size with | some n => toString n | none => "null"}, \"written\": {a.out}, \"label\": \"{lab a.lab}\"}"
  let one (p : Proc) := s!"    \{\"name\": \"{p.head.name}\", \"scalars\": {(p.head.vars.take p.head.nargs).map (·.w.bits)}, \"arrays\": [{", ".intercalate (p.head.params.map arr)}], \"local_bytes\": {localBytes p.head}, \"callee_bytes\": {depth p.body}}"
  s!"\{\n  \"entries\": [\n{",\n".intercalate (P.entries.map one)}\n  ],\n  \"procs\": [\n{",\n".intercalate (P.procs.map one)}\n  ]\n}\n"

end Threshold.Lang.C
