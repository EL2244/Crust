import Lang.CToStmt
/-! Printer to C99. Premise on the target: int has 32 bits (asserted in the text). Bodies are printed from the trees of Lang/CToStmt. -/
namespace MlDsa.Lang.C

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
  -- no restrict where the shell is called, since it may reach the arrays by pointers of its own
  let only (a : Arr) := if a.out && !entry && !usesIo p.body then "restrict " else ""
  let arr (a : Arr) : String := (if a.out then "" else "const ") ++ match a.size with
    | some (n + 1) => s!"{ty a.w} {name a.name}[{only a}{n + 1}]"
    | some 0 => s!"{ty a.w} *{name a.name}"
    | none => s!"{ty a.w} *{only a}{name a.name}, uint64_t {a.name}_len"
  let ps := (if entry then ["const mldsa_io *io", "mldsa_work *work"] else if usesIo p.body then ["const mldsa_io *io"] else []) ++
    (h.vars.take h.nargs).map (fun v => s!"{ty v.w} {name v.name}") ++ h.params.map arr
  if ps.isEmpty then "void" else ", ".intercalate ps
def dim (a : Arr) : String := s!"{ty a.w} {name a.name}[{max 1 (a.size.getD 0)}]"

def proc (p : Proc) : String :=
  let h := p.head
  let res := result h p.res
  let r := res.elim "void" (·.1.text)
  let kind := if localBytes h ≥ 1024 then "MLDSA_APART " else if hasLoop p.body then "" else "inline "
  "\n".intercalate ([s!"static {kind}{r} {global h.name}({params p false}) \{"] ++ h.locals.map (fun a => s!"  {dim a} = \{0};") ++
    (toS h (List.range h.nargs) p.body).1.lines "  " ++ res.elim [] (fun r => [s!"  return {r.2.text};"]) ++ ["}", ""])

/-- The local arrays of an entry lie in the workspace. It is zeroed before and after, and the stack that was used is overwritten. -/
def entry (p : Proc) : String :=
  let h := p.head
  let n := name h.name
  let args := "io" :: "work" :: h.params.map fun a => if a.size.isSome then name a.name else s!"{name a.name}, {a.name}_len"
  "\n".intercalate ([s!"static MLDSA_APART void mldsa_{h.name}_body({params p true}) \{", "  (void)io; (void)work;"] ++
    h.locals.map (fun a => s!"  {ty a.w} *const {name a.name} = work->{n}.{name a.name};") ++ (toS h [] p.body).1.lines "  " ++
    ["}", s!"void mldsa_{h.name}({params p true}) \{", s!"  wipe(&work->{n}, sizeof work->{n});",
     s!"  mldsa_{h.name}_body({", ".intercalate args});", s!"  wipe(&work->{n}, sizeof work->{n});",
     s!"  burn({burnt p});", "}", ""])

def table (T : Table) : String :=
  let per := if T.w == .u64 then 4 else 12
  let rows := (List.range ((T.data.size + per - 1) / per)).map fun r =>
    "  " ++ ", ".intercalate ((T.data.extract (per * r) (per * r + per)).toList.map fun n => (E.lit n).text)
  s!"static const {ty T.w} {global T.name}[{max 1 T.data.size}] = \{\n{if rows.isEmpty then "  0" else ",\n".intercalate rows}\n};\n"

/-- The helpers that the text calls. -/
def helpers (text : String) : String :=
  let has (t x : String) := (t.splitOn x).length > 1
  let t := fns.foldr (fun f t => if has (t ++ text) (f.name ++ "(") then f.text ++ "\n" ++ t else t) ""
  (if has t "mldsa_u128" then "__extension__ typedef unsigned __int128 mldsa_u128;\n" else "") ++ t
def prelude : String := "#include \"mldsa.h\"
#include <limits.h>
#if !defined(__x86_64__) && !defined(__aarch64__) && !defined(MLDSA_ANY_TARGET)
#error \"On other targets compilers were seen to branch on secrets. Define MLDSA_ANY_TARGET to build all the same.\"
#endif
#if defined(__GNUC__)
#pragma GCC diagnostic ignored \"-Wunused-function\"
#pragma GCC diagnostic ignored \"-Wunused-parameter\"
#endif
typedef char mldsa_int_has_32_bits[INT_MAX == 2147483647 ? 1 : -1];

/* Value barriers: the compiler learns nothing of the value that passes. They are a best effort; timing is tested on each binary. */
#if defined(__GNUC__)
static inline uint32_t hide32(uint32_t x) { __asm__(\"\" : \"+r\"(x)); return x; }
static inline uint64_t hide64(uint64_t x) { __asm__(\"\" : \"+r\"(x)); return x; }
static inline void wipe(void *p, uint64_t n) { __builtin_memset(p, 0, n); __asm__ __volatile__(\"\" : : \"r\"(p) : \"memory\"); }
#define MLDSA_APART __attribute__((noinline))
#else
#define MLDSA_APART
static inline uint32_t hide32(uint32_t x) { volatile uint32_t y = x; return y; }
static inline uint64_t hide64(uint64_t x) { volatile uint64_t y = x; return y; }
static inline void wipe(void *p, uint64_t n) { volatile uint8_t *q = p; for (uint64_t i = 0; i < n; i++) q[i] = 0; }
#endif
static MLDSA_APART void burn(uint64_t n) { uint8_t stack[n]; wipe(stack, n); }
static inline void patch(uint8_t *restrict dst, const uint8_t *src, uint64_t n) { for (uint64_t i = 0; i < n; i++) dst[i] = src[i]; }
static inline void reveal(const mldsa_io *io, uint8_t *dst, const uint8_t *src, uint64_t n) {
  patch(dst, src, n);
  io->reveal(io->ctx, dst, n);
}
static inline uint64_t reveal64(const mldsa_io *io, uint64_t x) {
  uint8_t b[8];
  for (int i = 0; i < 8; i++) b[i] = (uint8_t)(x >> (8 * i));
  io->reveal(io->ctx, b, 8);
  x = 0;
  for (int i = 0; i < 8; i++) x |= (uint64_t)b[i] << (8 * i);
  return x;
}
"

def header (P : Program) : String := "#ifndef MLDSA_H
#define MLDSA_H
#include <stdint.h>

/* Filled by the shell. The arrays passed to an entry are disjoint, and no pointer is null.
   The callbacks read only their arguments, change nothing in them (tests alone write through the pointers) and call no entry. */
typedef struct mldsa_io {
  void *ctx;
  /* these bytes turn public; the shell does nothing */
  void (*reveal)(void *ctx, uint8_t *p, uint64_t len);
  void (*reply)(void *ctx, const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
} mldsa_io;

/* The local arrays of the entries. Owned by the caller, any content, for one call at a time. */
typedef union mldsa_work {
  uint64_t align_;
" ++ String.join (P.entries.map fun p => s!"  struct \{ uint8_t none_;{String.join (p.head.locals.map (s!" {dim ·};"))} } {name p.head.name};\n") ++
  "} mldsa_work;\n#define MLDSA_WORK_BYTES sizeof(mldsa_work)\n" ++
  s!"/* The stack that a call needs, without the callbacks. */\n#define MLDSA_STACK_BYTES {(P.entries.map burnt).foldl max 0 + 1024}\n\n" ++
  String.join (P.entries.map fun p => s!"void mldsa_{p.head.name}({params p true});\n") ++ "#endif\n"

def source (P : Program) : String :=
  let text := "\n".intercalate (P.tables.map table ++ P.procs.map proc ++ P.entries.map entry)
  "\n".intercalate [prelude, helpers text, text]

end MlDsa.Lang.C
