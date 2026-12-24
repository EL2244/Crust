import NistP.Small.Check.Flat
/-! # The C as clang lowers it, on the flat memory: the machine and the caller of fastp_prepare_key and fastp_prepare_peer (part of the statements) -/
namespace NistP.Small.Clang
open NistP.Edge NistP.Small.Llvm NistP.Small.Text

/-- The machine gets places: its memory, and else the objects from the addresses on. -/
def views (field : String) (c f : String) : Option (List Code → Code) :=
  let place (a o : Code) := Code.ite (Llvm.join [a, o]) (at' a o) (k 0)
  if f == s!"@machine_{field}" then some fun
    | [p, p', m, m', t, t', a, a', b, b', o, o'] => calls s!"fastp_run_{field}" [place p p', .seq (must (b64 .eq (b64 .and (Llvm.join [m, m']) (k 63)) (k 0))) (.narrow (at' m m') (k (8 * memoryWords))), place t t', place a a', place b b', place o o']
    | _ => .stop
  else if ["\"\"\"=r,0\"", "\"\"\"=r,0,~{dirflag},~{fpsr},~{flags}\""].contains f && c.startsWith "@opaque" then some fun l => .store 8 (cell (k 3)) (Llvm.join l)      -- the empty assembly gives its operand
  else if f == "\".rept 64\\0A\\09movq $1, $0\\0A\\09.endr\"\"=*m,r,~{memory},~{dirflag},~{fpsr},~{flags}\"" && c == "@drain" then some fun | [a, o, x] => .store 8 (at' a o) x | _ => .stop
  else if f == "\"\"\"\"" && c == "@fastp_clear_x18" then some fun _ => .unset
  else none

/-- No parameter is restrict, which the parser does not see. -/
def unrestricted (lowered : String) : Bool := (lowered.splitOn "noalias.scope").length == 1 &&
  (lowered.splitOn "\n").all fun l => !l.startsWith "define" || (l.splitOn ", ptr").all fun p => (p.splitOn " noalias ").length == 1 || (p.splitOn " sret(").length == 2

/-- The functions of fastp.h are called by addresses: fastp_key is fastp_prepare_key, and so on. -/
def program (lowered field : String) (heads : List (String × String)) (driver : Nat → String) (junk := 256) : Program :=
  let read (g : Nat) := Llvm.read lowered g (views field) true junk
  let D := C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED !__has_feature(safe_stack)") (("driver.c", driver (read 0).2.1) :: heads) 1
  let P := (read D.data.length).1
  if !unrestricted lowered then ⟨[], []⟩ else
  ⟨P.funcs.take helpers ++ ("fastp_bytes", ⟨3, 3, .ret (flat "fastp_at" [.get 2])⟩) ::
    [("key", 4), ("peer", 5)].map (fun (x, n) => (s!"fastp_to_{x}", ⟨7, 7, .ret (flat s!"@fastp_prepare_{x}" ((List.range' 2 n).flatMap fun i => [.get i, k 0]))⟩)) ++ D.funcs ++ Rust.counted D s!"fastp_run_{field}" (P.funcs.drop helpers), D.data ++ P.data⟩

/-- In the form of Prep.entry.  The curve begins with the known words of head, and what follows is not known; the work area lies skew words behind a cache line; the point lies in an array of its own or, from word
inside on, in the key or peer.  valid says that the key or peer has this stamp; one that has neither this nor 0 is stuck, and so is a call that changes the curve or a point of its own. -/
def preparer (D : Dump) (head : List Nat) (stamp skew i : Nat) (inside : Option Nat) (objects : Nat) : String :=
  let size := D.form.size
  let (n, tables, words) := (Seam.words D i, if i = 0 then keyTables else peerTables, if i = 0 then keyWords else peerWords)
  Rust.declared ++ array "head" head ++ s!"int fastp_to_key(uint64_t *W, uint8_t *B, uint64_t c, uint64_t w, uint64_t to, uint64_t point, uint64_t seed);
int fastp_to_peer(uint64_t *W, uint8_t *B, uint64_t c, uint64_t w, uint64_t to, uint64_t point, uint64_t seed);
int fastp_prepare{i}(const uint64_t *in, uint64_t *out) \{
  uint64_t W[{32 + room + curveWords + 8 + workWords + keyWords + 4096}];
  uint8_t B[8192], made[136] = \{0};
  W[0] = {objects}, W[1] = {8 * (32 + room)}, W[2] = 0, W[22] = 0, W[15] = in[{35 + n + givenWords}];
  uint64_t c = fastp_born(W, B, {8 * curveWords}, 2), w = fastp_born(W, B, {8 * (skew + workWords)}, 0), to = fastp_born(W, B, {8 * words}, 2), point = fastp_born(W, B, {2 * size}, 1), seed = fastp_born(W, B, 32, 1);
  unpack(fastp_bytes(W, B, seed), in + {Prep.seedAt D i}, 32);
  uint64_t *k = fastp_at(W, B, to), *work = fastp_at(W, B, w + {8 * skew});
  uint64_t *words = fastp_at(W, B, c), changed = 0, was[{curveWords}];
  for (int j = 0; j < {curveWords}; j += {workWords}) copy(was + j, in + {36 + n}, {curveWords} - j < {workWords} ? {curveWords} - j : {workWords});
  copy(was, head, {known D head}), copy(words, was, {curveWords});
  copy(work, in + {36 + n}, {workWords});
  copy(k, in + 18, {n}), copy(k + {tables}, in + {18 + n}, {words - tables});
  uint8_t *p = fastp_bytes(W, B, point);
  unpack(p, in, {size}), unpack(p + {size}, in + 9, {size});
  {inside.elim "" fun j => s!"for (int j = 0; j < {2 * size}; j++) made[j] = p[j];\n  for (int j = 0; j < {(2 * size + 7) / 8}; j++) k[{j} + j] = packed(made + 8 * j);\n  point = to + {8 * j};"}
  int status = fastp_to_{if i = 0 then "key" else "peer"}(W, B, c, w + {8 * skew}, to, point, seed);
  unpack(made, in, {size}), unpack(made + {size}, in + 9, {size});
  for (int j = 0; j < {2 * size}; j++) changed |= (uint64_t)p[j] ^ (uint64_t)made[j];
  if (alike(words, was, {curveWords}), changed) __builtin_trap();
  copy(out, k, {n});
  for (int j = 0; j < 17; j++) out[{n} + j] = {if i = 0 then s!"k[{tables + 1} + j]" else s!"j < 4 ? k[{tables + 1} + j] : 0"};
  out[{n + 17}] = k[{tables}] == {stamp}u;
  if (k[{tables}] && !out[{n + 17}]) __builtin_trap();
  return status;
}\n"

/-- The tables and the point as they were, zeros for the seed, valid 0 and the status 1. -/
def unmade (D : Dump) (i : Nat) : Isa.Fn :=
  let n := Seam.words D i
  ⟨40 + n + givenWords, [], (List.range' 18 n).map .n ++ (List.range 17).map (fun j => if i = 0 then .n (19 + n + j) else .c 0) ++ [.c 0, .c 1]⟩
def refusesOk (P : Program) (D : Dump) (i : Nat) : Bool := (Sym.pathFn (Sym.pathEnv P rules [] (Prep.entry D i) []) (Prep.entry D i) 1000000).any (Word.sameFn .nil 0 · (unmade D i))

end NistP.Small.Clang
