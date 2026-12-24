import NistP.Small.Check.Steady
import NistP.Small.Check.Carry
import NistP.Small.Check.InitC
/-! # What the machine is given in calls on secrets (part of the statements) -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Llvm NistP.Small.Text

/-- How the seed is taken: as secret, but what public runs make of it as known; as secret with all that comes of it; as known.  Or the call is to touch no secret:
the curve has the stamp 0, its own with one bit off (0, 9, .. 63: one in each byte), or the portable field (C), or the peer a word too few (Rust); there is no seed (C). -/
inductive Mode | kept | derived | known | unfit | null
  deriving DecidableEq

/-- Stands before the machine.  It knows these programs only, END 1 alone, and with pieces any other (number 99).  It shows the inputs but for programs on secrets and
the run that reads the digest, and unless derived the tables and the memory but for T2, which holds the digest or the random scale; if the seed is known, T2 too.  The run that reads the digest is made once (bit 32 of W[22]) and writes T2 alone; one on secrets
leaves zeros, and END 1 alone zeros below the elements.  The machine writes to an output of the size that its program names, which is then copied.  W[24] stands for registers and stack: other runs leave T2 there, these clear it.
ON_CURVE and POINT_CHECK are not given T2.  If kept, nor are the runs that make a comb: what they make from the random scale counts as known.
A call makes one run on secrets, whose status is 0 or 1 and is kept in W[25], and whose output lies at W[31] if that is set.  Other runs have no CHECK, but for POINT_CHECK.  A run that clears closes the objects of W[29], one on secrets also that at W[31], which stays closed (see guard).
PACE is shown and kept; CHOICE is kept, and if it names routines it is that of the runs.  Unless tested, END 1 alone finds no secret in the elements after pieces.  If drains, drain has run before the run that reads the digest, and again before one on secrets (bits 8 and 2 of W[22]); if bit 16 asks for it, x18 has been cleared since the run before (bit 4; see marked).
If tested (the C), no run follows END 1 behind pieces (for the elements see caller). -/
def watcher (symbol : String) (runs : List (Nat × Run)) (mode : Mode) (pieces : Bool) (drains := false) (tested := false) : String :=
  let (derived, known, choice) := ((mode == .derived).toNat, (mode == .known).toNat, ((runs.headD default).2.consts.lookup 169).getD 0)
  s!"int fastp_machine(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out);
static int same(const uint64_t *a, const uint64_t *b, int n) \{ for (int i = 0; i < n; i++) if (a[i] != b[i]) return 0; return 1; }
void fastp_show_words(const uint64_t *p, uint64_t n);
void fastp_shows(const uint8_t *p, uint64_t n) \{ for (uint64_t i = 0; i < n; i++) show(p[i]); }
static int watch(int number, int secret, int length, int words, int n0, int n1, const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint8_t *to, int n, uint64_t *W, uint64_t address) \{
  uint64_t own[MEMORY], t[9] = \{0};
  int kept = number == 9 || number == 16 || (!secret && !{derived} && !{known});
  show(m[PACE]);
  if (({(pieces && tested).toNat} && W[28]) || ({choice}u && m[CHOICE] != {choice}u)) show(W[26]);
  if ({drains.toNat} && secret && !(W[22] & (number < 100 ? 2 : 8))) show(W[26]);
  if ((W[22] & 20) == 20) show(W[26]);
  W[22] = (W[22] | 4) & ~(uint64_t)(number < 100 ? 0 : 2);
  if (secret && number < 100 && (W[25] || (W[31] && address != W[31]))) show(W[26]);
  if (n && (address >> 32) - W[27] < 64 && (W[23] >> ((address >> 32) - W[27]) & 1)) show(W[26]);
  if ((!secret && number != 16) || number >= 100) for (int i = 0; i < length; i++) if ((program[i] & 255) == CHECK) show(W[26]);
  if (!{derived}) fastp_show_words(m, SLOT * T2), fastp_show_words(m + SLOT * T2 + 9, MEMORY - SLOT * T2 - 9);
  if (!{derived} && ({known} || number == 0 || number >= 100)) fastp_show_words(m + SLOT * T2, 9);
  if (!{derived} && words) fastp_show_words(tables, (uint64_t)words);
  if (number >= 100) \{
    if (W[22] & 32) show(W[26]);
    W[22] |= 32;
    int status = fastp_machine(program, t, tables, in0, in1, 0);
    copy(m + SLOT * T2, t, 9);
    for (int i = 0; i < 9; i++) W[24] |= t[i];
    return status;
  }
  if (!secret) for (int i = 0; i < n0 + n1; i++) show(i < n0 ? in0[i] : in1[i - n0]);
  copy(own, m, MEMORY);
  if (kept) __builtin_memset(own + SLOT * T2, 0, 72);
  int status = fastp_machine(program, own, tables, in0, in1, out);
  for (int i = 0; i < n; i++) to[i] = out[i];
  if (secret) W[24] = 0; else for (int i = 0; i < 9; i++) W[24] |= m[SLOT * T2 + i];
  if (kept) copy(own + SLOT * T2, m + SLOT * T2, 9);
  own[PACE] = m[PACE], own[CHOICE] = m[CHOICE];
  if (secret) __builtin_memset(m, 0, 8 * MEMORY); else copy(m, own, MEMORY);
  if (!secret) return status;
  W[28] = W[29] | (W[31] ? (uint64_t)1 << ((W[31] >> 32) - W[27]) : 0);
  if (status) \{ W[25] = 2; return 1; }
  W[25] = 1;
  return 0;
}\n" ++ String.join (runs.map fun (i, r) => array s!"program{i}" r.prog) ++
    s!"int {symbol}(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t *W, uint64_t address) \{
  if (program[0] == 256) \{
    show(m[PACE]);
    if ({(pieces && !tested).toNat}) fastp_show_words(m + FIELD_AT, MEMORY - FIELD_AT);
    if ((W[22] & 20) == 20) show(W[26]);
    W[22] |= 4, W[24] = 0, W[28] |= W[29];
    __builtin_memset(m, 0, 8 * FIELD_AT);
    return 0;
  }\n" ++
    String.join (runs.map fun (i, r) =>  s!"  if (same(program, program{i}, {r.prog.length})) \{ uint8_t o[{max r.out 1}] = \{0}; return watch({i}, {r.secret.toNat}, {r.prog.length}, {r.tables}, {r.in0}, {r.in1}, program, m, tables, in0, in1, {if r.out = 0 then "0" else "o"}, out, {r.out}, W, address); }\n") ++
    s!"  uint64_t piece[512] = \{0};
  if (!{pieces.toNat} || tables || in0 || in1 || out) \{ show(W[26]); return 1; }
  for (int i = 0; program[i] & 255; i++) piece[i] = program[i];
  return watch(99, 0, 512, 0, 0, 0, piece, m, 0, 0, 0, 0, 0, 0, W, 0);
}\n"

/-- fastp_at for n bytes at a + o, to read or to write.  Bit i of W[28] closes object W[27] + i, and if any is set, the 32 bytes at W[30] are closed to reads too; bit i of W[23] forbids to write to it.
In C the elements of the memory, if W[20] names them, are closed as those bytes. -/
def guard (inC : Bool) : String × Func :=
  let (w, x, i, mask) := (fun j => Code.load 8 (cell (k j)), Code.get 6, Code.get 7, Code.get 8)
  let no := b64 .div (w 26) (k 3)
  let among (j n : Nat) := Code.ite (b64 .lt x (b64 .add (w j) (k n))) (.ite (b64 .lt (w j) (b64 .add x (.get 4))) no .unset) .unset
  (".guard", ⟨6, 9, seqs [.set 8 (.ite (.get 5) (b64 .or (w 28) (w 23)) (w 28)), .ite mask (seqs [.set 6 (b64 .add (.get 2) (.get 3)), .set 7 (b64 .sub (b64 .shr x (k 32)) (w 27)),
    .ite (b64 .lt i (k 64)) (.ite (b64 .and (b64 .shr mask i) (k 1)) no .unset) .unset,
    .ite (w 28) (.ite (.get 5) .unset (.seq (among 30 32) (if inC then among 20 (8 * (memoryWords - fieldAt)) else .unset))) .unset]) .unset, .ret (flat "fastp_at" [.get 2])]⟩)
/-- Places are found by guard, for n bytes; a small function with a result in memory writes to its first argument. -/
def guarding (n : Code) (write : Nat := 0) : Code → Code
  | .step s t (.call (.fn "fastp_at") (.arg _ (.arg _ (.arg a .nil)))) o => let o := guarding (k 8) 0 o; .step s t (flat ".guard" [guarding (k 8) 0 a, o, n, k write]) o
  | .call (.fn "fastp_at") (.arg _ (.arg _ (.arg a .nil))) => flat ".guard" [guarding (k 8) 0 a, k 0, n, k write]
  | .call (.fn f) (.arg a r) => .call (.fn f) (.arg (guarding n (Rust.pure'.any fun g => [g.1, g.1 ++ " a copy"].contains f && g.2.head? matches some (.out _)).toNat a) (guarding n 0 r))
  | .copy v d s m => .copy v (guarding m 1 d) (guarding m 0 s) (guarding (k 8) 0 m)
  | .fill d v m => .fill (guarding m 1 d) (guarding (k 8) 0 v) (guarding (k 8) 0 m)
  | .store m a b => .store m (guarding n 1 a) (guarding n 0 b)
  | .set x a => .set x (guarding n 0 a) | .cast s t a => .cast s t (guarding n 0 a) | .span a => .span (guarding n 0 a) | .toInt a => .toInt (guarding n 0 a) | .toPtr a => .toPtr (guarding n 0 a)
  | .load m a => .load m (guarding n 0 a) | .probe m a => .probe m (guarding n 0 a) | .alloca a => .alloca (guarding n 0 a) | .ret a => .ret (guarding n 0 a)
  | .bin o t a b => .bin o t (guarding n 0 a) (guarding n 0 b) | .step s t a b => .step s t (guarding n write a) (guarding n 0 b) | .narrow a b => .narrow (guarding n write a) (guarding n 0 b)
  | .seq a b => .seq (guarding n 0 a) (guarding n 0 b) | .loop a b => .loop (guarding n 0 a) (guarding n 0 b)
  | .call a b => .call a (guarding n 0 b) | .arg a b => .arg (guarding n 0 a) (guarding n 0 b) | .scope x a l b => .scope x (guarding n 0 a) l (guarding n 0 b)
  | .ite a b c => .ite (guarding n 0 a) (guarding n write b) (guarding n write c) | .apart a b c d => .apart (guarding n 0 a) (guarding n 0 b) (guarding n 0 c) (guarding n 0 d)
  | c => c
/-- .fill writes whole words at once. -/
def filling : Code → Code
  | .ite a (.ite b (.seq c (.ite ..)) d) e => .ite a (.ite b (.seq c (.fill (.get 6) (.get 3) (.get 4))) d) e
  | c => c
/-- .put writes its bytes alone, also in W. -/
def bytewise : Code → Code
  | .seq a (.loop (.seq b (.seq c (.seq d (.ite _ e _)))) f) => .seq a (.loop (.seq b (.seq c (.seq d e))) f)
  | c => c
def showing : Code → Code
  | .seq c@(.copy false (.call ..) s m) r => seqs [calls "fastp_shows" [s, m], c, showing r]
  | .seq c r => .seq c (showing r)
  | c => c
/-- The functions with the stores of drain (true), and those that clear x18: by that instruction, or fastp_clear_x18 by its attribute. -/
def clearing (lowered : String) : List (String × Bool) := Id.run do
  let lines := lowered.splitOn "\n"
  let has (l x : String) := (l.splitOn x).length > 1
  let mut (f, out) := ("", [])
  for l in lines do
    if l.startsWith "define" then
      f := ((tokens l).find? (·.front == '@')).getD ""
      if f == "@fastp_clear_x18" && lines.any fun g => has g "\"zero-call-used-regs\"=\"all-gpr\"" && (Llvm.cut (Llvm.raw l)).2.any fun x => g.startsWith s!"attributes {x} = " then out := (f, false) :: out
    if has l "asm sideeffect" then out := (if has l "\".rept 64" then [(f, true)] else if has l "\"mov x18, xzr\"" then [(f, false)] else []) ++ out
  return out
/-- Their returns are noted in W[22]; the first drain opens what was closed for it. -/
def marked (l : List (String × Bool)) (P : Program) : Program :=
  let (w, set) := (fun j => Code.load 8 (cell (k j)), fun j x => Code.store 8 (cell (k j)) x)
  { P with funcs := P.funcs.flatMap fun (f, F) => (l.lookup f).elim [(f, F)] fun drain => [(f ++ "'", F), (f, ⟨F.params, F.params, seqs [calls (f ++ "'") ((List.range F.params).map .get),
    if drain then .seq (.ite (b64 .and (w 22) (k 8)) .unset (set 28 (.ite (b64 .and (w 22) (k 1)) (w 29) (k 0)))) (set 22 (b64 .or (w 22) (k 10))) else set 22 (b64 .and (w 22) (k 59)), .ret (k 0)]⟩)] }
/-- The small functions, which run in a memory of their own, show what they are given, objects and words.  .put, .half, .copy and .fill write to their first address. -/
def watched (symbol : String) (P : Program) (inC := false) : Program :=
  let P := Rust.handed symbol P
  let small (l : List Rust.Kind) (c : Code) := seqs ([.store 8 (cell (k 23)) (k 0), .store 8 (cell (k 28)) (k 0)] ++ (l.zipIdx.filter (·.1 matches .word)).map (fun x => b64 .div (.get (2 + x.2)) (k 3)) ++ [showing c])
  let edit (f : String) (c : Code) : Code := if [".put", ".half", ".copy", ".fill"].contains f then .seq (.ite (.get 4) (flat ".guard" [.get 2, k 0, .get 4, k 1]) .unset) (if f == ".fill" then filling c else guarding (k 8) 0 (if f == ".put" then bytewise c else c))
    else if f.front == '@' || f.front == '.' then guarding (k 8) 0 c else (Rust.pure'.find? (·.1 ++ "'" == f)).elim c (small ·.2 c)
  Rust.lasting { P with funcs := guard inC :: ("fastp_show_words", Taint.showWords) :: P.funcs.map fun f => (f.1, { f.2 with body := edit f.1 f.2.body }) }

/-- Function 7 is prepare_peer.  Behind the results lie the stack, the work area, W[24], and then curve, peer and point. -/
def name (a n : Nat) : String := if a = 7 then "fastp_prepare3" else s!"fastp_call{a}_{n}"
def inputs (D : Dump) (a n : Nat) : Nat := if a = 7 then 8 * (Prep.seedAt D 3 + 4 + Rust.freshWords) else Rust.steadyIn D a n
def results (D : Dump) (a : Nat) : Nat := if a = 7 then 8 * (Seam.words D 3 + 18) else Rust.steadyFirst D a
def stack (a : Nat) : Nat := if a = 7 then 6 * Rust.stackWords else Rust.stackWords
def bytes (a : Nat) : Nat := if a = 7 then 32 * Rust.stackBytes else Rust.stackBytes
def size (D : Dump) (a : Nat) : Nat := results D a + 8 * stack a + bytes a + 8 * (givenWords + 52000)
/-- d, k, the digest and the seed, unless known, are secret; if derived, all that ecdh_prepared is given but whether the peer is valid.  A digest with more bits than n is declared public. -/
def told (D : Dump) (a n : Nat) (mode : Mode) (o : Nat) : Bool :=
  if a = 2 ∧ D.form.bits < 8 * min n D.form.size then 8 * 18 ≤ o else if a = 7 then o / 8 < Prep.seedAt D 3 || Prep.seedAt D 3 + 4 ≤ o / 8 else if a = 5 && mode == .derived then o / 8 == 63 else 8 * 27 ≤ o && (mode == .known || !(45 ≤ o / 8 && o / 8 < 49))

/-- The same as stretches below top: first byte and number. -/
def toldAt (D : Dump) (a n : Nat) (mode : Mode) (top : Nat) : List (Nat × Nat) :=
  if a = 2 ∧ D.form.bits < 8 * min n D.form.size then [(8 * 18, top)] else if a = 7 then [(0, 8 * Prep.seedAt D 3), (8 * (Prep.seedAt D 3 + 4), top)] else if a = 5 && mode == .derived then [(8 * 63, 8)] else
    if mode == .known then [(8 * 27, top)] else [(8 * 27, 8 * 18), (8 * 49, top)]

/-- A driver on a stack of zeros, which shows the stack, n words at work, and the arrays of rest, but for the four words from seed on in the last, where a peer keeps its seed.
A seed is in the registers from the start.  The objects closed, counted from first, are not touched, and the bytes at place not read, after a run that clears, or at all if shut; the objects fixed are not written to; the status is that of the run on secrets, if there is one.
If the output is named, a call without such a run fails and shows the output.  If early, none of these objects is touched before drain; if x18, that register is cleared before each run. -/
def shown (D : Dump) (text : String) (a k : Nat) (work : String) (n : Nat) (point : String) (rest : List (String × Nat)) (seed : Nat) (first : String) (closed fixed : List String) (place output : String) (shut early x18 : Bool) : String :=
  let mask (l : List String) := " | ".intercalate (l.map fun x => s!"(uint64_t)1 << (({x} >> 32) - W[27])")
  let o := k + stack a + bytes a / 8 + givenWords
  let copies := rest.zipIdx.map fun x => s!"  copy(out + {o + 200 + ((rest.take x.2).map (·.2)).sum}, {x.1.1}, {x.1.2});\n"
  let last := o + 200 + (rest.dropLast.map (·.2)).sum + seed
  let unrun := if output == "0" then "" else s!"  if (!W[25]) \{ if (!status) show(W[26]); for (int i = 0; i < {outBytes D.form.size a}; i++) show(made[i]); }\n"
  let secret := if a = 7 then s!"in[{Prep.seedAt D 3}]" else "in[0]"
  ((((((text.replace "W[2] = 0" "W[2] = 0, W[22] = 0, W[23] = 0, W[28] = 0").replace s!"int {if a = 7 then "fastp_prepare3" else "fastp_call"}" s!"{Rust.refusing}int {if a = 7 then "fastp_prepare3" else "fastp_call"}").replace "uint64_t W[" s!"uint64_t W[{stack a} + ").replace "uint8_t B[" s!"uint8_t B[{bytes a} + ").replace "  int status = fastp_" "  int status = (int)fastp_").replace
    "  int status = (int)fastp_" s!"  uint64_t words_at = W[1] / 8, bytes_at = W[2];
  __builtin_memset(W + words_at, 0, {8 * stack a}), __builtin_memset(B + bytes_at, 0, {bytes a});
  W[24] = {if shut then "0" else if a = 1 then "in[45]" else if a = 7 then secret else "0"}, W[25] = 0, W[26] = {secret}, W[27] = {first} >> 32, W[30] = {place}, W[31] = {output};
  W[23] = {mask fixed}, W[29] = {mask closed}, W[28] = {if early then "W[29] | W[23]" else if shut then "W[29]" else "0"}, W[22] = {shut.toNat};
  W[22] |= {20 * x18.toNat};
  int status = (int)fastp_").replace "  return status;" s!"{Rust.beyond (stack a) (bytes a)}{unrun}  if (W[25] && (uint64_t)status + 1 != W[25]) show(W[26]);
  copy(out + {k}, W + words_at, {stack a});
  __builtin_memcpy(out + {k + stack a}, B + bytes_at, {bytes a / 8 * 8});
  __builtin_memset(out + {k + stack a + bytes a / 8}, 0, {8 * (givenWords + 52000)}), copy(out + {k + stack a + bytes a / 8}, {work}, {n});
  out[{o}] = W[24];
  for (int i = 0; i < {2 * D.form.size}; i++) out[{o + 1} + i] = {point}[i];
{String.join copies}  if ({(a != 7).toNat} || !status) for (int i = 0; i < 4; i++) out[{last} + i] = 0;
  return status;"

/-- The bytes of a secret digest from 72 on are those of d. -/
def crate (D : Dump) (curve programs : List Nat) (pad skew a n : Nat) (mode : Mode) (objects : Nat) (x18 := false) : String :=
  let text := if a = 7 then Rust.renewed (Prep.seedAt D 3 + 4) pad skew Rust.peerRoom (Rust.preparer D curve programs pad skew 3 objects) else (Rust.freshly D curve programs pad skew a n objects).replace "digest + 72), in + " (if D.form.bits < 8 * D.form.size then "digest + 72), in + " else "digest + 72), in + 0 * ")
  shown D (if mode = .unfit then (text.replace s!"u, {Rust.peerRoom}, " s!"u, {Rust.peerRoom - 1}, ").replace s!", 0, {Rust.peerRoom}, " s!", 0, {Rust.peerRoom - 1}, " else text) a (results D a / 8) "fastp_at(W, B, w)" Rust.workSize "p"
    [("fastp_at(W, B, store)", pad + Rust.curveRoom), ("fastp_at(W, B, c)", Rust.ownWords), ("fastp_at(W, B, words)", skew), ("tables", Rust.peerRoom)] ((8 - skew) % 8 + peerTables) "store" ["d", "k", "digest", "signature", "words"]
    (["store", "c", "d", "k", "digest", "point", "signature"] ++ if a = 7 then [] else ["words"]) "0" "0" (mode == .unfit) false x18

/-- The C as clang lowers it; fastp_c0, 1, 2 and 5 are public_key, ecdh, sign and ecdh_prepared on addresses. -/
def program (lowered field : String) (heads : List (String × String)) (driver : Nat → String) : Program :=
  let P := Clang.program (Llvm.carried lowered) field heads driver 165
  let by' (f : String) (l : List Nat) (more : List Code := []) : Func := ⟨9, 9, .ret (flat s!"@fastp_{f}" (l.flatMap (fun i => [.get i, k 0]) ++ more))⟩
  { P with funcs := P.funcs ++ [("fastp_c0", by' "public_key" [2, 3, 4, 5]), ("fastp_c1", by' "ecdh" [2, 3, 4, 5, 7, 6]), ("fastp_c2", by' "sign" [2, 3, 4, 5, 6, 7] [.get 8]),
    ("fastp_c5", by' "ecdh_prepared" [2, 3, 4, 5, 7])] }

/-- In the form of Text.entry; the work area lies skew words behind a cache line.  The other words of the curve and the peer, and the stamp of the peer, are any words; the bytes of a secret digest from 72 on are those of d. -/
def plain (D : Dump) (head : List Nat) (skew a n : Nat) (objects : Nat) : String :=
  let (size, t, bytes) := (D.form.size, (tableWords D a).1, outBytes D.form.size a)
  Rust.declared ++ array "head" head ++ s!"int fastp_c{a}(uint64_t *W, uint8_t *B, uint64_t c, uint64_t w, uint64_t o, uint64_t d, uint64_t k, uint64_t x, uint64_t n);
int fastp_call{a}_{n}(const uint64_t *in, uint64_t *out) \{
  uint64_t W[{32 + room + curveWords + 8 + workWords + peerWords}];
  uint8_t B[1024], made[136] = \{0};
  W[0] = {objects}, W[1] = {8 * (32 + room)}, W[2] = 0;
  uint64_t c = fastp_born(W, B, {8 * curveWords}, 2), w = fastp_born(W, B, {8 * (skew + workWords)}, 0), peer = fastp_born(W, B, {8 * peerWords}, 2);
  uint64_t d = fastp_born(W, B, {size}, 1), k = fastp_born(W, B, {if a = 1 then 32 else size}, 1), digest = fastp_born(W, B, {n}, 1), point = fastp_born(W, B, {2 * size}, 1), o = fastp_born(W, B, {bytes}, 1);
  uint64_t *work = fastp_at(W, B, w + {8 * skew}), *p = fastp_at(W, B, peer);
  uint8_t *own = fastp_bytes(W, B, o), *xy = fastp_bytes(W, B, point);
  copy(fastp_at(W, B, c), in + {Rust.freshAt D a n}, {curveWords}), copy(p, in + {Rust.freshAt D a n + curveWords}, {peerWords});
  copy(fastp_at(W, B, c), head, {known D head}), copy({if a = 5 then "p" else s!"fastp_at(W, B, c) + {head.length + Init.up (D.words 0)}"}, in + 72, {t});
  p[{peerTables}] = head[{stampAt}] ^ in[63] ^ 1, copy(p + {peerTables + 1}, in + 45, 4);
  copy(work, in + {89 + t}, {workWords});
  unpack(own, in + {72 + t}, {bytes}), unpack(fastp_bytes(W, B, d), in, {size}), unpack(fastp_bytes(W, B, digest), in + 18, {min n 72});
  unpack(fastp_bytes(W, B, digest + {min n 72}), in + {if D.form.bits < 8 * size then 64 else 0}, {n - 72});
  unpack(fastp_bytes(W, B, k), in + {if a = 1 then "45, 32" else s!"9, {size}"}); /* in ecdh the seed */
  unpack(xy, in + 27, {size}), unpack(xy + {size}, in + 36, {size});
  int status = fastp_c{a}(W, B, c, w + {8 * skew}, o, d, k, {if a = 1 then "point" else if a = 2 then "digest" else "peer"}, {n});
  for (int i = 0; i < {bytes}; i++) made[i] = own[i];
  for (int i = 0; i < {cellsOf bytes}; i++) out[i] = packed(made + 8 * i);
  return status;
}\n"
/-- If refused (Clang.F.refused_*) or after the run that clears, prepare_peer may write to the seed of the peer, not read it.  After that run it does not read the elements, and it leaves nothing secret in the work area. -/
def caller (D : Dump) (head : List Nat) (skew a n : Nat) (mode : Mode) (objects : Nat) (arm := false) : String :=
  let text := if a = 7 then ((Clang.preparer D head (head.getD stampAt 0) skew 3 none objects).replace "  copy(was, head, " s!"  copy(was, in + {Prep.seedAt D 3 + 4}, {curveWords});\n  copy(was, head, ").replace s!"if (alike(words, was, {curveWords}), changed) __builtin_trap();" "" else plain D head skew a n objects
  let text := if mode = .unfit then text.replace "  int status = " s!"  uint64_t *unfit = fastp_at(W, B, c), *stamp = unfit + {stampAt};\n  if (in[63] & 4) \{ if (in[63] & 2) unfit[{numberAt}] &= ~(uint64_t)14; else \{ int b = 63; while (b > 9 && in[63] >> 3 != (uint64_t)(63 - b)) b -= 9; *stamp ^= (uint64_t)1 << b; } } else if (in[63] & 2) *stamp ^= 1; else *stamp = 0;\n  int status = " else if mode = .null then (text.replace "o, d, k, " "o, d, 0, ").replace "to, point, seed);" "to, point, 0);" else text
  let text := text.replace "  int status = " s!"  W[20] = {if a = 7 then s!"w + {(skew + 7) / 8 * 64 + 8 * fieldAt}" else "0"};\n  int status = "
  let text := if a = 7 then "void fastp_show_words(const uint64_t *p, uint64_t n);\n" |> fun d => (text.replace "int fastp_prepare3" (d ++ "int fastp_prepare3")).replace "  copy(out, k, " s!"  fastp_show_words(work, {workWords});\n  copy(out, k, " else text
  shown D text a (results D a / 8) "work" workWords (if a = 7 then "p" else "xy") [("fastp_at(W, B, c)", curveWords), ("fastp_at(W, B, w)", skew), (if a = 7 then "k" else "p", peerWords)] (peerTables + 1) "c"
    (if a = 7 then ["seed"] else ["d", "k", "digest", "peer"]) (if a = 7 then ["c", "point", "seed"] else ["c", "peer", "d", "k", "digest", "point"])
    (if a = 7 then s!"to + {8 * (peerTables + 1)}" else "0") (if a = 7 then "0" else "o") (mode == .unfit || mode == .null) (!arm && a != 7) arm

end NistP.Small.Watch
