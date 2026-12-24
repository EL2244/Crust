import NistP.Small.Check.Sizes
import NistP.Small.Check.Veil
import NistP.Small.Check.Glue
import NistP.Small.Check.Judge
import NistP.Small.Check.Taint
import NistP.Edge.Sym.Path
import NistP.Edge.Sym.Forms
import NistP.Edge.ReadC
import NistP.Edge.Switches
import NistP.Edge.QuietFind
/-! # The portable machine as text: the driver (part of the statements) and the summaries of its functions -/
namespace NistP.Small.Text
open NistP.Edge NistP.Edge.Sym

def array (name : String) (l : List Nat) : String :=
  s!"static const uint64_t {name}[] = \{" ++ ", ".intercalate ((l ++ [0]).map fun x => s!"{x}u") ++ "};\n"

def packing : String := "#include \"comb.h\"
static void unpack(uint8_t *b, const uint64_t *w, int n) { for (int i = 0; i < n; i++) b[i] = (uint8_t)(w[i / 8] >> i % 8 * 8); }
static uint64_t packed(const uint8_t *b) { uint64_t x = 0; for (int j = 0; j < 8; j++) x |= (uint64_t)b[j] << 8 * j; return x; }
static void copy(uint64_t *z, const uint64_t *x, int n) { if (n) __builtin_memcpy(z, x, 8 * (unsigned long)n); }
/* s holds n pairs of a first place and a count */
static void gathered(uint64_t *z, const uint64_t *m, const uint64_t *s, int n) { for (int i = 0; i < n; i++) copy(z, m + s[2 * i], (int)s[2 * i + 1]), z += s[2 * i + 1]; }
static void scattered(uint64_t *m, const uint64_t *x, const uint64_t *s, int n) { for (int i = 0; i < n; i++) copy(m + s[2 * i], x, (int)s[2 * i + 1]), x += s[2 * i + 1]; }
static void alike(const uint64_t *a, const uint64_t *b, int n) { for (int i = 0; i < n; i++) if (a[i] ^ b[i]) __builtin_trap(); }
static void holding(const uint64_t *m, const uint64_t *x, const uint64_t *s, int n) { for (int i = 0; i < n; i++) alike(m + s[2 * i], x, (int)s[2 * i + 1]), x += s[2 * i + 1]; }\n"

/-- The runs of consecutive numbers in a list: the first of each and their count. -/
def spans : List Nat → List (Nat × Nat)
  | [] => []
  | a :: r => match spans r with
    | (b, n) :: t => if b = a + 1 then (a, n + 1) :: t else (a, 1) :: (b, n) :: t
    | [] => [(a, 1)]
def flatSpans (l : List Nat) : List Nat := (spans l).flatMap fun x => [x.1, x.2]

/-- For each run a function that lays its inputs into fresh memory behind the constants, runs the machine, and collects the results. -/
def driver (bits : Nat) (runs : List Run) : String :=
  packing ++ s!"static void drive(const uint64_t *program, const uint64_t *in, uint64_t *out, const uint64_t *at, const uint64_t *constants, int fixed, int before, int spans, int tables,
                  int n0, int n1, int n, int after, uint8_t *a, uint8_t *b, uint8_t *o) \{
  uint64_t m[MEMORY];
  uint8_t made[136] = \{0};
  unpack(o, in + before + tables + (n0 + 7) / 8 + (n1 + 7) / 8, n);
  scattered(m, constants, at, fixed), scattered(m, in, at + 2 * fixed, spans);
  unpack(a, in + before + tables, n0), unpack(b, in + before + tables + (n0 + 7) / 8, n1);
  out[0] = (uint64_t)fastp_field{bits}.run(program, m, in + before, a, b, o);
  for (int i = 0; i < n; i++) made[i] = o[i];
  for (int i = 0; i < (n + 7) / 8; i++) out[1 + i] = packed(made + 8 * i);
  gathered(out + 1 + (n + 7) / 8, m, at + 2 * (fixed + spans), after);
}\n" ++ String.join (runs.zipIdx.map fun (r, i) =>
    array s!"program{i}" r.prog ++ array s!"at{i}" (flatSpans (r.consts.map (·.1)) ++ flatSpans r.memIn ++ flatSpans r.memOut) ++ array s!"constants{i}" (r.consts.map (·.2)) ++
    s!"void fastp_run{i}(const uint64_t *in, uint64_t *out) \{ uint8_t a[{r.in0 + 1}], b[{r.in1 + 1}], o[{r.out + 1}]; drive(program{i}, in, out, at{i}, constants{i}, {(spans (r.consts.map (·.1))).length}, {r.memIn.length}, {(spans r.memIn).length}, {r.tables}, {r.in0}, {r.in1}, {r.out}, {(spans r.memOut).length}, a + 1, b + 1, o + 1); }\n")

/-- The runs and the calls of table that the dump lists for comb i, from x, y, b and the scale; the results are a zero, T3 after the first run, and the tables. -/
def writing (D : Dump) : String := packing ++ String.join ([0, 1, 3].map fun i =>
  let l := (D.writers.getD i []).zipIdx
  array s!"constants{i}" D.constants ++ String.join (l.map fun | (.run p, k) => array s!"piece{i}_{k}" p | _ => "") ++
  s!"void fastp_write{i}(const uint64_t *in, uint64_t *out) \{
  uint64_t m[MEMORY];
  copy(m, constants{i}, {D.constants.length}), copy(m + SLOT * T0, in, 9), copy(m + SLOT * T1, in + 9, 9), copy(m + SLOT * T3, in + 18, 9), copy(m + SLOT * T2, in + 27, 9);
  out[0] = 0;\n" ++ String.join (l.map fun
    | (.run _, k) => s!"  fastp_field{D.form.bits}.run(piece{i}_{k}, m, 0, 0, 0, 0);\n" ++ if k = 0 then "  copy(out + 1, m + SLOT * T3, 9);\n" else ""
    | (.table [a, b, n, t, first, size, secret], _) => s!"  fastp_field{D.form.bits}.table(m, (vec)\{{a}, {n}}, (vec)\{{b}, {n}}, out + 10 + {t}, {first}, {size}, {secret});\n"
    | _ => "") ++ "}\n")

def writes (D : Dump) (i : Nat) : Sum := ⟨s!"fastp_write{i}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * 36, false⟩, ⟨8, 8 * (10 + D.words i), true⟩], false, false, 0, none⟩

/-- T3 and the entries, behind the zero. -/
def entriesWant (D : Dump) (i : Nat) : List Arg := .data 0 (List.range 9) :: (Expect.places (D.comb i).shape false).flatMap fun (m, e) =>
  let (L, a) := (D.form.limbs, 9 + (D.comb i).at'.getD m 0)
  let size := ((D.comb i).at'.getD (m + 1) 0 - (D.comb i).at'.getD m 0) / (2 * L)
  [0, 1].map fun h => .elem 0 ((List.range L).map fun j => if i = 0 then a + 2 * L * e + h * L + j else a + h * L * size + 4 * L * (e / 4) + 4 * j + e % 4)

/-- Words of secret tables, of G's public tables and of the key's that function a is given. -/
def tableWords (D : Dump) (a : Nat) : Nat × Nat × Nat :=
  (if a ∈ [0, 2, 5] then D.words 1 else 0, if a ∈ [3, 4] then D.words 0 else 0, if a = 4 then D.words 0 else 0)

/-- fastp_init leaves the words from the end of the programs to the next cache line as they were. -/
def known (D : Dump) (head : List Nat) : Nat := head.length - (8 - ((D.programs.map (·.length)).sum + if D.method = 0 then 0 else 27 + D.tabling.length) % 8) % 8

/-- The functions of fastp.h (0 public_key, 1 ecdh, 2 sign, 3 verify, 4 verify_prepared, 5 ecdh_prepared) with digests of n bytes, on a curve that begins with
the known words of head; out names the array that takes the output.  Inputs: nine words each for d, k, the digest, x, y, r (whose first 32 bytes are the seed in ECDH), s and a byte that says whether the key is valid (if not, its stamp is wrong); then the tables, and what the output and the work area hold before. -/
def caller (D : Dump) (head : List Nat) (calls : List (Nat × Nat)) (out := "own") (wrong := "0") (shown := false) : String :=
  let size := D.form.size
  packing ++ array "head" head ++ s!"static int call(int a, size_t n, int secret, int public, int own_words, int bytes, const uint64_t *in, uint64_t *out,
                uint8_t *d, uint8_t *k, uint8_t *digest, int given, uint8_t *point, uint8_t *signature, uint8_t *seed, uint8_t *o, int room) \{
  fastp_curve c;
  fastp_work w;
  fastp_key key;
  fastp_peer peer;
  uint8_t made[136] = \{0};
  copy(peer.opaque + {peerTables + 1}, in + 45, 4);
  unpack(o, in + 72 + secret + public + own_words, room), copy(w.opaque, in + 89 + secret + public + own_words, {workWords});
  unpack(d, in, {size}), unpack(k, in + 9, {size}), unpack(digest, in + 18, given), unpack(seed, in + 45, 32);
  unpack(point, in + 27, {size}), unpack(point + {size}, in + 36, {size}), unpack(signature, in + 45, {size}), unpack(signature + {size}, in + 54, {size});
  copy(c.opaque, head, {known D head}), copy(c.opaque + {known D head}, in + {89 + workWords} + secret + public + own_words, {head.length - known D head});
  copy(c.opaque + {head.length}, in + 72 + secret, public);
  copy(a == 5 ? peer.opaque : c.opaque + {head.length + (D.words 0 + 7) / 8 * 8}, in + 72, secret);
  copy(key.opaque, in + 72 + secret + public, own_words);
  uint64_t field = {wrong};
  if (a >= 4) if (in[63] & 255) field = ((const curve *)&c)->stamp;
  key.opaque[{keyTables}] = field, peer.opaque[{peerTables}] = field;
  unpack(made + {2 * size}, in + 64, {136 - 2 * size}); /* what lies behind the point is not known */
  for (int i = 0; i < {2 * size}; i++) made[i] = point[i];
  for (int i = 0; i < 17; i++) key.opaque[{keyTables + 1} + i] = packed(made + 8 * i);
  int status;
  switch (a) \{
  case 0: status = fastp_public_key(&c, &w, o, d); break;
  case 1: status = fastp_ecdh(&c, &w, o, d, point, seed); break;
  case 2: status = fastp_sign(&c, &w, o, d, k, digest, n); break;
  case 3: status = fastp_verify(&c, &w, point, digest, n, signature); break;
  case 4: status = fastp_verify_prepared(&c, &w, &key, digest, n, signature); break;
  default: status = fastp_ecdh_prepared(&c, &w, o, d, &peer);
  }
  for (int i = 0; i < 136; i++) made[i] = i < bytes ? o[i] : 0;
  for (int i = 0; i < (bytes + 7) / 8; i++) out[i] = packed(made + 8 * i);
  if ({shown.toNat}) copy(out + (bytes + 7) / 8, w.opaque, {workWords}), __builtin_memset(out + (bytes + 7) / 8 + {workWords}, 0, {8 * (givenWords - workWords)});
  return status;
}\n" ++ String.join (calls.map fun (a, n) =>
    let t := tableWords D a
    let room (x : String) (k : Nat) := if x = out then max k (outBytes size a) else k      -- each array ends where fastp.h says
    let arrays := [("d", size), ("k", size), ("digest", min n 72), ("point", 2 * size), ("signature", 2 * size), ("seed", 32), ("own", outBytes size a)]
    s!"int fastp_call{a}_{n}(const uint64_t *in, uint64_t *out) \{
  uint8_t {", ".intercalate (arrays.map fun x => s!"{x.1}[{max 1 (room x.1 x.2)}]")};
  return call({a}, {n}u, {t.1}, {t.2.1}, {t.2.2}, {outBytes size a}, in, out, d, k, digest + {if room "digest" n = 0 then 1 else 0}, {min n 72}, point, signature, seed, {out}, {room out ((arrays.lookup out).getD 0)});
}\n")

/-- public_key, sign and ecdh_prepared on a curve and a peer whose tables and stamp are constants; all inputs (d, k, the digest, the peer's seed) count as secret. -/
def timed (size : Nat) (curve peer : List Nat) : String :=
  let words (l : List Nat) := "{{" ++ ", ".intercalate (l.map fun x => s!"{x}u") ++ "}};\n"
  packing ++ s!"typedef struct __attribute__((may_alias)) \{ uint64_t tables[{peerTables}], stamp, seed[4]; } parts;\nstatic const fastp_curve c = " ++ words curve ++ "static const fastp_peer made = " ++ words peer ++ String.join (
    [(0, "public_key(&c, &w, o, d)"), (2, s!"sign(&c, &w, o, d, k, digest, {size})"), (5, "ecdh_prepared(&c, &w, o, d, &peer)")].map fun (a, call) => s!"int fastp_time{a}(const uint64_t *in, uint64_t *out) \{
  fastp_work w;
  fastp_peer peer;
  parts *p = (parts *)&peer;
  copy(p->tables, made.opaque, {peerTables}), p->stamp = made.opaque[{peerTables}], copy(p->seed, in + 27, 4);
  uint8_t d[{size}], k[{size}], digest[{size}], o[136] = \{0};
  unpack(d, in, {size}), unpack(k, in + 9, {size}), unpack(digest, in + 18, {size});
  int status = fastp_{call};
  for (int i = 0; i < 17; i++) out[i] = packed(o + 8 * i);
  return status;
}\n")
def timing (a : Nat) : Sum := ⟨s!"fastp_time{a}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * 31, false⟩, ⟨8, 8 * 17, true⟩], false, true, 0, none⟩

def entry (D : Dump) (a n : Nat) (shown := false) : Sum :=
  let t := tableWords D a
  ⟨s!"fastp_call{a}_{n}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (72 + t.1 + t.2.1 + t.2.2 + 17 + givenWords), false⟩, ⟨8, 8 * (cellsOf (outBytes D.form.size a) + givenWords * shown.toNat), true⟩], false, true, 0, none⟩

/-- Half h of a table whose k entries lie one after the other from a on, in the order of tables for SCAN. -/
def spread (L a k h : Nat) : List Nat := (List.range (L * max k 4)).map fun q => a + 2 * L * ((q / (4 * L) * 4 + q % 4) % k) + h * L + q % (4 * L) / 4

def given (D : Dump) (a n : Nat) : List Given :=
  let t := tableWords D a
  ((List.range 8).flatMap fun h => Dump.bytesGiven (9 * h) h (if h = 2 then n else if h = 7 then 1 else D.form.size)) ++ (if t.1 = 0 then [] else D.tablesGiven 72 (D.comb 1)) ++
    (List.range (if a = 3 then 1 else if a = 4 then 2 else 0)).flatMap fun key => (List.range (2 * (D.comb 0).shape.count + 2)).map fun j =>
      .data (D.entries 0 (j / 2)) (spread D.form.limbs (72 + key * t.2.1 + (D.comb 0).at'.getD (j / 2) 0) (D.entries 0 (j / 2)) (j % 2)) (300 + 100 * key + j)

def whole (r : Run) (i id : Nat) : Sum :=
  ⟨s!"fastp_run{i}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (r.nArg + 17), false⟩, ⟨8, 8 * (1 + cellsOf r.out + r.memOut.length), true⟩], false, false, id, none⟩

/-- A line: the name of the word function, the C function, over, ret, and the parameters: iN, oN, xN words that are read, written or both;
IN, ON bytes; =K the object of parameter K; w a word; #N this integer. -/
def parseJob (id : Nat) (ws : List String) : Sum := Id.run do
  let f :: ps := ws | return default
  let mut objs : Array Sym.Shape := #[]
  let mut place : Array Nat := #[]
  let mut out : Array Param := #[]
  for p in ps.filter (!["over", "ret"].contains ·) do
    let (c, n) := (p.front, (p.drop 1).toString.toNat?.getD 0)
    if c == 'w' then out := out.push .word; place := place.push 0
    else if c == '#' then out := out.push (.num n); place := place.push 0
    else if c == '=' then out := out.push (.arr place[n]! true false); place := place.push place[n]!
    else
      let ew := if c.isUpper then 1 else 8
      out := out.push (.arr objs.size (c.toLower != 'o') (c.toLower != 'i')); place := place.push objs.size
      objs := objs.push ⟨ew, ew * n, c.toLower != 'i'⟩
  return ⟨f, out.toList, objs.toList, ps.contains "over", ps.contains "ret", id, none⟩

def parseJobs (text : String) : List String × List Job :=
  let lines := ((text.splitOn "\n").map fun l => (l.splitOn " ").filter (· != "")).filter (!·.isEmpty)
  let names := (lines.map (·.head!)).eraseDups
  (names, lines.map fun l => ⟨parseJob (names.idxOf l.head!) l.tail, []⟩)

def rules : List Rule := smallRules ++ smallRules.map fun r => { r with name := "p384.c:" ++ r.name }
def base (P : Program) : Base := ⟨P.funcs, globsOf P.data 0, rules, 1000000⟩

def fixArgs (n : Nat) (fixed : List (Nat × Isa.W)) : List Word.Arg :=
  (List.range n).map fun i => Isa.Sym.whole (((fixed.lookup i).map .c).getD (.n i))

/-- The functions agree where these inputs are these constants. -/
def tie (t : Isa.Sym.Trie Isa.Fn) (f g : Isa.Fn) (fixed : List (Nat × Isa.W)) : Bool :=
  f.nIn == g.nIn && Word.sameAt false t 40 f g (Word.deadOf f) (Word.deadOf g) f.nIn (fixArgs f.nIn fixed)

/-- The same for a function that stores words with every other bit flipped. -/
def tieUnder (t : Isa.Sym.Trie Isa.Fn) (f g : Isa.Fn) (fixed : List (Nat × Isa.W)) : Bool :=
  ((Word.flatten t 40 f).bind (unveil 0x5555555555555555)).any (tie t · g fixed)

/-- The judge of a unit on bits, by its name. -/
def judge (L size neg : Nat) (name : String) : Option Judge :=
  match name.splitOn "_" with
  | ["load", n] => some (.load ((List.range n.toNat!).map (·, 0)))
  | ["fetch", k] => some (.look ([0, 1].map fun h => ⟨h * L, 2 * L * k.toNat!, 0, k.toNat!, spread L 0 k.toNat! h, none, 16⟩))
  | ["store"] => some (.store 9 (List.range 9) size ((List.range size).map fun j => (j, j, 1)))
  | ["four", c, lo, top, j] => some (.digits (List.range (if c = "1" then top.toNat! / 64 + 1 else 9)) c.toNat! lo.toNat! top.toNat! [(0, j.toNat!, min 4 (c.toNat! - j.toNat!))] (some true))
  | ["scan", k] => some (.look [⟨0, L * k.toNat!, 0, k.toNat!, List.range (L * k.toNat!), none, 33⟩])
  | ["flip"] => some (.sign L 0 (List.range L) neg 0 16)
  | _ => none

def width (T : Word.Table) (i : Nat) : Nat := ((fnAt T i).map (·.outs.length)).getD 0
def lanesOf (bases : List (Nat × List Lane)) (i : Nat) : List Lane := (bases.lookup i).getD []
def means (T : Word.Table) (S : Scans) (bases : List (Nat × List Lane)) (judges : List (Option Judge)) (i : Nat) : List Lane :=
  match judges[i]?.join, fnAt T i with
  | some j, some f => ((j.test (width T) (lanesOf bases) S (Word.pickTable (fun _ => true) T 0) f).map (·.1)).getD []
  | _, _ => lanesOf bases i

/-- The numbers of functions that polish knows: failed, status, the lowest byte, the identity on a table, and scan on such a table with its words. -/
structure Aids where
  (failed status byte table scan words load mark : Nat)      -- load + n reads n bytes

def markFn : Isa.Fn := ⟨9, [], [.n 0, .n 1, .n 2, .n 3, .c 1, .n 5, .n 6, .n 7, .n 8]⟩
/-- Where a 1 follows four words of a number of 32 bytes, the nine words are results of mark; of no bytes, constants (a search). -/
def marks (z : Aids) (g : Isa.Fn) : Isa.Fn := Id.run do
  let mut place : Array Nat := Array.range g.nIn
  let mut (next, out) := (g.nIn, #[])
  let mut to : Std.HashMap Nat (List Isa.Atom) := {}
  for s in g.body do
    let move : Isa.Atom → Isa.Atom := fun | .n i => .n place[i]! | a => a
    let mut t : Isa.Stmt := match s with
      | .op o a b c => .op o (move a) (move b) (move c)
      | .cat l => .cat (l.map fun x => { x with src := move x.src })
      | .sel x l => .sel (move x) (l.map move)
      | .app f l k => .app f (l.map move) k
      | .assert a => .assert (move a)
    if let .app f l k := t then if !to.isEmpty then
      let mut a := l.toArray
      for j in [0:a.size - 8] do
        if let (.n i, .c 1) := (a[j]!, a[j + 4]!) then if let some v := to[i]? then for (x, e) in v.zipIdx do a := a.set! (j + e) x
      t := .app f a.toList k
    out := out.push t
    place := place ++ Array.range' next s.width
    next := next + s.width
    if let .app f _ 9 := t then
      if f == z.load then to := to.insert (next - 9) [.c 0, .c 0, .c 0, .c 0, .c 1, .c 0, .c 0, .c 0, .c 0]
      if f == z.load + 32 then
        out := out.push (.app z.mark ((List.range' (next - 9) 9).map .n) 9); to := to.insert (next - 9) ((List.range' next 9).map .n); next := next + 9
  return ⟨g.nIn, out.toList, g.outs.map fun | .n i => .n place[i]! | a => a⟩

/-- The lowest bit of the complement of a result, or of what failed gives, becomes a call of status, the byte of the key one of byte; tables that are not inputs pass through table (a search). -/
def polish (z : Aids) (g : Isa.Fn) : Isa.Fn := marks z <| Id.run do
  let mut seen : Std.HashMap Nat Nat := {}
  let mut tables : Std.HashMap Nat Nat := {}
  let mut words : Std.HashSet Nat := {}
  let mut place : Array Nat := Array.range g.nIn
  let mut (next, out) := if g.body.contains (.cat [⟨.n 63, 0, 8⟩]) then (g.nIn + 1, #[Isa.Stmt.app z.byte [.n 63] 1]) else (g.nIn, #[])
  for s in g.body do
    let move : Isa.Atom → Isa.Atom := fun | .n i => .n place[i]! | a => a
    let mut t : Isa.Stmt := match s with
      | .op o a b c => .op o (move a) (move b) (move c)
      | .cat l => .cat (l.map fun x => { x with src := move x.src })
      | .sel x l => .sel (move x) (l.map move)
      | .app f l k => .app f (l.map move) k
      | .assert a => .assert (move a)
    if let .app f [a] 1 := t then if f == z.failed then out := out.push (.app z.status [a] 1); seen := seen.insert (next + 1) next; next := next + 1
    if let .app _ _ 1 := t then words := words.insert next
    if let .op .xor a@(.n j) (.c c) _ := t then if c == -1 && words.contains j then out := out.push (.app z.status [a] 1); seen := seen.insert (next + 1) next; next := next + 1
    if let .cat [⟨.n r, 0, 1⟩] := t then if let some k := seen[r]? then place := place.push k; continue
    if let .cat [⟨.n 63, 0, 8⟩] := t then place := place.push g.nIn; continue
    if let .app f l@(.n i :: _) k := t then
      if f == z.scan && g.nIn ≤ i then
        if !tables.contains i then
          out := out.push (.app z.table (l.take z.words) z.words); tables := tables.insert i next; next := next + z.words
        t := .app f ((List.range' tables[i]! z.words).map .n ++ l.drop z.words) k
    out := out.push t
    place := place ++ Array.range' next s.width
    next := next + s.width
  return ⟨g.nIn, out.toList, g.outs.map fun | .n i => .n place[i]! | a => a⟩

/-- Words that are made of the bytes of string h become results of a call of load (a search, for calls in which load is not taken by its summary). -/
def loads (z : Aids) (size : Nat → Nat) (g : Isa.Fn) : Isa.Fn := Id.run do
  let which : Isa.Stmt → Option (Nat × Nat) := fun
    | .cat l@(⟨.n i, lo, 8⟩ :: _) => if l.all (fun | ⟨.n j, _, 8⟩ => j < 63 && j / 9 == i / 9 | _ => false) then some (i / 9, (size (i / 9) - 1 - (8 * (i % 9) + lo / 8)) / 8) else none
    | _ => none
  let used := (g.body.filterMap which).map (·.1) |>.eraseDups
  let mut (next, out) := (g.nIn, #[])
  let mut first : Array Nat := .replicate 7 0
  for h in used do
    out := out ++ ((List.range (size h)).map fun j => Isa.Stmt.cat [⟨.n (9 * h + j / 8), 8 * (j % 8), 8⟩]) |>.push (.app (z.load + size h) ((List.range' next (size h)).map .n) 9)
    first := first.set! h (next + size h); next := next + size h + 9
  let mut place : Array Nat := Array.range g.nIn
  for s in g.body do
    let move : Isa.Atom → Isa.Atom := fun | .n i => .n place[i]! | a => a
    if let some (h, i) := which s then place := place.push (first[h]! + i); continue
    out := out.push (match s with
      | .op o a b c => .op o (move a) (move b) (move c)
      | .cat l => .cat (l.map fun x => { x with src := move x.src })
      | .sel x l => .sel (move x) (l.map move)
      | .app f l k => .app f ((l.map move).foldl (fun (r : Array Isa.Atom) a => match a, r.back? with
          | .c 0, some (.n i) => if used.any fun h => first[h]! ≤ i && i < first[h]! + 8 then r.push (.n (i + 1)) else r.push a
          | _, _ => r.push a) #[]).toList k
      | .assert a => .assert (move a))
    place := place ++ Array.range' next s.width
    next := next + s.width
  return ⟨g.nIn, out.toList, g.outs.map fun | .n i => .n place[i]! | a => a⟩

/-- The last result comes behind the first t. -/
def statusFirst (t : Nat) (g : Isa.Fn) : Option Isa.Fn :=
  if t < g.outs.length then some { g with outs := g.outs.take t ++ g.outs.getLastD (.c 0) :: (g.outs.drop t).dropLast } else none

def calls (T : Word.Table) (g : Isa.Fn) : Bool := g.body.all fun | .app f _ k => k == width T f | _ => true

def allMeans (T : Word.Table) (S : Scans) (bases : List (Nat × List Lane)) (judges : List (Option Judge)) : Array (List Lane) :=
  ((List.range T.length).map (means T S bases judges)).toArray

/-- The units compute the functions of T. -/
def unitsOk (P : Program) (T : Word.Table) (jobs : List Job) : Bool := Word.wfTable 0 T && checkJobs (base P) T [] jobs

def sizes (D : Dump) (a n : Nat) : Option (Nat → Nat) := if 3 ≤ a then some fun h => if h = 2 then n else if a = 5 ∧ h = 5 then 32 else D.form.size else none

/-- The constant data, a curve of zeros and a work area that holds nothing. -/
def fresh (P : Program) : Mem := Taint.laidOut P [Taint.object (8 * curveWords) true [], ⟨.replicate (8 * workWords) .unset, true, 8, none⟩]
def initArgs (P : Program) (bits cpu : Nat) : List Edge.Val := [.ptr ⟨P.data.length, 0, 8 * curveWords, 0⟩, .ptr ⟨P.data.length + 1, 0, 8 * workWords, 0⟩, .int bits, .int cpu]
def begins (P : Program) (m : Mem) (l : List Nat) : Bool := l.zipIdx.all fun x => Edge.decode (m.read ⟨P.data.length, 0, 8 * curveWords, 8 * x.2⟩ 8) == some (.int x.1)

/-- Run i from a memory that is given whole, and shown whole at the end. -/
def wholly (r : Run) : Run :=
  let known := (r.consts.map (·.1) ++ r.memIn).foldl (fun b i => b ||| 1 <<< i) 0
  { r with memIn := r.memIn ++ (List.range memoryWords).filter (!known.testBit ·), memOut := List.range memoryWords }

def clearsOk (P : Program) (T : Word.Table) (jobs : List Job) (set : Nat) (r : Run) (i : Nat) : Bool :=
  unitsOk P T jobs && (pathFn (pathEnv P rules (jobs.map (·.sum)) (whole r i 0) []) (whole r i 0) 1000000).any fun g =>
    let outs := g.outs.drop (1 + cellsOf r.out)
    let cells := r.memIn.toArray
    outs.length == memoryWords && r.memIn.length ≤ g.nIn && Word.sameFn (Word.pickTable (· == set) T 0) 1 { g with outs } ⟨g.nIn, [], outs.zipIdx.map fun
      | (.n j, k) => if fieldAt ≤ k && cells[j]? == some k then .n j else .c 0
      | _ => .c 0⟩

/-- The output as it was, and the status 1. -/
def untouched (D : Dump) (a : Nat) : Isa.Fn :=
  let t := tableWords D a
  let (first, bytes) := (72 + t.1 + t.2.1 + t.2.2, outBytes D.form.size a)
  ⟨first + (17 + givenWords), (List.range (cellsOf bytes)).map fun j => .cat [⟨.n (first + j), 0, 8 * min 8 (bytes - 8 * j)⟩], (List.range' (first + (17 + givenWords)) (cellsOf bytes)).map .n ++ [.c 1]⟩
def refusesOk (P : Program) (D : Dump) (a n : Nat) : Bool := (pathFn (pathEnv P rules [] (entry D a n) []) (entry D a n) 1000000).any (Word.sameFn .nil 0 · (untouched D a))

/-- Whether a node depends on the first k inputs -/
def reach (t : Array Bool) (s : Isa.Stmt) : Array Bool := t ++ Array.replicate s.width (s.atoms.any fun | .n i => t.getD i true | _ => false)
def reached (k : Nat) (g : Isa.Fn) : Array Bool := g.body.foldl reach ((Array.range g.nIn).map (· < k))

def without (P : Program) (f : String) : Program := { P with funcs := P.funcs.filter (·.1 != f) }
def secrets (D : Dump) : List Nat := (List.range D.programs.length).filter fun i => (D.run i).secret

/-- These calls end. -/
def ends (P : Program) (T : Word.Table) (jobs : List Job) (l : List Sum) : Bool :=
  unitsOk P T jobs && l.all fun u => (pathFn (pathEnv P rules (jobs.map (·.sum)) u []) u 1000000).isSome

def plan (P : Program) (far : List String) (entries : List (String × List Nat)) (fixed : List String) : Q.Plan :=
  (Q.find P far fixed (fun f n => if n == 16 && (f == "" || f == "curve.c:digest_of") || n == 200 && f == "fastp_sign8" then some (.ptr .all) else if n == 8 * peerWords then some (.ptr (.range (8 * peerTables) 8)) else none) entries []).1
def quietBy (K : Q.Plan) (P : Program) (far : List String) (entries : List (String × List Nat)) (fixed : List String) : Bool :=
  K.ok P && K.far == far.map Q.key && K.fixed == fixed.map Q.key && entries.all fun e => K.enters P e.1 e.2
/-- For tests. -/
def quiet (P : Program) (far : List String) (entries : List (String × List Nat)) (fixed := far) : Bool := quietBy (plan P far entries fixed) P far entries fixed

end NistP.Small.Text
