import NistP.Small.Check.Llvm
import NistP.Small.Check.Prep
/-! # The crate on the flat memory: how it meets the machine, its small functions on numbers, and the caller (part of the statements) -/
namespace NistP.Small.Rust
open NistP.Edge NistP.Small.Llvm NistP.Small.Text

def q (s : String) : String := "@\"fastp::" ++ s ++ "\""

/-- Functions that are run on copies of their arguments, in a memory of their own: n words out or in, bytes with their number behind, or a word. -/
inductive Kind | out (n : Nat) | words (n : Nat) | bytes | word
def pure' : List (String × List Kind) :=
  [("modulus::add", [.out 9, .words 9, .words 9]), ("modulus::sub", [.out 10, .words 9, .words 9]), ("modulus::in_range", [.words 9, .words 9]), ("modulus::reduce", [.out 9, .words 9, .words 9]),
   ("modulus::from_bytes", [.out 9, .bytes, .word]), ("curve::shift_right", [.out 9, .words 9, .word]), ("curve::is_zero", [.words 9])]
def places : List Kind → List Code → List Code
  | .word :: l, a :: r => a :: places l r
  | _ :: l, a :: o :: r => at' a o :: places l r
  | _, _ => []
/-- The objects are read or written by way of these pointers. -/
def uses : List Kind → List Code → Code
  | .word :: l, _ :: r => uses l r
  | .out n :: l, a :: o :: r => .seq (flat ".use" [a, o, k (8 * n), k 1]) (uses l r)
  | .words n :: l, a :: o :: r => .seq (flat ".use" [a, o, k (8 * n), k 0]) (uses l r)
  | .bytes :: l, a :: o :: r => .seq (flat ".use" [a, o, r.headD .stop, k 0]) (uses l r)
  | _, _ => .unset
def fresh (n : Nat) : List Code := [.store 8 (cell (k 0)) (k n), .store 8 (cell (k 1)) (k (8 * (32 + room))), .store 8 (cell (k 2)) (k 0)]
def apart (n : Nat) (f : String) (l : List Kind) (aliases := false) : List (String × Func) :=
  let p := l.length
  let size (x : Kind × Nat) : Code := match x.1 with | .out n | .words n => k (8 * n) | _ => .get (3 + x.2)
  let copies (x : Kind × Nat) : List Code := match x.1 with
    | .word => []
    | .out _ => [.set (2 + p + x.2) (flat "fastp_born" [size x, k 0])]
    | c => [.set (2 + p + x.2) (flat "fastp_born" [size x, k (if c matches .bytes then 1 else 0)]), .copy false (flat "fastp_at" [.get (2 + p + x.2)]) (.get (2 + x.2)) (size x)]
  let alone := if aliases && l.head? matches some (.out _) then (l.zipIdx.tail.filter (!·.1 matches .word)).map fun x => .apart (.get 2) (size (l.headD .word, 0)) (.get (2 + x.2)) (size x) else []
  let run := flat (q f) (l.zipIdx.flatMap fun x => if x.1 matches .word then [.get (2 + x.2)] else [.get (2 + p + x.2), k 0])
  let body := match l with
    | .out m :: _ => [run, .copy false (.get 2) (flat "fastp_at" [.get (2 + p)]) (k (8 * m))]
    | _ => [.ret run]
  let go := calls (f ++ "'") (.get p :: .get (p + 1) :: (List.range p).map .get)
  [(f ++ "'", ⟨2 + p, 2 + 2 * p, seqs (alone ++ fresh n ++ l.zipIdx.flatMap copies ++ body)⟩),
   (f, ⟨p, p + 2, .scope p (k (8 * (32 + room + 1024))) 8 (.scope (p + 1) (k 1024) 1 (if l.head? matches some (.out _) then go else .ret go))⟩)]

/-- The function has these parameters, its output has this size, it only reads the other objects, and its result is one number at most. -/
def fits (lowered : String) (g : String × List Kind) : Bool :=
  ((lowered.splitOn "\n").find? fun l => l.startsWith "define" && (tokens l).contains (q g.1)).any fun l =>
    let t := type {} 9 (toType 99 (tokens l).tail)
    let ps := (group t.2.tail.tail).1
    (t.1 == .void || t.1 matches .int _) && t.1.bits ≤ 64 && ps.length == g.2.length && (ps.zip g.2).all fun
      | (p, .out n) => p.head? == some "ptr" && ["sret", "(", "[", toString (8 * n), "x", "i8", "]"].isPrefixOf (p.dropWhile (· != "sret"))
      | (p, .word) => p.head? == some "i64"
      | (p, _) => p.head? == some "ptr" && p.contains "noalias" && p.contains "readonly"

/-- Copies have other addresses.  So in these functions and all that they call, addresses are compared with null, or compared or subtracted within one
object (else the run is stuck); a text with another use of an address as a number, or with a call through a pointer, is refused. -/
def blind (lowered : String) (roots : List String) : String := Id.run do
  let mut parts : Array (String × Array (String × List String)) := #[("", #[])]
  for l in lowered.splitOn "\n" do
    let t := tokens l
    if t.head? == some "define" then parts := parts.push ((t.find? (·.front == '@')).getD "", #[])
    parts := parts.modify (parts.size - 1) fun p => (p.1, p.2.push (l, t))
  let mut seen := roots
  for _ in parts do
    let more := (parts.toList.filter (seen.contains ·.1)).flatMap fun p => p.2.toList.flatMap fun l => if l.2.head?.any (·.front == '@') then [] else l.2.filter fun x => x.front == '@' && !seen.contains x && parts.any (·.1 == x)
    if more.isEmpty then break
    seen := seen ++ more.eraseDups
  let mut out := #["declare void @.together(ptr, ptr)"]
  for (f, lines) in parts do
    let ints := lines.toList.filterMap fun l => match l.2 with | [x, "=", "ptrtoint", "ptr", a, "to", "i64"] => some (x, a) | _ => none
    for (l, t) in lines do
      if seen.contains f then
        let together (a b : String) := s!"  call void @.together(ptr {a}, ptr {b})"
        match t.filter (!["nuw", "nsw", "samesign"].contains ·) with
        | [_, "=", "ptrtoint", "ptr", _, "to", "i64"] | [_, "=", "icmp", _, "ptr", _, ",", "null"] => pure ()
        | [_, "=", "icmp", _, "ptr", a, ",", b] => out := out.push (together a b)
        | [_, "=", "icmp", "eq", "i64", _, ",", "0"] => pure ()
        | t => match t, ints.lookup (t.getD 4 ""), ints.lookup (t.getD 6 "") with
          | [_, "=", "sub", "i64", _, ",", _], some a, some b => out := out.push (together a b)
          | _, _, _ => if t.contains "ptrtoint" || t.any (fun x => (ints.lookup x).isSome) || t.contains "icmp" && t.contains "ptr" ||
              t.contains "call" && (t.zip t.tail).any (fun x => x.1.front == '%' && x.2 == "(") then return ""
      out := out.push l
  return "\n".intercalate out.toList
def together : List Code → Code
  | [a, o, b, p] => must (b64 .eq (b64 .shr (b64 .xor (b64 .add a o) (b64 .add b p)) (k 32)) (k 0))
  | _ => .stop

/-- By its type the memory that a machine is given lies on a cache line. -/
def aligned (lowered : String) : Bool := (lowered.splitOn "\n").any fun l => l.startsWith "define" &&
  ["align", "64"].isPrefixOf (((group (((tokens l).dropWhile (· != q "arch::assembly::machine")).drop 2)).1.getD 3 []).dropWhile (· != "align"))

/-- adc and sbb are called by way of a function that is also given the place of the carry. -/
def carries : List (String × Func) := ["adc", "sbb"].map fun f => (f, ⟨8, 8, .ret (.call (.get 7) (([3, 4, 0, 1, 5, 6].map .get).foldr .arg .nil))⟩)

/-- drain writes zeros below the stack pointer, where no object lies; clear_x18 writes a register. -/
def empty : List String := ["\".rept 64; mov qword ptr [rsp - 8], 0; .endr\"\"~{memory}\"", "\"mov x18, xzr\"\"=&{w18},~{memory}\""]
/-- The machine gets places, each cut to the length of the slice that machine was given; lower.py has given the symbol of the machine a body that calls machine_field.  The machine for public numbers has a name of its own. -/
def views (version field symbol : String) (copies : Bool) (caller f : String) : Option (List Code → Code) :=
  let len (i : Nat) := Code.load 8 (cell (k (16 + i)))
  let cut (a o n : Code) := Code.ite n (.narrow (at' a o) n) (k 0)
  if f == q "arch::assembly::machine" then some fun l => match l with
    | [_, _, _, p, _, _, _, _, t, i, o, _, _, n] => seqs (([b64 .mul p (k 8), b64 .mul t (k 8), .load 8 (at' i (b64 .add o (k 8))), .load 8 (at' i (b64 .add o (k 24))), n].zipIdx.map
        fun x => .store 8 (cell (k (16 + x.2))) x.1) ++ [.store 8 (cell (k 21)) (k 1), flat f l])
    | _ => .stop
  else if let some symbol := [(field, symbol), ("open384", "fastp_run_open384")].findSome? fun x => if f == s!"@machine_{x.1}" && caller == s!"@rust_{version}_fastp_run_{x.1}" then some x.2 else none then some fun
    | [p, p', m, m', t, t', a, a', b, b', o, o'] => .seq (seqs (must (len 5) :: .store 8 (cell (k 21)) (k 0) :: [(p, p', len 0, 0), (m, m', k (8 * memoryWords), 1), (t, t', len 1, 0), (a, a', len 2, 0), (b, b', len 3, 0), (o, o', len 4, 1)].map
        fun x => flat ".use" [x.1, x.2.1, x.2.2.1, k x.2.2.2])) <| calls symbol [cut p p' (len 0), .seq (must (b64 .eq (b64 .and (Llvm.join [m, m']) (k 63)) (k 0))) (cut m m' (k (8 * memoryWords))), cut t t' (len 1), cut a a' (len 2), cut b b' (len 3), cut o o' (len 4)]
    | _ => .stop
  else if let some g := ["arch::adc", "other::adc", "arch::sbb", "other::sbb"].find? (q · == f && (caller == q "modulus::add" || !caller.startsWith "@\"fastp::modulus")) then some fun
    | [x, y, c, o] => calls (g.takeEnd 3).toString [x, y, at' c o, W, B, c, o, .fn f]
    | _ => .stop
  else if f == "@.together" then some together
  else if empty.contains f then some fun _ => .store 8 (cell (k 3)) (k 0)
  else if f.endsWith "___rust_dealloc" then some fun _ => .unset
  else (pure'.find? (copies && q ·.1 == f)).map fun g l => .seq (uses g.2 l) (calls (if g.1 == "modulus::from_bytes" then g.1 ++ " a copy" else g.1) (places g.2 l))

/-- The text that BASE loads stands as n words of zeros. -/
def texted (n : Nat) (lowered : String) : String := "\n".intercalate ((lowered.splitOn "\n").map fun l => match l.splitOn " = external " with
  | [x, _] => if x.endsWith "fastp_text384" || x.endsWith "fastp_text521" then s!"{x} = internal constant [{n} x i64] zeroinitializer, align 8" else l
  | _ => l)

/-- The caller in C.  Its first two constants keep the places of those of the crate. -/
def inC (heads : List (String × String)) (driver : String) : Program :=
  C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED !__has_feature(safe_stack)") (("driver.c", "static const unsigned long fastp_place[1] = {0}, fastp_second[1] = {0};\n" ++ driver) :: heads) 1
def placed (D : Program) : Bool := D.data.take 2 == .replicate 2 (8, [.val 8 (.int 0)])

/-- Calls of symbol come after fastp_paced on W[22], if paced, and are also given W, if more. -/
def counting (symbol : String) (paced more : Bool) : Code → Code
  | .call (.fn f) l@(.arg _ (.arg m _)) => if f != symbol then .call (.fn f) l else
    .seq (if paced then calls "fastp_paced" [cell (k 22), m] else .unset) (.call (.fn f) (if more then append l else l))
  | .seq a b => .seq (counting symbol paced more a) (counting symbol paced more b)
  | .ite c a b => .ite c (counting symbol paced more a) (counting symbol paced more b)
  | .loop a b => .loop (counting symbol paced more a) b
  | .set x a => .set x (counting symbol paced more a)
  | .ret a => .ret (counting symbol paced more a)
  | c => c
where append : Code → Code
  | .arg a r => .arg a (append r)
  | _ => .arg W .nil
/-- As the driver D asks: it has fastp_paced, or its symbol has seven parameters. -/
def counted (D : Program) (symbol : String) (l : List (String × Func)) : List (String × Func) :=
  l.map fun f => (f.1, { f.2 with body := counting symbol (D.funcs.lookup "fastp_paced").isSome ((D.funcs.lookup symbol).any (·.params == 7)) f.2.body })

/-- The crate as lowered, with a caller and what stands for the machine in C, which is given the number of objects among the constants. -/
def program (lowered _arch field symbol : String) (heads : List (String × String)) (driver : Nat → String) (junk := 0) (aliases := false) : Program :=
  let seen := blind lowered (pure'.map (q ·.1))
  let (P, n, _) := Llvm.read seen 0 (views "0_1_0" field symbol (junk < 256)) false junk aliases
  let D := inC heads (driver n)
  if !(placed D && pure'.all (fits lowered) && (field == "" || aligned lowered)) then ⟨[], []⟩ else
  ⟨P.funcs.take helpers ++ carries ++ pure'.flatMap (fun g => apart n g.1 g.2 aliases) ++ [("modulus::from_bytes a copy", ⟨3, 5, .scope 3 (.get 2) 1 (.seq (upto 4 (.get 2) (.store 1 (.step 1 (u 64) (.get 3) (.get 4)) (.load 1 (.step 1 (u 64) (.get 1) (.get 4))))) (calls "modulus::from_bytes" [.get 0, .get 3, .get 2]))⟩), ("fastp_bytes", ⟨3, 3, .ret (flat "fastp_at" [.get 2])⟩), ("fastp_rust", ⟨9, 9, .ret (.ite (.get 2) (flat "@call66" (.get 3 :: k 0 :: [4, 5, 6, 7, 8].map .get)) (flat "@call48" (.get 3 :: k 0 :: [4, 5, 6, 7, 8].map .get)))⟩)] ++
    D.funcs ++ counted D symbol (P.funcs.drop helpers), P.data ++ D.data.drop 2⟩

/-- The words of the work area are counted in this order: the tables of a point seen once, the memory and the others.  First word there and here, and number. -/
def stretches : List (Nat × Nat × Nat) := let (n, m) := (onceWords, onceWords + memoryWords); [(0, 0, n), (n, n, memoryWords), (m, m, workSize - m)]
def toWork (x : String) : String := ", ".intercalate (stretches.map fun s => s!"copy(fastp_at(W, B, w + {8 * s.1}), {x} + {s.2.1}, {s.2.2})")
def ofWork (x : String) : String := ", ".intercalate (stretches.map fun s => s!"copy({x} + {s.2.1}, fastp_at(W, B, w + {8 * s.1}), {s.2.2})")

/-- The objects of driver.rs: the words of the curve first, pad words behind a cache line; the curve; the work area; the caller's words, skew words behind a cache line; the strings. -/
def layout (size objects digest bytes pad skew words : Nat) : String :=
  s!"  uint64_t W[{32 + room + 8 + curveRoom + ownWords + workSize + 8 + keyRoom + 16384}];
  uint8_t B[{4096 + digest}];
  W[0] = {objects}, W[1] = {8 * (32 + room)}, W[2] = 0, W[22] = 0;
  uint64_t store = fastp_born(W, B, {8 * (pad + curveRoom)}, 0), c = fastp_born(W, B, {8 * ownWords}, 0), w = fastp_born(W, B, {8 * workSize}, 0), words = fastp_born(W, B, {8 * (skew + words)}, 0), g = fastp_born(W, B, 72, 0);
  uint64_t d = fastp_born(W, B, {size}, 1), k = fastp_born(W, B, {size}, 1), digest = fastp_born(W, B, {digest}, 1), point = fastp_born(W, B, {2 * size}, 1), signature = fastp_born(W, B, {2 * size}, 1), o = fastp_born(W, B, {bytes}, 1);
  uint64_t *given = fastp_at(W, B, g);
  given[0] = c, given[1] = w, given[2] = d, given[3] = k, given[4] = digest, given[5] = point, given[6] = signature, given[7] = o, given[8] = words + {8 * skew};\n"
def declared : String := Text.packing ++ "uint64_t fastp_born(uint64_t *W, uint8_t *B, uint64_t size, uint64_t kind);
uint64_t *fastp_at(uint64_t *W, uint8_t *B, uint64_t address);
uint8_t *fastp_bytes(uint64_t *W, uint8_t *B, uint64_t address);
uint64_t fastp_rust(uint64_t *W, uint8_t *B, uint64_t wide, uint64_t given, uint64_t a, uint64_t n, uint64_t room, uint64_t start, uint64_t valid);\n"

/-- The words of all programs; the words from there to the next cache line are not known. -/
def used (D : Dump) : Nat := (D.programs.map (·.length)).sum

/-- n words at an address get words from in + at' on, again and again. -/
def unknown (address : String) (n at' : Nat) : String :=
  s!"  for (int j = 0; j < {n}; j += {workSize}) copy(fastp_at(W, B, {address}) + j, in + {at'}, {n} - j < {workSize} ? {n} - j : {workSize});\n"

/-- As Text.caller: function a with a digest of n bytes, on the curve with the words curve, whose store begins with the words programs.  A key or peer has more words than it needs; the spare ones, and all that the call is not given of the store, are not known. -/
def caller (D : Dump) (curve programs : List Nat) (pad skew a n : Nat) (shown := false) (objects : Nat) (more := 0) : String :=
  let size := D.form.size
  let t := tableWords D a
  let all := t.1 + t.2.1 + t.2.2
  let bytes := outBytes size a
  let (words, start) := (more + if a = 5 then peerRoom else keyRoom, (8 - skew) % 8)
  let (first, spare, gap) := (pad + (8 - pad) % 8, 89 + all + workSize, (8 - D.words 0 % 8) % 8)
  declared ++ array "curve_words" curve ++ array "programs" programs ++ s!"int fastp_call{a}_{n}(const uint64_t *in, uint64_t *out) \{
{layout size objects n bytes pad skew words}
  uint8_t made[136] = \{0}, *p = fastp_bytes(W, B, point), *s = fastp_bytes(W, B, signature), *own = fastp_bytes(W, B, o);
  uint64_t *tables = fastp_at(W, B, words + {8 * skew}), *base = fastp_at(W, B, store + {8 * first});
{unknown "store" (pad + curveRoom) (89 + all)}{unknown "words" (skew + words) (89 + all)}  unpack(own, in + {72 + all}, {bytes}), {toWork s!"in + {89 + all}"};
  unpack(fastp_bytes(W, B, d), in, {size}), unpack(fastp_bytes(W, B, k), in + 9, {size}), unpack(fastp_bytes(W, B, digest), in + 18, {min n 72});
  unpack(fastp_bytes(W, B, digest + {min n 72}), in + {spare + 16}, {min (n - 72) 128}), unpack(fastp_bytes(W, B, digest + {min n 200}), in + {89 + all}, {n - 200});
  unpack(p, in + 27, {size}), unpack(p + {size}, in + 36, {size}), unpack(s, in + 45, {size}), unpack(s + {size}, in + 54, {size});
  copy(fastp_at(W, B, c), curve_words, {ownWords}), copy(base, programs, {used D}), copy(base + {used D}, in + {spare + 40}, {programs.length - used D});
  copy(base + {programs.length}, in + {72 + t.1}, {t.2.1}), copy(base + {programs.length + D.words 0}, in + {spare + 48}, {gap});
  copy(tables, in + {spare}, {start}), copy(tables + {words - more - 7 + start}, in + {spare + 64}, {more + 7 - start});
  copy({if a = 5 then s!"tables + {start}" else s!"base + {programs.length + D.words 0 + gap}"}, in + 72, {t.1});
  copy(tables + {start}, in + {72 + t.1 + t.2.1}, {t.2.2});
  if ({a} == 5) for (int i = 0; i < 32; i++) tables[{start + peerTables + 3} - i / 8] = (i % 8 ? tables[{start + peerTables + 3} - i / 8] << 8 : 0) | s[i]; /* the seed as a number */
  int status = (int)fastp_rust(W, B, {size / 66}, g, {a}, {n}u, {words}, {start}, in[63]);
  for (int i = 0; i < {bytes}; i++) made[i] = own[i];
  for (int i = 0; i < {cellsOf bytes}; i++) out[i] = packed(made + 8 * i);
  if ({shown.toNat}) {ofWork s!"out + {cellsOf bytes}"}, __builtin_memset(out + {cellsOf bytes + workSize}, 0, {8 * (givenWords - workSize)});
  return status;
}\n"

/-- prepare_key (0) or prepare_peer (3), in the form of Prep.entry. -/
def preparer (D : Dump) (curve programs : List Nat) (pad skew i : Nat) (objects : Nat) (more := 0) : String :=
  let size := D.form.size
  let (n, words, start) := (Seam.words D i, more + if i = 3 then peerRoom else keyRoom, (8 - skew) % 8)
  declared ++ array "curve_words" curve ++ array "programs" programs ++ s!"int fastp_prepare{i}(const uint64_t *in, uint64_t *out) \{
{layout size objects 0 (2 * size) pad skew words}
  uint8_t made[136] = \{0}, *p = fastp_bytes(W, B, point), *own = fastp_bytes(W, B, o);
  uint64_t *tables = fastp_at(W, B, words + {8 * skew});
{unknown "store" (pad + curveRoom) (36 + n)}{unknown "words" (skew + words) (36 + n)}  unpack(p, in, {size}), unpack(p + {size}, in + 9, {size}), unpack(fastp_bytes(W, B, signature), in + {Prep.seedAt D i}, 32);
  copy(tables, in + 18, {min words (n + 18)}), {toWork s!"in + {36 + n}"};
  copy(fastp_at(W, B, c), curve_words, {ownWords}), copy(fastp_at(W, B, store + {8 * (pad + (8 - pad) % 8)}), programs, {used D});
  copy(fastp_at(W, B, store + {8 * (pad + (8 - pad) % 8 + used D)}), in + {36 + n + workSize}, 484);
  int status = (int)fastp_rust(W, B, {size / 66}, g, {6 + min i 1}, 0, {words}, {start}, 0);
  for (int j = 0; j < {2 * size}; j++) made[j] = {i} && j < 32 ? (uint8_t)(tables[{start + peerTables + 3} - j / 8] >> (56 - j % 8 * 8)) : own[j];
  copy(out, tables + {start}, {n});
  for (int j = 0; j < 17; j++) out[{n} + j] = packed(made + 8 * j);
  out[{n + 17}] = !status;
  return status;
}\n"

/-- Curve::new on zeros, with a machine that only clears T3; the results are the status, the curve and its store from the cache line on. -/
def maker (size cpu pad : Nat) (symbol : String) (objects : Nat) : String :=
  declared ++ s!"int fastp_new(uint64_t *out) \{
{layout size objects 0 0 pad 0 0}
  given[8] = store + {8 * pad};
  out[0] = fastp_rust(W, B, {size / 66}, g, 8, {cpu}, {curveRoom}, 0, 0);
  copy(out + 1, fastp_at(W, B, c), {ownWords}), copy(out + {ownWords + 1}, fastp_at(W, B, store + {8 * (pad + (8 - pad) % 8)}), {storeWords});
  return 0;
}
int {symbol}(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) \{
  for (int i = 0; i < 9; i++) m[SLOT * T3 + i] = 0;
  return 0;
}\n"

/-- The words that f leaves in its one argument, of n words (for the generators). -/
def made (P : Program) (f : String) (n : Nat) : Option (List Nat) :=
  match run P (fun _ _ _ => none) 100000000 f [.ptr ⟨P.data.length, 0, 8 * n, 0⟩]
      ⟨#[], (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Edge.Block)).toArray.push ⟨.replicate (8 * n) .unset, true, 8, none⟩, []⟩ with
  | some (.ok _, s) => (List.range n).mapM fun i => (Edge.decode (s.mem.read ⟨P.data.length, 0, 8 * n, 8 * i⟩ 8)).bind Val.nat
  | _ => none

end NistP.Small.Rust
