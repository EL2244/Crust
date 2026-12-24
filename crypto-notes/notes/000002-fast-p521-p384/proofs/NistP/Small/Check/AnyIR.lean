import NistP.Small.Check.Any
import NistP.Small.Check.InitC
/-! # fastp_init, prepare_key, prepare_peer and the refusals as clang lowers them, for all values of cpu and all wrong stamps: the drivers (part of the statements) -/
namespace NistP.Small.Clang
open NistP.Edge NistP.Edge.Sym NistP.Small.Llvm NistP.Small.Text

/-- As Prep.shim, with PACE in the first call in W[23], and MODE, if the machine reads it, in W[24].  CHOICE (169) is free (`Prep.unchosen`). -/
def anyShim (D : Dump) (symbol : String) (i : Nat) (free : List Nat) : String :=
  let (paced, held) := ((!free.contains 119).toNat, (!free.contains 129).toNat)
  edits (Prep.shim D symbol i (129 :: 169 :: free) 0) [
    (s!"  if ({paced} && m[PACE] != pace) __builtin_trap();", s!"  pace = W[22] ? W[23] & ~(uint64_t)COLD : W[23];\n  if ({paced}) if (m[PACE] ^ pace) __builtin_trap();\n  if ({held}) alike(m + MODE, W + 24, 1);"),
    ("  W[22]++;", s!"  if ({held}) out[1 + MODE] = W[24];\n  W[22]++;"),
    (s!"    if ({paced} && m[PACE] > 31) __builtin_trap();", s!"    if ({paced}) if (m[PACE] >> 5) __builtin_trap();\n    if ({held}) alike(m + MODE, W + 24, 1);")]

/-- cpu is input at', but for the bits of mask, which are those of value. -/
def cpuFrom (at' mask value : Nat) : String := s!"(in[{at'}] & {2 ^ 32 - 1 - mask}u) | {value}u"
def pace : String := "uint64_t fastp_pace(uint64_t cpu) { return (cpu >> 6 & 3) | (cpu >> 9 & 1) << 3 | COLD; }\n"
/-- The words CPU, MODE and PACE of the curve in x, as fastp_init makes them -/
def lay (x : String) (at' mask value : Nat) : String := s!"{x}[CPU] = {cpuFrom at' mask value};\n  W[23] = fastp_pace({x}[CPU]), W[24] = {x}[CPU] & 280;\n  {x}[PACE] = W[23], {x}[MODE] = W[24];\n"

/-- As preparer, with cpu from the input behind those of the work area.  If wrong, the next input is the stamp of the curve.  The one after is CHOICE. -/
def anyPreparer (D : Dump) (head : List Nat) (skew i mask value : Nat) (wrong : Bool) (objects : Nat) : String :=
  let at' := 36 + Seam.words D i + workWords
  edits (preparer D head (head.getD stampAt 0) skew i none objects) [(s!"int fastp_prepare{i}(", pace ++ s!"int fastp_prepare{i}("),
    (", copy(words, was,", s!";\n  {lay "was" at' mask value}  was[CHOICE] = in[{at' + 2}];\n  {if wrong then s!"was[{stampAt}] = in[{at' + 1}];" else ""}\n  copy(words, was,")]

/-- As Init.caller, with cpu from the input behind those of the work area.  The words CPU, MODE and PACE have to be as `lay` says; in their places the results have those of head. -/
def anyMaker (D : Dump) (head : List Nat) (skew mask value : Nat) (objects : Nat) : String :=
  edits (Init.caller D 0 skew head.length objects) [("int fastp_make(", pace ++ "int fastp_make("),
    ("  int status =", s!"  uint64_t want[SLOT * CONSTANTS];\n  {lay "want" (Init.workAt + workWords) mask value}  int status ="), (s!"{D.form.bits}, 0);", s!"{D.form.bits}, (unsigned)want[CPU]);"),
    ("  return status;", String.join ([109, 119, 129].map fun j => s!"  alike(out + {j}, want + {j}, 1), out[{j}] = {head.getD j 0}u;\n") ++ "  return status;")]

/-- pace of curve.c and of the driver, as one function on words -/
def paceFn : Isa.Fn := ⟨1, [.cat [⟨.n 0, 6, 2⟩, ⟨.c 1, 0, 1⟩, ⟨.n 0, 9, 1⟩]], [.n 1]⟩
def paceJobs (id : Nat) : List Job :=
  [⟨⟨"@pace", [.arr 0 false false, .arr 1 false false, .word], [⟨8, 0, false⟩, ⟨1, 0, false⟩], false, true, id, none⟩, []⟩, ⟨⟨"fastp_pace", [.word], [], false, true, id, none⟩, []⟩]

/-- The six functions by addresses: fastp_to a -/
def six (P : Program) : Program :=
  ⟨P.funcs ++ [("public_key", [0, 1, 2, 3]), ("ecdh", [0, 1, 2, 3, 5, 4]), ("sign", [0, 1, 2, 3, 4, 5, 8]), ("verify", [0, 1, 5, 3, 8, 6]), ("verify_prepared", [0, 1, 7, 3, 8, 6]), ("ecdh_prepared", [0, 1, 2, 3, 7])].zipIdx.map (fun ((f, l), a) =>
    (s!"fastp_to{a}", ⟨11, 11, .ret (flat s!"@fastp_{f}" (l.flatMap fun j => if j = 8 then [.get 10] else [.get (j + 2), k 0]))⟩)), P.data⟩

def refuseSum : Sum := ⟨"fastp_refuse", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (100 + workWords), false⟩, ⟨8, 8, true⟩], false, true, 0, none⟩
/-- Function a, where input 1, if wrong, is the stamp of the curve or (kept) of the key or peer.  Input 0 gives cpu, input 2 the length and input 5 CHOICE; all else that is not the head of the curve comes from the further inputs.
The call is stuck if it changes the curve, the key or peer, or its output, which a refused peer makes zeros. -/
def refuser (D : Dump) (head : List Nat) (skew a mask value : Nat) (kept : Bool) (objects : Nat) (wrong := true) : String :=
  let (size, bytes, words, stamp) := (D.form.size, max 1 (outBytes D.form.size a), if a = 5 then peerWords else keyWords, if a = 5 then peerTables else keyTables)
  let fill (x : String) (n : Nat) := s!"for (int j = 0; j < {n}; j += {workWords}) copy({x} + j, in + 100, {n} - j < {workWords} ? {n} - j : {workWords});"
  Rust.declared ++ array "head" head ++ pace ++ s!"int fastp_to{a}(uint64_t *W, uint8_t *B, uint64_t c, uint64_t w, uint64_t o, uint64_t d, uint64_t k, uint64_t p, uint64_t s, uint64_t to, uint64_t n);
int fastp_refuse(const uint64_t *in, uint64_t *out) \{
  uint64_t W[{32 + room + curveWords + 8 + workWords + keyWords + 4096}], was[{curveWords}], had[{words}], changed = 0;
  uint8_t B[8192], before[{bytes}];
  W[0] = {objects}, W[1] = {8 * (32 + room)}, W[2] = 0, W[22] = 0, W[15] = in[3];
  uint64_t c = fastp_born(W, B, {8 * curveWords}, 2), w = fastp_born(W, B, {8 * (skew + workWords)}, 0), to = fastp_born(W, B, {8 * words}, 2), o = fastp_born(W, B, {bytes}, 1);
  uint64_t d = fastp_born(W, B, {size}, 1), k = fastp_born(W, B, {size}, 1), p = fastp_born(W, B, {2 * size}, 1), s = fastp_born(W, B, {2 * size}, 1);
  {fill "was" curveWords}
  {fill "had" words}
  copy(was, head, {known D head});
  {lay "was" 0 mask value}  was[CHOICE] = in[5], had[{stamp}] = was[{stampAt}];
  if ({wrong.toNat}) {if kept then s!"had[{stamp}]" else s!"was[{stampAt}]"} = in[1];
  copy(fastp_at(W, B, c), was, {curveWords}), copy(fastp_at(W, B, to), had, {words}), copy(fastp_at(W, B, w + {8 * skew}), in + 100, {workWords});
  unpack(fastp_bytes(W, B, d), in + 10, {size}), unpack(fastp_bytes(W, B, k), in + 20, {size}), unpack(fastp_bytes(W, B, p), in + 30, {2 * size}), unpack(fastp_bytes(W, B, s), in + 50, {2 * size});
  uint8_t *own = fastp_bytes(W, B, o);
  unpack(own, in + 70, {bytes}), unpack(before, in + 70, {bytes});
  int status = fastp_to{a}(W, B, c, w + {8 * skew}, o, d, k, p, s, to, in[2]);
  alike(fastp_at(W, B, c), was, {curveWords}), alike(fastp_at(W, B, to), had, {words});
  for (int j = 0; j < {bytes}; j++) changed |= (uint64_t)own[j] ^ {if kept && a == 5 then "0" else "(uint64_t)before[j]"};
  out[0] = changed;
  return status;
}\n"

/-- The stamp of the key or peer is input 4, which may be that of the curve. -/
def ownStamp (driver : String) (a : Nat) : String := let s := if a = 5 then peerTables else keyTables; edits driver [(s!"had[{s}] = was[{stampAt}];", s!"had[{s}] = in[4];")]

/-- Input 1 is the word CHOICE, under the right stamp. -/
def wrongChoice (driver : String) : String := edits driver [(s!"was[{stampAt}] = in[1];", "was[CHOICE] = in[1];")]

/-- The one test is whether input j differs from v, and it does; the results are these atoms of the inputs. -/
def differs (j v : Nat) (l : List Isa.Atom) (ws : List Way) (_ : Unit) : Bool :=
  ws.any fun w => w.π == [true] && Nat.blt j w.base && (w.rev.any (fun e => w.tests == [.n e.1] && e.2.same (.op .xor (.n j) (.c (.ofNat 64 v)) (.c 0))) || v == 0 && w.tests == [.n j]) && sameNodes (w.outs.drop 1) l && below w.base l

end NistP.Small.Clang
