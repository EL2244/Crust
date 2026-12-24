import NistP.Small.Check.Shim
import NistP.Small.Check.Any
/-! # The further calls (c/public.h) as text: the driver (part of the statements) and the aims of the check -/
namespace NistP.Small.Extra
open NistP.Edge NistP.Edge.Sym Text

def extraWords := 8704
def view : String := "static uint64_t half_of(uint64_t w, int i) { return w >> i % 2 * 32 & 0xffffffff; }\n"
/-- The arrays more0, more1, .. of what fastp_extend writes -/
def arrays (D : Dump) : String := view ++ String.join (D.more.zipIdx.map fun x => array s!"more{x.2}" x.1.2)
/-- PACE has COLD in the first run of a call; multiples makes calls of three runs. -/
def paces (cpu : Nat) (runs := 32) : List Nat := (List.range 17).map fun k => Prep.paceOf cpu + if k % runs = 0 then 4 else 0

/-- fastp_extend on a curve that begins with head and an extra that holds anything; the results are the stamp, the starts, the programs and the status. -/
def extending (D : Dump) (head : List Nat) : String :=
  Text.packing ++ view ++ array "head" head ++ s!"int fastp_extending(const uint64_t *in, uint64_t *out) \{
  fastp_curve c;
  fastp_extra e;
  copy(c.opaque, in, {curveWords}), copy(c.opaque, head, {known D head}), copy(e.opaque, in + {curveWords}, {extraWords});
  int status = fastp_extend(&c, &e);
  *out++ = e.opaque[0];
  if (status) return status;\n" ++ String.join (D.more.map (fun x => s!"  copy(out, e.opaque + {x.1}, {x.2.length}), out += {x.2.length};\n") ++ D.halves.map fun x => s!"  *out++ = half_of(e.opaque[{x.1 / 2}], {x.1});\n") ++ "  return status;\n}\n"
def extends' (n : Nat) : Sum := ⟨"fastp_extending", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (curveWords + extraWords), false⟩, ⟨8, 8 * n, true⟩], false, true, 0, none⟩
def extended (D : Dump) (head : List Nat) : List Isa.Atom := ((head.getD stampAt 0 :: (D.more.flatMap Prod.snd ++ D.halves.map Prod.snd)) ++ [0]).map fun x => .c (.ofNat 64 x)

/-- A call: its text, its arrays with their bytes and the first word of the input that fills them, the array and the bytes of the output, whether it reads G's secret and public tables, its runs. -/
structure Form where
  name : String
  text : String
  arrays : List (String × Nat × List (Nat × Nat × Nat))      -- name, bytes, and parts: first byte, first word, bytes
  out : String
  bytes : Nat
  secret : Nat
  «public» : Nat
  long : Nat      -- words of strings behind the tables
  runs : List Nat
  deriving Inhabited

namespace Form
variable (F : Form)
def longAt : Nat := 72 + F.secret + F.public
def outAt : Nat := F.longAt + F.long
def workAt : Nat := F.outAt + cellsOf F.bytes
def restAt : Nat := F.workAt + workWords
def inputs : Nat := F.restAt + 8 + extraWords
def entry (shown := false) : Sum :=
  ⟨"fastp_" ++ F.name, [.arr 0 true false, .arr 1 false true], [⟨8, 8 * F.inputs, false⟩, ⟨8, 8 * (cellsOf F.bytes + workWords * shown.toNat), true⟩], false, true, 0, none⟩

/-- The call on a curve that begins with the known words of head and an extra as fastp_extend leaves it, with this stamp; all else comes from the input, the output and the work area as they were too. -/
def caller (D : Dump) (head : List Nat) (stamp := s!"head[{stampAt}]") (shown := false) : String :=
  let own := if F.arrays.any (·.1 == F.out) then [] else [(F.out, F.bytes, [])]
  let wide (x : String × Nat × List (Nat × Nat × Nat)) := if x.1 = F.out then max x.2.1 F.bytes else x.2.1
  Text.packing ++ array "head" head ++ Extra.arrays D ++ s!"static int call(const uint64_t *in, uint64_t *out) \{
  fastp_curve c;
  fastp_work w;
  fastp_extra e;
  uint8_t {", ".intercalate ((F.arrays ++ own).map fun (x : String × Nat × List (Nat × Nat × Nat)) => s!"{x.1}[{max 1 (wide x)}]")}, made[{8 * cellsOf F.bytes + 1}] = \{0};
  copy(w.opaque, in + {F.workAt}, {workWords});
  copy(c.opaque, head, {known D head}), copy(c.opaque + {known D head}, in + {F.restAt}, {head.length - known D head});
  copy(c.opaque + {head.length}, in + {72 + F.secret}, {F.public}), copy(c.opaque + {head.length + (D.words 0 + 7) / 8 * 8}, in + 72, {F.secret});
  copy(e.opaque, in + {F.restAt + 8}, {extraWords}), e.opaque[0] = {stamp};
{String.join (D.more.zipIdx.map (fun x => s!"  copy(e.opaque + {x.1.1}, more{x.2}, {x.1.2.length});\n") ++ D.halves.map fun x => s!"  e.opaque[{x.1 / 2}] = half_of(e.opaque[{x.1 / 2}], {x.1 + 1}) << {32 * ((x.1 + 1) % 2)} | (uint64_t){x.2}u << {32 * (x.1 % 2)};\n")}  unpack({F.out}, in + {F.outAt}, {F.bytes});\n" ++ String.join (F.arrays.flatMap fun (x : String × Nat × List (Nat × Nat × Nat)) => x.2.2.map fun (a, w, n) => s!"  unpack({x.1} + {a}, in + {w}, {n});\n") ++ s!"  int status = {F.text};
  for (int i = 0; i < {F.bytes}; i++) made[i] = {F.out}[i];
  for (int i = 0; i < {cellsOf F.bytes}; i++) out[i] = packed(made + 8 * i);
  if ({shown.toNat}) copy(out + {cellsOf F.bytes}, w.opaque, {workWords});
  return status;
}
int fastp_{F.name}(const uint64_t *in, uint64_t *out) \{ return call(in, out); }\n"

/-- As `caller`, with cpu from word 71 of the input but for the bits of mask, which are those of value (see Text.anyCaller). -/
def anyCaller (D : Dump) (head : List Nat) (mask value skew : Nat) : String :=
  edits (F.caller D head) [
    ("  fastp_curve c;\n", s!"  uint64_t all[{curveWords + 23}], *behind = all + {curveWords}, cpu = (in[71] & {2 ^ 32 - 1 - mask}u) | {value}u, p = (cpu >> 6 & 3) | (cpu >> 9 & 1) << 3 | 4;\n  fastp_curve *c = fastp_curve_at(all);\n"),
    ("&c", "c"), ("c.opaque", "c->opaque"), ("static int call(", "fastp_curve *fastp_curve_at(uint64_t *p);\nstatic int call("),
    ("  int status =", "  all[CPU] = cpu, all[MODE] = cpu & 280, behind[22] = cpu & 280, all[PACE] = p;\n  behind[0] = 0, behind[20] = p, behind[21] = p & ~(uint64_t)4;\n  int status =")] ++
  s!"void fastp_paced(uint64_t *count, const uint64_t *m);
uint64_t *fastp_before(uint64_t *all, const uint64_t *m, uint64_t rest) \{
  if (rest != {8 * (workWords - skew)}) __builtin_trap();
  fastp_paced(all + {curveWords}, m);
  return all + {curveWords};
}\n"
end Form

/-- 6 multiply, 7 check_point, 8 public_keys8, 9 sign8 with digests of n bytes, 10 multiples, n of them (seed is then the place of the point: point, the output, or the output's second place).  Strings as for the first six calls (nine words each for 0 d, 1 k, 2 the digest, 3 x, 4 y, 5 the seed or r, 6 s), rows of eight behind the tables. -/
def form (D : Dump) (a n : Nat) (out := "own") (seed := "seed") : Form :=
  let s := D.form.size
  let at' := 72 + D.words 1
  let point := ("point", 2 * s, [(0, 27, s), (s, 36, s)])
  match a with
  | 6 => ⟨"call6", s!"fastp_multiply(&c, &e, &w, {out}, d, point, {seed})", [("d", s, [(0, 0, s)]), point, ("seed", 32, [(0, 45, 32)])], out, 2 * s, 0, 0, 0, [9, 10, 20]⟩
  | 7 => ⟨"call7", "fastp_check_point(&c, &w, point)", [point], out, 0, 0, 0, 0, [9]⟩
  | 8 => ⟨"call8", s!"fastp_public_keys8(&c, &e, &w, {out}, d)", [("d", 8 * s, [(0, at', 8 * s)])], out, 16 * s, D.words 1, 0, s, [21]⟩
  | 10 => ⟨s!"call10_{n}", s!"fastp_multiples(&c, &e, &w, {out}, {seed}, {n})", [if seed = "point" then point else (out, 2 * s * max n 2, [(if seed = out then 0 else 2 * s, 27, s), (if seed = out then s else 3 * s, 36, s)])], out, 2 * s * n, 0, 0, 0, [9, 10, 20]⟩
  | _ => ⟨s!"call9_{n}", s!"fastp_sign8(&c, &e, &w, {out}, d, k, digest, {n}u)", [("d", 8 * s, [(0, at', 8 * s)]), ("k", 8 * s, [(0, at' + s, 8 * s)]), ("digest", 8 * n, [(0, at' + 2 * s, 8 * n)])],
      out, 16 * s, D.words 1, 0, 2 * s + n, [98, 22]⟩

def given (D : Dump) (a n : Nat) : List Given :=
  let s := D.form.size
  let at' := 72 + D.words 1
  match a with
  | 6 | 7 | 10 => [0, 3, 4, 5].flatMap fun h => Dump.bytesGiven (9 * h) h (if h = 5 then 32 else s)
  | 8 => Dump.bytesGiven at' 0 (8 * s) ++ D.tablesGiven 72 (D.comb 1)
  | _ => Dump.bytesGiven at' 0 (8 * s) ++ Dump.bytesGiven (at' + s) 1 (8 * s) ++ Dump.bytesGiven (at' + 2 * s) 2 (8 * n) ++ D.tablesGiven 72 (D.comb 1)

/-- Over the assembly: the tests, the results, and the refusals where the early tree ends before a run on secrets. -/
def aims (bytes fine : Nat) (stops : Bool) (secrets : List (Nat × Side)) (early late : BT) (π : List Bool) (outs : List Node) : List Aim :=
  let t := π.length
  ⟨some (outs.take t), [Mode.full, .stops].map fun m => (0, fun i => if i = 3 then m else .full), fun c s => Nat.blt t outs.length && c.gives (outs.take t) (testsWant t) (stopsAt (if stops then 3 else 0) π) (early.along false π) s⟩ ::
  ⟨none, [Mode.full, .skip].map fun m => (0, fun i => if i = 3 then m else .full), fun c => c.gives (results t outs) (resultWant bytes) (fun _ _ => false) (late.along true π)⟩ ::
  (if (early.along true π).any (·.2.isEmpty) then secrets else []).map fun h => ⟨none, [(0, fun i => if i = 20 ∨ i = 21 ∨ i = 22 then .refuse h.1 else .full)],
    fun c => c.gives (results t outs) (resultWant bytes) (fun _ s => s == h.2) (early.refused fine bytes π)⟩

/-- public_keys8 and sign8 on a curve and an extra that are constants; all inputs count as secret. -/
def timed (D : Dump) (curve : List Nat) (n : Nat) : String :=
  let words (l : List Nat) := "{" ++ ", ".intercalate (l.map fun x => s!"{x}u") ++ "}"
  let s := D.form.size
  Text.packing ++ view ++ "static const fastp_curve c = {" ++ words curve ++ "};\nstatic const fastp_extra e = {" ++ words (D.halves.foldl (fun l x => l.modify (x.1 / 2) (· + x.2 * 2 ^ (32 * (x.1 % 2)))) (D.more.foldl (fun l x => l ++ .replicate (x.1 - l.length) 0 ++ x.2) [curve.getD stampAt 0])) ++ "};\n" ++ String.join (
    [(8, "public_keys8(&c, &e, &w, o, d)"), (9, s!"sign8(&c, &e, &w, o, d, k, digest, {n})")].map fun (a, call) => s!"int fastp_time{a}(const uint64_t *in, uint64_t *out) \{
  fastp_work w;
  uint8_t d[{8 * s}], k[{8 * s}], digest[{8 * n}], o[{16 * s}] = \{0};
  unpack(d, in, {8 * s}), unpack(k, in + {s}, {8 * s}), unpack(digest, in + {2 * s}, {8 * n});
  int status = fastp_{call};
  for (int i = 0; i < {2 * s}; i++) out[i] = packed(o + 8 * i);
  return status;
}\n")
def timing (D : Dump) (a n : Nat) : Sum := ⟨s!"fastp_time{a}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (2 * D.form.size + n), false⟩, ⟨8, 16 * D.form.size, true⟩], false, true, 0, none⟩

end NistP.Small.Extra
