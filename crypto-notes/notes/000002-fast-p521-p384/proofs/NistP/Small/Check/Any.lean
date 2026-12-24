import NistP.Small.Check.Shim
import NistP.Small.Check.Chain
/-! # The functions of fastp.h for all values of cpu and all lengths: the driver and what stands for a run (part of the statements), and the check on the tests of the length -/
namespace NistP.Small.Text
open NistP.Edge NistP.Edge.Sym Isa.Sym

/-- Behind the inputs of `entry`: cpu, the length, and nine words with the bytes of the digest's array. -/
def moreAt (D : Dump) (a : Nat) : Nat := let t := tableWords D a; 89 + t.1 + t.2.1 + t.2.2 + givenWords
def anyEntry (D : Dump) (a n : Nat) : Sum := let u := entry D a n; { u with objs := ⟨8, 8 * (moreAt D a + 11), false⟩ :: u.objs.tail }

/-- The longest digest that is not shifted -/
def unshifted (D : Dump) : Nat := D.form.bits / 8
/-- The length for which the expected values are stated -/
def stated (D : Dump) (a : Nat) (short : Bool) : Nat := if a ∈ [2, 3, 4] then if short then unshifted D else D.form.size else 0

def edits (s : String) (l : List (String × String)) : String := l.foldl (fun t e => if (t.splitOn e.1).length > 1 then t.replace e.1 e.2 else "") s

/-- As `caller`, with cpu from the inputs but for the bits of mask, which are those of value, and with the length from the inputs (short: its low seven bits; the array of the digest has its own inputs).
The words CPU, MODE and PACE are as fastp_init makes them.  Behind the curve lie, for the shim alone: the count of calls, the program that reads the digest, the words of its array, the digest with zeros before it,
PACE in the first call and in later ones (as `paces`), MODE, and the bits of PACE that routines see. -/
def anyCaller (D : Dump) (head : List Nat) (a mask value skew : Nat) (short : Bool) : String :=
  let (n, size, at') := (stated D a short, D.form.size, moreAt D a)
  let given (bit pace : Nat) := s!" p = (p & ~(uint64_t){pace}) | ((p >> {pace.log2} | cpu >> {bit.log2}) & 1) << {pace.log2};"
  let kept := if D.byRoutine a ∨ a = 3 ∧ (D.has 3 ∨ D.has 6) then s!" p |= {if D.byRoutine a then D.spared a else 0};" ++ (if D.divides ∨ a = 3 then given 8192 256 else "") ++ (if a = 0 ∨ a = 2 then given 8192 1 else "") ++ (if a = 2 then given 32 128 else "") else if a = 1 ∨ a = 3 then "" else
    (if size = 48 then given 8192 2 ++ " p &= ~(uint64_t)1;" ++ (if a = 4 then given 8192 1 else "") else given 1024 2 ++ given 8192 1 ++ if a = 4 then given 1024 1 ++ given 8192 1 else "") ++ if a = 2 then given 1 16 ++ given 32 128 else ""
  edits (caller D head [(a, n)]) ([
    ("  fastp_curve c;\n", s!"  uint64_t all[{curveWords + 24}], *behind = all + {curveWords}, cpu = (in[{at'}] & {2 ^ 32 - 1 - mask}u) | {value}u, p = (cpu >> 6 & 3) | (cpu >> 9 & 1) << 3;\n  fastp_curve *c = fastp_curve_at(all);\n"),
    ("&c", "c"), ("c.opaque", "c->opaque"), ("static int call(", "fastp_curve *fastp_curve_at(uint64_t *p);\nstatic int call("),
    ("  uint64_t field =", s!"  all[CPU] = cpu, all[MODE] = cpu & 280, behind[22] = cpu & 280, behind[23] = (cpu >> 6 & 1) | (cpu >> 13 & 1) << 8, all[PACE] = p | 4;
  p |= 4;{kept}
  behind[0] = 0, behind[1] = LOAD | (uint64_t)n << 8 | (SLOT * T2) << 16, copy(behind + 2, in + {at' + 2}, 9), copy(behind + 11, in + 18, 9), behind[20] = p, behind[21] = p & ~(uint64_t)4;\n  uint64_t field =")] ++
    (if a ∈ [2, 3, 4] then [(s!"call({a}, {n}u,", s!"call({a}, in[{at' + 1}]{if short then " & 127" else ""},")] else []) ++
    if short then [("unpack(digest, in + 18, given)", s!"unpack(digest, in + {at' + 2}, {size})"), (s!"digest[{n}]", s!"digest[{size}]")] else []) ++
  s!"void fastp_paced(uint64_t *count, const uint64_t *m);
uint64_t *fastp_before(uint64_t *all, const uint64_t *m, uint64_t rest) \{
  if (rest != {8 * (workWords - skew)}) __builtin_trap();
  fastp_paced(all + {curveWords}, m);
  return all + {curveWords};
}\n"

/-- As `shim`, with PACE (in the runs of verification by routines, the bits that these see) and (held) MODE compared with the words behind the curve.  short: the program that reads the digest has to be the one behind the curve and to be given the digest's array;
the run is that on the digest with zeros before it, which gives the same (`digest_same`). -/
def anyShim (D : Dump) (runs : List (Nat × Run)) (free : List Nat) (a : Nat) (short : Bool) : String :=
  let (held, n, size) := (!free.contains 129, stated D a short, D.form.size)
  let seen := if D.divides ∧ D.has 3 then [15, 18].filter (runs.lookup · |>.isSome) else []
  edits (shim "fastp_machine" (runs.map fun (i, r) => (i, if held && !r.secret then { r with keeps := 129 :: r.keeps } else r)) (129 :: free) [] [] D.highs) ([
    ("  if (m[PACE] > 255 || (k < 0 && m[PACE] != paces[k])) __builtin_trap();", s!"  if (m[PACE] >> {if D.divides ∨ D.has 3 ∨ D.has 6 then 9 else 8}) __builtin_trap();
  if (k < {if a = 4 then 4 else if a = 3 ∧ (D.has 3 ∨ D.has 6) then 3 else 17}) alike(m + PACE, count + (k ? 21 : 20), 1);{if held then "\n  alike(m + MODE, count + 22, 1);" else ""}")] ++
    (if short ∨ seen ≠ [] then [("uint8_t *out) {\n  words_apart(m, program);", "uint8_t *out, const uint64_t *behind) {\n  words_apart(m, program);")] else []) ++
    seen.map (fun i => (s!" return run{i}(", s!" \{
    uint64_t mine = m[PACE] & 257;
    alike(&mine, behind + 23, 1);
  }
  if (same(program, program{i}, {((runs.lookup i).getD default).prog.length})) return run{i}(")) ++
    if short then [("behind) {\n  words_apart(m, program);", s!"behind) \{\n  words_apart(m, program);
  if ((program[0] & 255) == LOAD) if (!program[1]) \{
    uint64_t given[9];
    uint8_t own[{size}], padded[{n}];
    alike(program, behind + 1, 1), bytes_apart(m, in0), unpack(own, behind + 2, {size});
    for (int i = 0; i < {size}; i++) if (own[i] ^ in0[i]) __builtin_trap();
    unpack(padded, behind + 11, {n});
    return run{100 + n}(m, tables, padded, in1, out);
  }")] else [])

/-- The shim takes the name of the machine. -/
def named (symbol : String) (P : Program) : Program := ahead { P with funcs := P.funcs.map fun f => (if f.1 == "fastp_machine" then symbol else f.1, f.2) }

/-- The tests of the length among those of a path: where they lie, and how they come out. -/
def lengthTests (a : Nat) (short : Bool) (π : List Bool) : List (Bool × Bool) :=
  let k := if short then [(true, true), (false, true)] else [(false, true)]
  let again (i : Nat) : List Nat := (i + 3) :: if π[i + 2]? != some false then [] else if π[i + 4]? == some true then [i + 8] else if π[i + 6]? == some true then [i + 10] else []      -- verify from test i on; over routines it may begin anew
  let at' := if a = 2 then [0] else if a = 3 then again 0 else if a = 4 then (if π[2]? == some true then 1 :: again 3 else [1]) else []
  (π.zipIdx.flatMap fun (b, i) => (if at'.contains i then k else []) ++ [(b, false)]) ++ if π.isEmpty && at'.contains 0 then k else []

/-- The members at the places that are not marked -/
def strip {α : Type} : List Bool → List α → List α
  | true :: m, _ :: l => strip m l
  | false :: m, a :: l => a :: strip m l
  | _, l => l

/-- The test compares the length, input i, with the size, or its eightfold with the bits, and comes out as b. -/
def lengthTest (i size bits : Nat) (short : Bool) (t : SV) (b : Bool) : Bool :=
  let c (n k : Nat) : Isa.Slice := ⟨.c (.ofNat 64 n), 0, k⟩
  if short then b && t == .lazy .ltu [⟨.n i, 0, 7⟩] [c size 64] [] || !b && t == .lazy .ltu [c bits 64] [c 0 3, ⟨.n i, 0, 7⟩] [] else !b && t == .lazy .ltu [⟨.n i, 0, 64⟩] [c size 64] []
def marked (ok : SV → Bool → Bool) : List Bool → List SV → List Bool → Bool
  | k :: m, t :: l, b :: π => (!k || ok t b) && marked ok m l π
  | [], [], [] => true
  | _, _, _ => false

def plainPath (a : Nat) (short : Bool) (paths : List (List Bool)) (ρ : List Bool) : Option (List Bool) := paths.find? fun π => (lengthTests a short π).map (·.1) == ρ
def anyAims (a : Nat) (short : Bool) (paths : List (List Bool)) (aims : List Bool → List Node → List Aim) (ρ : List Bool) (outs : List Node) : List Aim :=
  match plainPath a short paths ρ with
  | some π => aims π (strip ((lengthTests a short π).map (·.2)) outs)
  | none => []
def anyPaths (a : Nat) (short : Bool) (paths : List (List Bool)) : List (List Bool) := paths.map fun π => (lengthTests a short π).map (·.1)
/-- Each path has its way, whose further tests are those of the length. -/
def anyWays (D : Dump) (a : Nat) (short : Bool) (paths : List (List Bool)) (ws : List Way) (_ : Unit) : Bool := paths.all fun π =>
  let mask := (lengthTests a short π).map (·.2)
  ws.any fun w => plainPath a short paths w.π == some π && strip mask w.π == π && Nat.blt (moreAt D a + 1) w.base &&
    (a ∈ [2, 3, 4] || !mask.any id) && marked (lengthTest (moreAt D a + 1) D.form.size D.form.bits short) mask w.tests w.π

end NistP.Small.Text
