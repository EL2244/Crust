import NistP.Small.Text.Ifma384Plain
import NistP.Small.Text.Main521
import NistP.Small.Text.Choice
import NistP.Small.Text.Ifma384
import NistP.Small.Text.Survey
import NistP.Small.Text.Makes
import NistP.Small.Text.Driven
/-! # Controls: the checks refuse texts with a fault -/
namespace NistP.Small.Text.Faults
open NistP.Edge

def seeded (l : List (String × String)) (file a b : String) : List (String × String) := l.map fun f => if f.1 == file then (f.1, f.2.replace a b) else f

section
open C521
def C521.faulty (file a b driver : String) : Program :=
  C.Program.ofC (C.switches "gcc13 x86 skew0 optimised !__ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack)") (seeded (units' ++ ("driver.c", driver) :: heads) file a b ++ C.system) 10
def refused (a n : ℕ) (f : String × String × String) : Bool :=
  let P := C521.faulty f.1 f.2.1 f.2.2 (caller portable521 image.head! [(a, n)])
  !P.funcs.isEmpty && P.funcs != (C521.faulty "" "a" "a" (caller portable521 image.head! [(a, n)])).funcs &&
    !(unitsOk P T jobs.2 && callPasses P portable521 T jobs.2 format521.le ms aids a n)

/-- the texts as they are pass. -/
#control passing : ([(0, 0), (1, 0), (5, 0), (2, 66), (3, 32)].all (fun (a, n) => callPasses (C521.faulty "" "a" "a" (caller portable521 image.head! [(a, n)])) portable521 T jobs.2 format521.le ms aids a n) &&
    leftPasses (C521.faulty "" "a" "a" (caller portable521 image.head! [(2, 66)] "own" "0" true)) portable521 ((unread jobs.2).map (·.sum)) 2 66 (fun _ => false) &&
    refusalPasses (C521.faulty "" "a" "a" (caller portable521 (image.head!.set stampAt 0) [(2, 64)])) portable521 2 64 &&
    clearingPasses (text "gcc13 x86 skew0" (driver 521 [wholly (wipeRun portable521)])) T jobs.2 code.set.id (wholly (wipeRun portable521)) 0) = true

/-- the wrong comb, a test left out, the wrong slot, a unit with another mask, no shift of the digest, a refusal without zeros. -/
#control calls : (refused 0 0 ("curve.c", "c->base[SECRET], d, 0, point", "c->base[PUBLIC], d, 0, point") && refused 1 0 ("curve.c", "return !is_zero(SLOT_AT(m, T3));\n}\n\n/* comb_of", "return 0;\n}\n\n/* comb_of") &&
    refused 1 0 ("curve.c", "SLOT_AT(m, T1), point + c->size", "SLOT_AT(m, T1), point") && refused 0 0 ("words.h", "(uint32_t)(digit >> 1)", "(uint32_t)(digit >> 2)") &&
    refused 2 66 ("curve.c", "8 * n > c->bits", "8 * n > c->bits + 8") && refused 1 0 ("curve.c", "memset(shared, 0, (size_t)c->size)", "(void)shared")) = true

/-- no random scale, a scale that may be zero, in ecdh and ecdh_prepared; another seed than the peer's. -/
#control factors : (refused 1 0 ("curve.c", "  factor(m, seed);\n", "") && refused 1 0 ("curve.c", "SLOT_AT(m, T2)[4] = 1;", "") && refused 5 0 ("curve.c", "  factor(m, k->seed);\n", "") &&
    refused 5 0 ("curve.c", "factor(m, k->seed)", "factor(m, 0)") && refused 5 0 ("curve.c", "factor(m, k->seed)", "factor(m, d)")) = true

def inverts' (id at' : ℕ) (a b : String) : Bool :=
  let l := [code.update0.id, code.update1.id, code.inverse.id, code.early.id]
  let P := C521.faulty "modulus.c" a b ""
  let U := Sym.fillIn (base P) (l.foldl (·.set · none) T) [] (jobs.2.filter fun j => (code.divsteps.id :: code.reduce.id :: l).contains j.sum.id)
  P.funcs.isEmpty || (Sym.fnAt U id).any (tieUnder (Word.pickTable (fun _ => true) U 0) · (wide at' 9 9 49) (fixedAt 9 modP))
/-- the inversion as it is passes; not with the alternating-bit mask left on a limb of the result, on the sign, on a top limb or in the test for zero, nor with another mask on d. -/
#control veil : (inverts' code.inverse.id (b + 22) "veil" "veil" && inverts' code.early.id (b + 44) "veil" "veil" && !inverts' code.inverse.id (b + 22) "|= (d[i] ^ veil) << 60" "|= d[i] << 60" &&
    !inverts' code.inverse.id (b + 22) "(f[0] ^ veil) & 2" "(f[0] ^ veil << 1) & 2" && !inverts' code.inverse.id (b + 22) "a[count - 1] = ac ^ veil" "a[count - 1] = ac" &&
    !inverts' code.early.id (b + 44) "or |= g[i] ^ veil" "or |= g[i]" && !inverts' code.inverse.id (b + 22) "d[i] = veil," "d[i] = 0,") = true

/-- the tag bit of a digit is read with it, or lies on a bit of the digit. -/
#control marks : (refused 0 0 ("machine.h", "i % 4 * 16 & 32767", "i % 4 * 16 & 65535") && refused 0 0 ("machine.c", "0x8000800080008000", "0x8000800080008002")) = true

/-- writes and reads beyond the arrays, the digest beyond the size. -/
#control bounds : (refused 1 0 ("curve.c", "memset(shared, 0, (size_t)c->size)", "memset(shared, 0, 2 * (size_t)c->size)") &&
    refused 2 66 ("curve.c", "  return run(c, SIGN,", "  signature[2 * c->size] = d[0];\n  return run(c, SIGN,") &&
    refused 2 32 ("curve.c", "  if (8 * n > c->bits)", "  memcpy(m->piece, digest, 66);\n  if (8 * n > c->bits)") &&
    refused 2 128 ("curve.c", "  if (8 * n > c->bits)", "  if (length > (size_t)c->size) SLOT_AT(m, T2)[1] ^= digest[c->size];\n  if (8 * n > c->bits)")) = true

/-- tests of the curve left out, an output written at a refusal. -/
#control curves : ([(stampAt, 0, "c->stamp == stamp(c)", "1"),
      (stampAt, 0, "uint8_t *point, const uint8_t *d) {\n  drain();\n  const curve *c = usable_by(storage);\n  if (!c) return 1;", "uint8_t *point, const uint8_t *d) {\n  drain();\n  const curve *c = usable_by(storage);\n  if (!c) { point[0] = d[0]; return 1; }")].all fun (k, a, x, y) =>
    let P := C521.faulty "curve.c" x y (caller portable521 (image.head!.set k (image.head!.getD k 0 ^^^ 1)) [(a, 0)])
    !P.funcs.isEmpty && !refusalPasses P portable521 a 0) = true

/-- a byte of d is left in the work area. -/
#control left : (let P := C521.faulty "curve.c" "  return run(c, SIGN," "  m->piece[0] = d[0];\n  return run(c, SIGN," (caller portable521 image.head! [(2, 66)] "own" "0" true)
    !P.funcs.isEmpty && !leftPasses P portable521 ((unread jobs.2).map (·.sum)) 2 66 fun _ => false) = true

def sign (x : String) := ("  return run(c, SIGN,", x ++ "\n  return run(c, SIGN,")
def refusedWith (out wrong : String) (a n : ℕ) (f : String × String) : Bool :=
  let P := C521.faulty "curve.c" f.1 f.2 (caller portable521 image.head! [(a, n)] out wrong)
  !P.funcs.isEmpty && !(unitsOk P T jobs.2 && callPasses P portable521 T jobs.2 format521.le ms aids a n)

/-- the output is cleared first for some lengths; stamps of keys and peers are only tested for zero. -/
#control cases : (refusedWith "d" "0" 2 64 ("  digest_of(c, m, digest, length);\n  if (routine", "  if (length != (size_t)c->size) memset(signature, 0, 2 * (size_t)c->size);\n  digest_of(c, m, digest, length);\n  if (routine") &&
    refusedWith "own" s!"head[{stampAt}] ^ 1" 4 32 ("if (k->stamp != c->stamp || scalars", "if (!k->stamp || scalars") &&
    refusedWith "own" s!"head[{stampAt}] ^ 1" 5 32 ("if (k->stamp != c->stamp) return refuse", "if (!k->stamp) return refuse")) = true

/-- a stamp of zero is taken; a refusal writes at some lengths; the digest, or d at some lengths, is left. -/
#control others : ([(0, 0, 0, "c->stamp == stamp(c)", "(!c->stamp || c->stamp == stamp(c))"),
      (1, 2, 64, "size_t length) {\n  drain();\n  const curve *c = usable_by(storage);\n  if (!c) return 1;", "size_t length) {\n  drain();\n  const curve *c = usable_by(storage);\n  if (!c) { if (length != 32) signature[0] = 0; return 1; }")].all (fun (s, a, n, x, y) =>
      let P := C521.faulty "curve.c" x y (caller portable521 (image.head!.set stampAt s) [(a, n)])
      !P.funcs.isEmpty && !refusalPasses P portable521 a n) &&
    [(66, sign "  m->piece[0] = digest[0];"), (32, sign "  if (length != (size_t)c->size) m->piece[0] = d[0];")].all fun (n, x, y) =>
      let P := C521.faulty "curve.c" x y (caller portable521 image.head! [(2, n)] "own" "0" true)
      !P.funcs.isEmpty && !leftPasses P portable521 ((unread jobs.2).map (·.sum)) 2 n fun _ => false) = true

def timedWith (x y : String) : Program := let secret := image[1]!.drop ((portable521.words 0 + 7) / 8 * 8)
  without (C.Program.ofC (C.switches "gcc13 x86 skew0 optimised !__ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack)")
    (((seeded units' "curve.c" x y).map fun u => (u.1, u.2.replace "&fastp_field384, &fastp_field521" "&fastp_field521, &fastp_field521")) ++
      ("driver.c", timed 66 (image.head! ++ image[1]!) (secret ++ .replicate (peerTables - secret.length) 0 ++ [image.head!.getD stampAt 0])) :: heads ++ C.system) 10) "modulus.c:all_zero"
def timely (P : Program) (a : ℕ) : Bool := ends P T quick [timing a] && quiet P ["modulus.c:all_zero"] [((timing a).name, [])]
/-- a program for public data is run on d and k. -/
#control exposed : (let P := timedWith "  return run(c, SIGN," "  run(c, SCALARS, m, 0, d, k, 0);\n  return run(c, SIGN,"
    !P.funcs.isEmpty && !timely P 2) = true

/-- a branch and an address that depend on the seed of a peer. -/
#control seed_shown : (let P := timedWith "  return run(c, ECDH_PREPARED," "  if (k->seed[0] & 1) m->piece[k->seed[8]] = 1;\n  return run(c, ECDH_PREPARED,"
    !P.funcs.isEmpty && !timely P 5) = true

/-- the checks of these controls pass on the text as it is. -/
#control unchanged : ([(image.head!.getD stampAt 0 ^^^ 1, 0, 0), (0, 0, 0), (1, 2, 64)].all (fun (s, a, n) => refusalPasses (C521.faulty "" "a" "a" (caller portable521 (image.head!.set stampAt s) [(a, n)])) portable521 a n) &&
    [("d", "0", 2, 64), ("own", s!"head[{stampAt}] ^ 1", 4, 32), ("own", s!"head[{stampAt}] ^ 1", 5, 32)].all (fun (o, w, a, n) => callPasses (C521.faulty "" "a" "a" (caller portable521 image.head! [(a, n)] o w)) portable521 T jobs.2 format521.le ms aids a n) &&
    leftPasses (C521.faulty "" "a" "a" (caller portable521 image.head! [(2, 32)] "own" "0" true)) portable521 ((unread jobs.2).map (·.sum)) 2 32 (fun _ => false) && [2, 5].all (timely (timedWith "a" "a")) &&
    quiet (without (C521.faulty "" "a" "a" runs) "modulus.c:all_zero") ["modulus.c:all_zero"] ((hidden portable521).map fun u => (u.name, []))) = true

/-- the start from the first table, a status that is not that of the checks. -/
#control starts : (refused 3 32 ("comb.c", "a + s->at[s->count], 1, last(s)", "a + s->at[0], 1, last(s)") && refused 0 0 ("words.h", "~ok & 1", "0") &&
    [("a", "a", true), ("~ok & 1", "ok & 1", false)].all fun (a, b, r) => !(C521.faulty "words.h" a b runs).funcs.isEmpty && r == passes (portableSurvey portable521 (fun _ _ => { D := portable521, z := aids, seam := 0, pub := fun _ => 0, size := none }) format521.le
      (keyed ((List.range T.length).map fun i => (i, width T i, ms.getD i []))) (Word.pickTable (fun _ => false) T 0) jobs.2 [] [(C521.faulty "words.h" a b runs, 9)] [])) = true

/-- END 0 in place of END 1 alone does not clear. -/
#control unwiped : (let r := wholly { wipeRun portable521 with prog := [0] }
    clearingPasses (text "gcc13 x86 skew0" (driver 521 [r])) T jobs.2 code.set.id r 0) = false

/-- a branch on a digit. -/
#control time : (let P := without (C521.faulty "words.h" "{ negate(z, opaque(" "{ if (digit & 1) negate(z, opaque(" runs) "modulus.c:all_zero"
    !P.funcs.isEmpty && !quiet P ["modulus.c:all_zero"] ((hidden portable521).map fun u => (u.name, []))) = true
end

section
open C384 Ifma384 Seam.Ifma384
def choicePasses (P : Program) (s : ℕ) : Bool := P.funcs.length < 9 || runWays P rules [] (choice 384) [Plot.treeOf (fun π => (runWay P rules [] (choice 384) π).isSome) 7 []] Plot.fan (fans 0 0 (fun _ => true) (chosen bitsX86 (fieldWithout s 0)))
def asm (file a b : String) (f n : ℕ) : Program :=
  ahead <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0")
    (seeded (units'.take 4 ++ more ++ units'.drop 4) file a b ++ ("driver.c", joint 0 <| caller D (Ifma384.head 3) [(f, n)] ++ shim "fastp_run_ifma384" (runsFor D f n) Ifma384.free (paces D 3 f)) :: heads ++ C.system) (10 + more.length)
def asmPasses (P : Program) := overPasses P D T parts' numberJobs aids (numbers ++ Seam.lanes D T.length) (X86.Ifma.le 8)
def onAsm (file a b : String) (f n : ℕ) : Bool := let P := asm file a b f n; 9 ≤ P.funcs.length && P.funcs != (asm "" "a" "a" f n).funcs && !asmPasses P f n

/-- the text as it is passes over the assembly. -/
#control passing_over : [(0, 0), (1, 0), (3, 20), (3, 32), (4, 32)].all (fun (f, n) => asmPasses (asm "" "a" "a" f n) f n) = true

/-- a bit of d, of the seed or of a table in PACE; COLD kept. -/
#control paced : (onAsm "curve.c" "  return run(c, PUBLIC_KEY" "  m->w[PACE] |= d[0] & 1;\n  return run(c, PUBLIC_KEY" 0 0 && onAsm "curve.c" "  return run(c, routine(c, TIMES) ? ECDH_BY : ECDH, m" "  m->w[PACE] |= m->tables[0] & 2;\n  return run(c, routine(c, TIMES) ? ECDH_BY : ECDH, m" 1 0 &&
    onAsm "curve.c" "  return run(c, routine(c, TIMES) ? ECDH_BY : ECDH, m" "  m->w[PACE] |= seed[0] & 8;\n  return run(c, routine(c, TIMES) ? ECDH_BY : ECDH, m" 1 0 && onAsm "curve.c" "  m->w[PACE] &= ~(uint64_t)COLD;\n" "" 1 0) = true

/-- over the assembly, the wrong program, tables in the wrong place, r + p for r + n. -/
#control assembly : (onAsm "curve.c" "ECDH_BY : ECDH, m" "ECDH_BY : ECDH_PREPARED, m" 1 0 && onAsm "ifma.c" "+ at % 8 :" "+ (at + 1) % 8 :" 1 0 &&
    onAsm "curve.c" "fastp_add(r, r, SLOT_AT(m, N))" "fastp_add(r, r, SLOT_AT(m, P))" 3 32) = true

/-- PACE out of range, the start from another table, no second way for an inconclusive sum. -/
#control paces : (onAsm "curve.c" "  return run(c, PUBLIC_KEY" "  m->w[PACE] |= 16;\n  return run(c, PUBLIC_KEY" 0 0 && onAsm "comb.c" "a + s->at[s->count], 1, last(s)" "b + s->at[s->count], 1, last(s)" 4 32 &&
    onAsm "curve.c" "  run(c, ONCE_BOTH_SUM, m, m->tables, 0, 0, 0);\n  if (!is_zero(SLOT_AT(m, T3))) return" "  run(c, ONCE_BOTH_SUM, m, m->tables, 0, 0, 0);\n  return" 3 32) = true

/-- a word that is taken to survive a run, the memory off its cache line, no zeros at a refusal. -/
#control seams : (onAsm "curve.c" "    run(c, ONCE_COMB, m, 0, 0, 0, 0);" "    uint64_t j = m->w[400];\n    run(c, ONCE_COMB, m, 0, 0, 0, 0);\n    m->w[SLOT * P] ^= j ^ m->w[400];" 1 0 &&
    onAsm "curve.c" "(w->opaque + (-(uintptr_t)w->opaque / 8 & 7))" "(w->opaque + 3)" 0 0 && onAsm "curve.c" "memset(shared, 0, (size_t)c->size)" "(void)shared" 1 0) = true

/-- a result that depends on what the work area or the words behind the programs held, and a run that is not called through the member of the field. -/
#control unmarked : (onAsm "curve.c" "  uint64_t *u2 = SLOT_AT(m, T1);" "  uint64_t *u2 = SLOT_AT(m, T1);\n  if (m->w[MEMORY - 1] == 77) return 0;" 3 20 &&
    onAsm "curve.c" "  uint64_t *u2 = SLOT_AT(m, T1);" "  uint64_t *u2 = SLOT_AT(m, T1);\n  if (c->store[c->base[PUBLIC] - 1] == 77) return 0;" 3 20 &&
    onAsm "curve.c" "  int status = field_of(c)->run(op, m->w," "  machine *f = field_of(c)->run;\n  int status = f(op, m->w," 0 0) = true

/-- the last word of the memory taken to survive, tables inside the memory, another pointer for the cache line (not read), the choice of a field. -/
#control places : (onAsm "curve.c" "    run(c, ONCE_COMB, m, 0, 0, 0, 0);" "    uint64_t j = m->w[MEMORY - 1];\n    run(c, ONCE_COMB, m, 0, 0, 0, 0);\n    m->w[SLOT * P] ^= j ^ m->w[MEMORY - 1];" 1 0 &&
    onAsm "curve.c" "m->tables" "(m->w + 7000)" 1 0 &&
    (C521.faulty "curve.c" "(memory *)(w->opaque + (-(uintptr_t)w->opaque / 8 & 7));" "0;\n  uint64_t *z = w->opaque + 1;\n  m = (memory *)((z + (-(uintptr_t)z / 8 & 7)) - 1);" "").funcs.isEmpty &&
    choicePasses (Text.Ifma384.plain "") 0 && !choicePasses (C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0")
      (seeded (units'.take 4 ++ more ++ units'.drop 4) "curve.c" "cpu & FASTP_MULX && cpu & FASTP_AVX2" "cpu & FASTP_AVX2" ++ ("driver.c", "") :: heads ++ C.system) (10 + more.length)) 0) = true

def unchosen := C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0")
  (seeded (units'.take 4 ++ more ++ units'.drop 4) "curve.c" "c->field == choose(c->bits, (unsigned)c->constants[CPU])" "1" ++ ("driver.c", caller portable384 (image.head!.set 109 2) [(3, 32)]) :: heads ++ C.system) (10 + more.length)
/-- the test of the field against cpu left out. -/
#control field : (!unchosen.funcs.isEmpty && !refusalPasses unchosen portable384 3 32) = true
def built (a b driver : String) (others := "") := (if driver == "" then id else ahead) <| C.Program.ofC (C.switches s!"gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0 {others}")
  (seeded (units'.take 4 ++ more ++ units'.drop 4) "curve.c" a b ++ ("driver.c", if driver == "" then "" else joint 0 driver) :: heads ++ C.system) (10 + more.length)
/-- a field above the chosen one, no stamp for fields in assembly, no test that a field is built, a value of cpu that accepts all, the bytes behind the point of a key,
a byte of d written after the last run, the cache line of another place. -/
#control more_cases : ([((Ifma384.head 3).set 109 2, "c->field == choose(", "c->field >= choose("),
      ((Ifma384.head 3).set stampAt 1, "c->stamp == stamp(c)", "(c->field > 1 || c->stamp == stamp(c))")].all (fun (h, x, y) =>
      let P := built x y (caller D h [(0, 0)]); 9 ≤ P.funcs.length && !refusalPasses P D 0 0) &&
    !choicePasses (built "cpu & FASTP_IFMA && fastp_fields[KIND_IFMA + wide]->run" "cpu & FASTP_IFMA" "" (leftOut 1)) 1 &&
    onAsm "curve.c" "  uint64_t *u2 = SLOT_AT(m, T1);" "  uint64_t *u2 = SLOT_AT(m, T1);\n  if (m->w[CPU] == 3) return 0;" 3 20 &&
    onAsm "curve.c" "  if (k->stamp != c->stamp || scalars" "  if (k->point[131] && c->size < 66) return 0;\n  if (k->stamp != c->stamp || scalars" 4 32 &&
    (let P := built "  return run(c, routine(c, TIMES) ? ECDH_BY : ECDH, m, m->tables, d, 0, shared);" "  int s = run(c, ECDH, m, m->tables, d, 0, shared);\n  m->w[0] = d[0];\n  return s;"
        (caller D (Ifma384.head 3) [(1, 0)] "own" "0" true ++ (shim "fastp_run_ifma384" (runsOf D 0) Ifma384.free (paces D 3 1)).replace "g(in, left);" "__builtin_memset(left, 0, 8 * MEMORY);");
      9 ≤ P.funcs.length && !leftPasses P D ((unread numberJobs).map (·.sum) ++ outsides D 0 (T.length + parts'.length)) 1 0 fun _ => false) &&
    (built "static memory *memory_of(const curve *c, fastp_work *w) {\n  memory *m = (memory *)(w->opaque + (-(uintptr_t)w->opaque / 8 & 7));"
      "typedef struct ALIAS { uint64_t opaque[8927]; } inner;\nstatic uint64_t *line(inner *z) { return (z->opaque + (-(uintptr_t)z->opaque / 8 & 7)); }\nstatic memory *memory_of(const curve *c, fastp_work *w) {\n  memory *m = (memory *)(line((inner *)(w->opaque + 1)) - 1);" "").funcs.isEmpty) = true
/-- and so do these. -/
#control unchanged_over : ([(Ifma384.head 3).set 109 2, (Ifma384.head 3).set stampAt 1].all (fun h => refusalPasses (built "a" "a" (caller D h [(0, 0)])) D 0 0) && choicePasses (built "a" "a" "" (leftOut 1)) 1 &&
    refusalPasses (C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0")
      (units'.take 4 ++ more ++ units'.drop 4 ++ ("driver.c", caller portable384 (image.head!.set 109 2) [(3, 32)]) :: heads ++ C.system) (10 + more.length)) portable384 3 32 &&
    leftPasses (built "a" "a" (caller D (Ifma384.head 3) [(1, 0)] "own" "0" true ++ (shim "fastp_run_ifma384" (runsOf D 0) Ifma384.free (paces D 3 1)).replace "g(in, left);" "__builtin_memset(left, 0, 8 * MEMORY);"))
      D ((unread numberJobs).map (·.sum) ++ outsides D 0 (T.length + parts'.length)) 1 0 fun _ => false) = true

end

end NistP.Small.Text.Faults
