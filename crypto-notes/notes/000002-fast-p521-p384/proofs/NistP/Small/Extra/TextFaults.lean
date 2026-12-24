import NistP.Small.Extra.Text.Mulx384
/-! # Faults in public.h and in the driver that the checks of the further calls refuse -/
namespace NistP.Small.Extra.Mulx384
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text C384 Seam.Mulx384 Text.Mulx384
set_option maxRecDepth 100000

/-- The program of call a, with one edit in public.h -/
def edited (a n : ℕ) (old new : String) (shown := false) (left := "g(in, left);") (seed := "seed") : Program :=
  let G := form (at' 2 n) a n "own" seed
  ahead <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3") (units'.take 4 ++ more ++ units'.drop 4 ++
    ("driver.c", joint 3 (G.looseCaller (at' 2 n) (Text.Mulx384.head 2) (shown := shown) ++ (shim (Seam.field "mulx384").run (G.runs.map fun i => (i, (at' 2 n).run i)) (169 :: Text.Mulx384.free) (Extra.paces 2)).replace "g(in, left);" left)) ::
    heads.map (fun h => (h.1, if h.1 == "public.h" then edits h.2 [(old, new)] else h.2)) ++ C.system) (10 + more.length)
def r : ℕ := T.length + parts'.length
def answered (a n : ℕ) (old new : String) : Bool :=
  let (D, seed) := (at' 2 n, if a = 10 then "point" else "seed")
  let G := form D a n "own" seed
  let P := edited a n old new (seed := seed)
  P.funcs.length < 9 || passes (survey (hunting a n) Text.Mulx384.le (keyed (numbers ++ Seam.lanes Seam.Mulx384.D T.length)) (pickTable inlined (T ++ parts'.map some) 0) numberJobs r D
    [(P, G, trees D.consts a n, given D a n, a != 7 && a != 10, false, secrets a)])
def forgotten (a n : ℕ) (old new : String) : Bool :=
  let D := at' 2 n
  let G := form D a n
  (edited a n old new).funcs.length < 9 || runWays (edited a n old new true "__builtin_memset(left, 0, 8 * MEMORY);") rules ((unread numberJobs).map (·.sum) ++ outsides D G.runs r) (G.entry true) (left (trees D.consts a n)) Plot.fan
    (fans (if a = 6 then 27 else G.outAt) (cellsOf G.bytes) (fun _ => false) fun _ => true)

-- A text that is not read counts as passing, so that no fault is refused for that.
#control unchanged : (9 ≤ (edited 6 0 "drain();" "drain();").funcs.length && [(6, 0), (7, 0), (8, 0), (9, 32), (10, 2)].all (fun x : ℕ × ℕ => answered x.1 x.2 "drain();" "drain();") && [(6, 0), (8, 0), (9, 32)].all fun x : ℕ × ℕ => forgotten x.1 x.2 "drain();" "drain();") = true
#control wrong_answers : ([
  (6, 0, "memset(product, 0, 2 * (size_t)c->size);", "memset(product, 0, (size_t)c->size);"),
  (6, 0, "if (!seed || enter(c, m, seed, 0)) {", "if (!seed || (enter(c, m, seed, 0), 0)) {"),
  (6, 0, "run_extra(c, e, MULTIPLY, m, d, product)", "run_extra(c, e, MULTIPLY, m, point, product)"),
  (6, 0, "fastp_set_bytes(SLOT_AT(m, slot + 1), point + c->size, c->size);", "fastp_set_bytes(SLOT_AT(m, slot + 1), point, c->size);"),
  (7, 0, "if (enter(c, m, 0, 0)) return 1;\n  return 0;", "if (enter(c, m, 0, 0)) return 0;\n  return 1;"),
  (8, 0, "m, c->store + c->base[SECRET], d, 0, points)", "m, c->store + c->base[SECRET] + 8, d, 0, points)"),
  (8, 0, "e->start[EIGHT_KEYS], m", "e->start[EIGHT_SIGNATURES], m"),
  (9, 32, "c->base[SECRET], d, k, signatures)", "c->base[SECRET], k, d, signatures)"),
  (9, 32, "(uint64_t)length * (uint64_t)i << 48", "(uint64_t)n * (uint64_t)(i / 2) << 48"),
  (9, 32, "execute(c, op, m, 0, digests, 0, 0);", "execute(c, op, m, 0, k, 0, 0);"),
  (7, 0, "if (enter(c, m, 0, 0)) return 1;\n  return 0;", "if (enter(c, m, 0, 0)) return 1;\n  return routine(c, TIMES);"),
  (7, 0, "if (enter(c, m, 0, 0)) return 1;\n  return 0;", "if (enter(c, m, 0, 0)) return 1;\n  return (int)(c->constants[CPU] >> 16 & 1);"),
  (10, 2, "(uint8_t)(1 << k % 8)", "(uint8_t)(2 << k % 8)"),
  (10, 2, "multiples + size * (size_t)j, power", "multiples, power")].any fun x : ℕ × ℕ × String × String => answered x.1 x.2.1 x.2.2.1 x.2.2.2) = false
#control left_behind : ([
  (6, 0, "return run_extra(c, e, MULTIPLY, m, d, product);", "m->tables[700] = d[0];\n  return run_extra(c, e, MULTIPLY, m, d, product);"),
  (8, 0, "memory *m = memory_of(c, w);\n  return execute(c, e->store + e->start[EIGHT_KEYS]", "memory *m = memory_of(c, w);\n  m->piece[0] = d[100];\n  return execute(c, e->store + e->start[EIGHT_KEYS]"),
  (9, 32, "op[24] = END;", "op[24] = END, m->piece[1] = k[7];")].any fun x : ℕ × ℕ × String × String => forgotten x.1 x.2.1 x.2.2.1 x.2.2.2) = false

end NistP.Small.Extra.Mulx384
