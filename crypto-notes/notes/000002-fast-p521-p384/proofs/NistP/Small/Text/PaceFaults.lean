import NistP.Small.Text.Faults
/-! # Controls: the words that C hands to the machine, under the drivers that count its calls -/
namespace NistP.Small.Text.Faults
open Isa NistP.Edge C384 Ifma384 Seam.Ifma384

def under (cpu : ℕ) (a b : String) (f n : ℕ) := built a b (caller D (Ifma384.head cpu) [(f, n)] ++ shim "fastp_run_ifma384" (runsFor D f n) Ifma384.free (paces D cpu f))
def caught (cpu : ℕ) (a b : String) (f n : ℕ) : Bool := let P := under cpu a b f n; 9 ≤ P.funcs.length && P.funcs != (under cpu "a" "a" f n).funcs && !asmPasses P f n

#control passing_paces : [(1539, 0, 0), (8707, 0, 0), (8707, 4, 32), (579, 2, 32)].all (fun (u, f, n) => asmPasses (under u "a" "a" f n) f n) = true

/-- SHORT on P-384, MIXED turned or left out, PACED kept on P-384, COLD taken off before the first run or put back. -/
#control preferences : (caught 1539 "memory_of(c, w);\n  if (c->bits == 521) m->w[PACE]" "memory_of(c, w);\n  m->w[PACE]" 0 0 &&
    caught 8707 "? TO_WIDE : TO_PACED" "? TO_PACED : TO_WIDE" 0 0 && caught 8707 "[CPU], MIXED_AT, c" "[CPU], 14, c" 4 32 && caught 579 "if (c->bits == 384) m->w[PACE] &= " "if (c->bits == 385) m->w[PACE] &= " 2 32 &&
    caught 3 "  int status = field_of(c)" "  m->w[PACE] &= ~(uint64_t)COLD;\n  int status = field_of(c)" 0 0 && caught 3 "  return run(c, SIGN" "  m->w[PACE] |= COLD;\n  return run(c, SIGN" 2 32) = true

/-- the memory a line further, a read behind the curve, where the calls are counted, a constant changed, the inputs exchanged, the output given as an input, the program one word off. -/
#control handed : (caught 3 "  memcpy(m->w, c->constants" "  m = (memory *)(m->w + 8);\n  memcpy(m->w, c->constants" 0 0 && caught 3 "  return status;\n}\n\nstatic int run(" "  const uint64_t *z = c->store + 40879;\n  m->w[PACE] |= z[1] & 0;\n  return status;\n}\n\nstatic int run(" 2 32 &&
    caught 3 "  return run(c, SIGN" "  SLOT_AT(m, N)[0]++;\n  return run(c, SIGN" 2 32 && caught 3 "tables, in0, in1, out);\n  m->w" "tables, in1, in0, out);\n  m->w" 2 32 &&
    caught 3 "c->base[SECRET], d, k, signature" "c->base[SECRET], d, signature, signature" 2 32 && caught 3 "c->store + c->start[program], m," "c->store + c->start[program] + 1, m," 0 0) = true

/-- the inversions of signing not paired, paired by another bit, or by a bit of k. -/
#control pairs : (caught 3 "  if (!routine(c, BASE)) m->w[PACE] = also(" "  if (routine(c, BASE)) m->w[PACE] = also(" 2 32 && caught 3 "IFMA_AT, TO_PAIRED)" "IFMA_AT, TO_WIDE_PAIR)" 2 32 &&
    caught 35 "AVX2_AT, TO_WIDE_PAIR)" "AVX2_AT, 6)" 2 32 && caught 3 "  return run(c, SIGN" "  m->w[PACE] ^= (uint64_t)(k[0] & 1) << 4;\n  return run(c, SIGN" 2 32) = true

/-- a curve whose CHOICE is not that of its cpu is refused, but not without the test, or with a test of one byte; the program of a routine without the routine. -/
#control choices : (let refuses (x y : String) := let P := built x y (caller D ((Ifma384.head 3).set 169 1) [(0, 0)]); P.funcs.length < 9 || refusalPasses P D 0 0
    refuses "a" "a" && !refuses "c && c->constants[CHOICE] == choice(set_of(c), c->bits) ? c : 0" "c" && !refuses "c->constants[CHOICE] == choice(set_of(c), c->bits)" "!routine(c, BASE)" &&
    caught 3 "if (routine(c, BASE)) return run(c, KEY_BY" "if (!routine(c, BASE)) return run(c, KEY_BY" 0 0 && caught 3 "? ECDH_BY : ECDH" "? ECDH : ECDH_BY" 1 0) = true

end NistP.Small.Text.Faults
