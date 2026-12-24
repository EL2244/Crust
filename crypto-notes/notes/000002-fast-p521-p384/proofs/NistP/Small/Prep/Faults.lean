import NistP.Small.Prep.Control
import NistP.Kernel.Written
namespace NistP.Small.Prep
open Isa NistP.Small.Text
set_option maxRecDepth 100000

/-- A stand-in for tests of the check: the tests of comb_of, then the runs and the calls of table that the dump lists. -/
def standing (D : Dump) (field : String) (i : Nat) : String :=
  let l := (D.writers.getD i []).zipIdx
  let (n, size) := (Seam.words D i, D.form.size)
  Text.packing ++ Text.array "constants" D.constants ++ Text.array "b" ((List.range 9).map fun j => D.b / 2 ^ (64 * j) % 2 ^ 64) ++
  String.join (l.map fun | (.run p, k) => Text.array s!"run{k}" p | _ => "") ++
  s!"int fastp_standing(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t *W);
int fastp_prepare{i}(const uint64_t *in, uint64_t *out) \{
  uint64_t m[MEMORY], t[9], W[23];
  uint8_t point[136] = \{0};
  copy(out, in + 18, {n + 18}), copy(m, in + 18 + {n + 18}, MEMORY), copy(m, constants, {D.constants.length});
  W[22] = 0;
  unpack(point, in, {size}), unpack(point + {size}, in + 9, {size});
  for (int i = 0; i < 17; i++) out[{n} + i] = packed(point + 8 * i);
  if ({i}) for (int j = 0; j < 4; j++) out[{n} + j] = 0;
  out[{n + 17}] = 0;
  fastp_set_bytes(m + SLOT * T0, point, {size}), fastp_set_bytes(m + SLOT * T1, point + {size}, {size});
  if (!fastp_sub(t, m + SLOT * T0, m + SLOT * P) || !fastp_sub(t, m + SLOT * T1, m + SLOT * P)) return 1;
  copy(m + SLOT * T3, b, 9);
  unpack(point, in + {seedAt D i}, 32), fastp_set_bytes(m + SLOT * T2, point, 32), m[SLOT * T2 + 4] = 1;\n" ++ String.join (l.map fun
    | (.run _, k) => s!"  fastp_standing(run{k}, m, 0, 0, 0, 0, W);\n" ++ if k = 0 then "  if (!is_zero(m + SLOT * T3)) return 1;\n" else ""
    | (.table [a, b, n, t, first, size, secret], _) => s!"  fastp_{field}.table(m, (vec)\{{a}, {n}}, (vec)\{{b}, {n}}, out + {t}, {first}, {size}, {secret});\n"
    | _ => "") ++ s!"  if ({i}) copy(out + {n}, in + {seedAt D i}, 4);\n  out[{n + 17}] = 1;\n  return 0;\n}\n"

/-- the check accepts the stand-in over each field. -/
#control accepted : ([0, 3].all fun i =>
    Ifma521.check 3 (Text.Ifma521.files 0 (standing (Text.Ifma521.dump 3) "ifma521" i ++ shim (Text.Ifma521.dump 3) "fastp_standing" i [109, 119, 129] 0)) C521.numberJobs i &&
    Ifma384.check 3 (Text.Ifma384.files 0 (standing (Text.Ifma384.dump 3) "ifma384" i ++ shim (Text.Ifma384.dump 3) "fastp_standing" i [109, 119, 129] 0)) C384.numberJobs i &&
    Ifma128521.check 16387 (Text.Ifma128521.files 0 (standing (Text.Ifma128521.dump 16387) "narrow521" i ++ shim (Text.Ifma128521.dump 16387) "fastp_standing" i [109, 119, 129] 0)) C521.numberJobs i &&
    Avx2521.check 34 (Text.Avx2521.files 0 (standing (Text.Avx2521.dump 34) "avx2521" i ++ shim (Text.Avx2521.dump 34) "fastp_standing" i [109, 119, 129] 0)) C521.numberJobs i &&
    Ifma128384.check 16387 (Text.Ifma128384.files 0 (standing (Text.Ifma128384.dump 16387) "narrow384" i ++ shim (Text.Ifma128384.dump 16387) "fastp_standing" i [109, 119, 129] 0)) C384.numberJobs i &&
    Avx2384.check 34 (Text.Avx2384.files 0 (standing (Text.Avx2384.dump 34) "avx2384" i ++ shim (Text.Avx2384.dump 34) "fastp_standing" i [109, 119, 129] 0)) C384.numberJobs i &&
    Mulx521.check 2 (Text.Mulx521.files 0 (standing (Text.Mulx521.dump 2) "mulx521" i ++ shim (Text.Mulx521.dump 2) "fastp_standing" i [109, 119, 129] 0)) C521.numberJobs i &&
    Mulx384.check 2 (Text.Mulx384.files 0 (standing (Text.Mulx384.dump 2) "mulx384" i ++ shim (Text.Mulx384.dump 2) "fastp_standing" i [109, 119, 129] 0)) C384.numberJobs i &&
    Neon521.check 4 (Text.Neon521.files 0 (standing (Text.Neon521.dump 4) "neon521" i ++ shim (Text.Neon521.dump 4) "fastp_standing" i [109, 119, 129] 0)) C521.numberJobs i &&
    Neon384.check 4 (Text.Neon384.files 0 (standing (Text.Neon384.dump 4) "neon384" i ++ shim (Text.Neon384.dump 4) "fastp_standing" i [109, 119, 129] 0)) C384.numberJobs i &&
    Words384.check 268 (Text.Words384.files 0 (standing (Text.Words384.dump 268) "words384" i ++ shim (Text.Words384.dump 268) "fastp_standing" i [109, 119, 129] 0)) C384.numberJobs i &&
    Sve521.check 2052 (Text.Sve521.files 0 (standing (Text.Sve521.dump 2052) "sve521" i ++ shim (Text.Sve521.dump 2052) "fastp_standing" i [109, 119, 129] 0)) C521.numberJobs i &&
    Sve384.check 2052 (Text.Sve384.files 0 (standing (Text.Sve384.dump 2052) "sve384" i ++ shim (Text.Sve384.dump 2052) "fastp_standing" i [109, 119, 129] 0)) C384.numberJobs i) = true

def seeded (i : ℕ) (a b : String) : Bool :=
  let P := Text.Mulx521.files 0 ((standing (Text.Mulx521.dump 2) "mulx521" i).replace a b ++ shim (Text.Mulx521.dump 2) "fastp_standing" i [109, 119, 129] 0)
  P.funcs.length < 9 || Mulx521.check 2 P C521.numberJobs i

/-- and refuses faults: a test left out or turned, x for y, another b, a cell changed between runs, an entry out of place, another point kept, a wrong status or mark of validity, a random scale without its top word or from other bytes, no seed kept, a seed kept on refusal. -/
#control refused : [seeded 0 "if (!is_zero(m + SLOT * T3)) return 1;" "", seeded 0 "if (!is_zero(" "if (is_zero(", seeded 3 " || !fastp_sub(t, m + SLOT * T1, m + SLOT * P)" "",
    seeded 3 "m + SLOT * T1, m + SLOT * P" "m + SLOT * T1, m + SLOT * N", seeded 0 "T1, point + 66" "T1, point", seeded 3 "T3, b, 9" "T3, b + 1, 9",
    seeded 3 "fastp_standing(run1," "m[FIELD_AT + 12] = 0, fastp_standing(run1,", seeded 3 "out + 0, 0," "out + 0, 1,", seeded 0 "packed(point + 8 * i)" "packed(point + 8 * (i / 2))",
    seeded 0 "return 0;\n}" "return 1;\n}", seeded 3 "] = 0;\n  fastp_set_bytes" "] = 1;\n  fastp_set_bytes", seeded 3 "fastp_standing(run1, m, 0, 0, 0, 0, W);" "",
    seeded 3 ", m[SLOT * T2 + 4] = 1" "", seeded 3 "T2, point, 32" "T2, point + 1, 32", seeded 3 "if (3) copy" "if (0) copy", seeded 3 "+ j] = 0;" s!"+ j] = in[{seedAt (Text.Mulx521.dump 2) 3} + j];"].any id = false

end NistP.Small.Prep
