import NistP.Small.Check.Flat
import NistP.Small.Check.Forget
/-! # What the run on secrets gave, beside what the call returns: the driver (part of the statements) and the check -/
namespace NistP.Small.Returns
open NistP.Edge NistP.Edge.Sym NistP.Small.Llvm NistP.Small.Text

/-- 32 words of W behind the table, which lie in no object: the number of runs on secrets, and the status and output of the last. -/
def notes : Nat := 32 + room

/-- Stands before the shim, and notes what a run on secrets gives. -/
def noting (symbol : String) (runs : List (Nat × Run)) (free paces : List Nat) (among : List Nat := []) (highs : Nat → List Nat := fun i => (pacesOf i).map (· / 16)) : String :=
  shim "fastp_shim" runs free paces among highs ++ s!"int {symbol}(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t *W) \{
  int n = -1;\n" ++ String.join ((runs.filter fun (i, r) => i < 100 && r.secret).map fun (i, r) => s!"  if (same(program, program{i}, {r.prog.length})) n = {r.out};\n") ++
  s!"  int status = fastp_shim(program, m, tables, in0, in1, out);
  if (n < 0) return status;
  uint8_t made[136] = \{0};
  for (int i = 0; i < n; i++) made[i] = out[i];
  for (int i = 0; i < 17; i++) W[{notes + 2} + i] = packed(made + 8 * i);
  W[{notes}]++, W[{notes + 1}] = 0;
  if (status) W[{notes + 1}] = 1;
  return status;
}\n"

/-- The driver text, with the notes behind its k words of output: the output of the run, the number of runs, the status. -/
def showing (text : String) (k : Nat) : String :=
  ((text.replace "uint64_t W[" "uint64_t W[32 + ").replace s!"W[1] = {8 * notes}," s!"W[1] = {8 * (notes + 32)},").replace "  int status = " s!"  for (int i = 0; i < 32; i++) W[{notes} + i] = 0;\n  int status = "
    |>.replace "  return status;" s!"  copy(out + {k}, W + {notes + 2}, {k}), copy(out + {2 * k}, W + {notes}, 2);\n  return status;"
def cells (D : Dump) (a : Nat) : Nat := cellsOf (outBytes D.form.size a)
def entry (D : Dump) (a n : Nat) : Sum := let u := Text.entry D a n; { u with objs := u.objs.map fun h => if h.out then { h with len := 8 * (2 * cells D a + 2) } else h }

def equal (g : Isa.Fn) (l l' : List Nat) : Bool := l.map (g.outs.getD · (.c 0)) == l'.map (g.outs.getD · (.c 0))
/-- No call takes path π, which tests one word twice; or it ends without a run in status 1, or after one run in its status, and with its output but after a failure. -/
def leafOk (k : Nat) (π : List Bool) (g : Isa.Fn) : Bool :=
  let t := π.length
  let is (i : Nat) (v : Isa.W) := g.outs[t + i]? == some (.c v)
  ([false, true].any fun b => π[t - 2]? == some b && π[t - 1]? == some (!b)) && equal g [t - 2] [t - 1] || g.outs.length == t + 2 * k + 3 &&
    (is (2 * k + 2) 1 && (is (2 * k) 0 || is (2 * k) 1 && is (2 * k + 1) 1) || is (2 * k + 2) 0 && is (2 * k) 1 && is (2 * k + 1) 0 && equal g (List.range' t k) (List.range' (t + k) k))
def ways (D : Dump) (a n : Nat) : List (List Bool) := let m := min n D.form.size
  (Expect.paths (Expect.api unit D.consts a m)).flatMap fun π => if settledAt D a m π then [π] else [[true, true], [true, false], [false, true], [false, false]].map (π ++ ·)
def pathsOk (P : Program) (D : Dump) (sums : List Sum) (a n : Nat) : Bool :=
  let (u, l) := (entry D a n, ways D a n)
  (spanned (fun π => (pathFn (pathEnv P rules sums u π) u 1000000).filter (leafOk (cells D a) π)) l 0 0 (fun _ => true) 9 []).isSome

end NistP.Small.Returns
