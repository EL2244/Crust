import NistP.Small.Rust.Watch
import NistP.Small.Check.InitC
import NistP.Small.Check.ExtraText
import NistP.Small.Check.ExtraApi
/-! # Secrets in multiply (6), public_keys8 (8) and sign8 (9) reach only the runs that are made for them, and stay nowhere in the work area: the C as clang lowers it -/
namespace NistP.Small.Extra.Watch
open NistP.Edge NistP.Small.Llvm NistP.Small.Text NistP.Small.Taint NistP.Small.Watch

def x86 : String := include_str "x86.ll"
def a64 : String := include_str "a64.ll"

variable (D : Dump) (a n : ℕ) (mode : Small.Watch.Mode)
/-- The inputs: 72 words as for the first six calls, G's secret tables, the rows of d, k and the digests, the output and the work area as they were, any words for the rest of curve and extra. -/
def rowsAt : ℕ := 72 + if a = 6 then 0 else D.words 1
def ownAt : ℕ := rowsAt D a + 2 * D.form.size + n
def freshAt : ℕ := ownAt D a n + 2 * D.form.size + workWords
def inputs : ℕ := 8 * (freshAt D a n + curveWords + extraWords)
def results : ℕ := 8 * cellsOf (outBytes D.form.size a n)
def size : ℕ := results D a n + 8 * stack 0 + Small.Watch.bytes 0 + 8 * (givenWords + 52000 + extraWords)
def name : String := s!"fastp_call{a}_{n}"
/-- d, the rows and the seed, unless known, are secret. -/
def toldAt : List (ℕ × ℕ) := (if mode = .known then [(8 * 27, 8 * (rowsAt D a - 27))] else [(8 * 27, 8 * 18), (8 * 49, 8 * (rowsAt D a - 49))]) ++ [(8 * ownAt D a n, inputs D a n)]
def told (o : ℕ) : Bool := (toldAt D a n mode).any fun r => r.1 ≤ o && o < r.1 + r.2

/-- The runs of the call.  The run that reads eight digests (198) leaves secrets in all cells but the constants; the run that signs is shown the constants alone. -/
def before (field lowered : String) : String :=
  let runs := if a = 6 then [9, 10, 20] else if a = 8 then [21] else [198, 22]
  (((watcher s!"fastp_run_{field}" (runs.map fun i => (i, (D.strided n).run (if i = 198 then 98 else i))) mode false (!arm lowered)).replace
    s!"  if (!{(mode == .derived).toNat}) fastp_show_words(m, SLOT * T2), " s!"  if (number == 22) fastp_show_words(m, SLOT * T0); else if (!{(mode == .derived).toNat}) fastp_show_words(m, SLOT * T2), ").replace "number == 0 ||" "number == 21 ||").replace
    "  if (number >= 100) {" "  if (number == 198) {
    copy(own, m, MEMORY);
    int status = fastp_machine(program, own, tables, in0, in1, 0);
    copy(m + SLOT * T0, own + SLOT * T0, MEMORY - SLOT * T0);
    for (int i = 0; i < 9; i++) W[24] |= own[SLOT * T2 + i];
    return status;
  }
  if (number >= 100) {"

/-- The work area lies skew words behind a cache line.  If other, the extra has another stamp than the curve. -/
def caller (head : List ℕ) (skew : ℕ) (other arm : Bool) (objects : ℕ) : String :=
  let (s, len, one) := (D.form.size, outBytes D.form.size a n, a == 6)
  let text := Rust.declared ++ array "head" head ++ arrays D ++ s!"int fastp_c{a}(uint64_t *W, uint8_t *B, uint64_t c, uint64_t e, uint64_t w, uint64_t o, uint64_t d, uint64_t k, uint64_t x, uint64_t n);
int {name a n}(const uint64_t *in, uint64_t *out) \{
  uint64_t W[{32 + room + curveWords + 8 + workWords + extraWords}];
  uint8_t B[{34 * s + 8 * n + 256}], made[{len + 8}] = \{0};
  W[0] = {objects}, W[1] = {8 * (32 + room)}, W[2] = 0;
  uint64_t c = fastp_born(W, B, {8 * curveWords}, 0), w = fastp_born(W, B, {8 * (skew + workWords)}, 0), e = fastp_born(W, B, {8 * extraWords}, 0);
  uint64_t d = fastp_born(W, B, {if one then s else 8 * s}, 1), k = fastp_born(W, B, {if one then 32 else 8 * s}, 1), digest = fastp_born(W, B, {8 * n}, 1), point = fastp_born(W, B, {2 * s}, 1), o = fastp_born(W, B, {len}, 1);
  uint64_t *work = fastp_at(W, B, w + {8 * skew}), *p = fastp_at(W, B, e);
  uint8_t *own = fastp_bytes(W, B, o), *xy = fastp_bytes(W, B, point);
  copy(fastp_at(W, B, c), in + {freshAt D a n}, {curveWords}), copy(p, in + {freshAt D a n + curveWords}, {extraWords});
  copy(fastp_at(W, B, c), head, {known D head}), copy(fastp_at(W, B, c) + {head.length + Init.up (D.words 0)}, in + 72, {rowsAt D a - 72});
  p[0] = head[{stampAt}] ^ {other.toNat};
{String.join (D.more.zipIdx.map (fun x => s!"  copy(p + {x.1.1}, more{x.2}, {x.1.2.length});\n") ++ D.halves.map fun x => s!"  p[{x.1 / 2}] = half_of(p[{x.1 / 2}], {x.1 + 1}) << {32 * ((x.1 + 1) % 2)} | (uint64_t){x.2}u << {32 * (x.1 % 2)};\n")}  copy(work, in + {ownAt D a n + 2 * s}, {workWords});
  unpack(own, in + {ownAt D a n}, {len}), unpack(fastp_bytes(W, B, digest), in + {rowsAt D a + 2 * s}, {8 * n});
  unpack(fastp_bytes(W, B, d), in + {if one then s!"0, {s}" else s!"{rowsAt D a}, {8 * s}"}), unpack(fastp_bytes(W, B, k), in + {if one then "45, 32" else s!"{rowsAt D a + s}, {8 * s}"}); /* in multiply the seed */
  unpack(xy, in + 27, {s}), unpack(xy + {s}, in + 36, {s});
  int status = fastp_c{a}(W, B, c, e, w + {8 * skew}, o, d, {if mode = .null then "0" else "k"}, {if one then "point" else "digest"}, {n});
  for (int i = 0; i < {len}; i++) made[i] = own[i];
  for (int i = 0; i < {cellsOf len}; i++) out[i] = packed(made + 8 * i);
  return status;
}\n"
  let text := if mode = .unfit ∧ !other then text.replace "  int status = " s!"  uint64_t *unfit = fastp_at(W, B, c), *stamp = unfit + {stampAt};\n  if (in[63] & 4) \{ if (in[63] & 2) unfit[{numberAt}] &= ~(uint64_t)14; else \{ int b = 63; while (b > 9 && in[63] >> 3 != (uint64_t)(63 - b)) b -= 9; *stamp ^= (uint64_t)1 << b; } } else if (in[63] & 2) *stamp ^= 1; else *stamp = 0;\n  int status = " else text
  ((Small.Watch.shown D text one.toNat (results D a n / 8) "work" workWords "xy" [("fastp_at(W, B, c)", curveWords), ("p", extraWords), ("fastp_at(W, B, w)", skew)] skew "c" ["d", "k", "digest"] ["c", "e", "d", "k", "digest", "point"]
    "0" "o" (mode == .unfit || mode == .null) (!arm) arm).replace s!"{8 * (givenWords + 52000)}" s!"{8 * (givenWords + 52000 + extraWords)}").replace s!"i < {Small.outBytes s one.toNat}; i++) show(made" s!"i < {len}; i++) show(made"

/-- A case: cpu, call, length of the digests, mode, and whether the extra is of another curve -/
abbrev Case := ℕ × ℕ × ℕ × Small.Watch.Mode × Bool
def program (heads : List (String × String)) (head : ℕ → List ℕ) (lowered field : String) (dump : ℕ → Dump) (x : Case) : Program :=
  let (cpu, a, n, mode, other) := x
  let P := Clang.program (Llvm.carried lowered) field (heads ++ C.system) (fun o => caller (dump cpu) a n mode (head cpu) ((cpu + a) % 8) other (arm lowered) o ++ before (dump cpu) a n mode field lowered) 165
  let by' (f : String) (l : List ℕ) (more : List Code := []) : Func := ⟨10, 10, .ret (flat s!"@fastp_{f}" (l.flatMap (fun i => [.get i, k 0]) ++ more))⟩
  watched s!"fastp_run_{field}" (Small.Watch.marked (Small.Watch.clearing lowered) { P with funcs := P.funcs ++
    [("fastp_c6", by' "multiply" [2, 3, 4, 5, 6, 8, 7]), ("fastp_c8", by' "public_keys8" [2, 3, 4, 5, 6]), ("fastp_c9", by' "sign8" [2, 3, 4, 5, 6, 7, 8] [.get 9])] })

def first : ℕ := if mode = .derived then size D a n else results D a n
/-- Calls that succeed and that fail; if unfit, without a seed or with digests that are too long, calls that fail. -/
def endings (other : Bool) : List (Far × List (ℕ × ℕ × UInt8) × ℕ) :=
  if mode = .unfit ∨ mode = .null ∨ longest D.form.bits < n then (if mode = .unfit ∧ !other then [1, 3, 5, 7] else [1]).map (.blank, input · none, 1) else ways (a == 6).toNat
/-- As Watch.Watched: two calls that differ in d, k, the digests and the seed show the same, with what the watcher shows, and unless derived leave the same on the stack, in the work area, the curve, the extra and the point,
and end cleared; they do nothing that watcher, guard and shown refuse; there are such calls. -/
def Watched (dump : ℕ → Dump) (x : Case) (P : Program) : Prop :=
  let (cpu, a, n, mode, other) := x
  (∀ X, Machine X "fastp_machine" (a != 6) → Alike P X (name a n) (inputs (dump cpu) a n) (size (dump cpu) a n) (first (dump cpu) a n mode) (told (dump cpu) a n mode)) ∧
    ∀ w ∈ endings (dump cpu) a n mode other, Goes P (name a n) (inputs (dump cpu) a n) (size (dump cpu) a n) w.1 w.2.1 w.2.2
def cases (bits : ℕ) (cpus : List ℕ) : List Case := cpus.flatMap fun u =>
  [(u, 6, 0, .kept, false), (u, 6, 0, .known, false), (u, 6, 0, .derived, false), (u, 6, 0, .null, false), (u, 8, 0, .kept, false), (u, 9, 32, .kept, false), (u, 9, 64, .kept, false), (u, 9, longest bits + 1, .kept, false)] ++
    [6, 8, 9].flatMap fun a => [(u, a, 32 * (a / 9), .unfit, false), (u, a, 32 * (a / 9), .unfit, true)]

def jobs (dump : ℕ → Dump) (x : Case) (P : Program) : List Step.Job :=
  let (cpu, a, n, mode, other) := x
  Step.alike P "fastp_machine" (a != 6) (name a n) (inputs (dump cpu) a n) (size (dump cpu) a n) (first (dump cpu) a n mode) (toldAt (dump cpu) a n mode) ::
    (endings (dump cpu) a n mode other).map (Step.going P (name a n) (inputs (dump cpu) a n) (size (dump cpu) a n))
theorem allOf {dump l P} (h : Step.All l P (jobs dump)) : ∀ x ∈ l, Watched dump x (P x) := fun x hx =>
  ⟨fun _ => (h x hx).alike (.head _) fun r hr o h1 h2 _ => List.any_eq_true.2 ⟨r, hr, by simp [h1, h2]⟩, fun w hw => (h x hx).goes (.tail _ (List.mem_map_of_mem hw))⟩

end NistP.Small.Extra.Watch
