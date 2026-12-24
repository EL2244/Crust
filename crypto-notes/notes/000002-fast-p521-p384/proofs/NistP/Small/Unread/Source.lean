import NistP.Small.Text.AnyForget
import NistP.Small.Step.Start
import NistP.Edge.System
import NistP.Edge.Layers
/-! # The C as text reads nothing through the address of the text that BASE loads -/
namespace NistP.Small.Unread
open Isa NistP.Edge NistP.Small.Text

/-- The address of the text is the value of a function outside. -/
def asked (s : String) : String := s.replace "extern const uint64_t fastp_text384[], fastp_text521[];"
  "const uint64_t *fastp_text(int bits);\n#define fastp_text384 fastp_text(384)\n#define fastp_text521 fastp_text(521)"
/-- All fields are f. -/
def one (f s : String) : String := ["field384", "field521", "mulx384", "mulx521", "ifma384", "ifma521", "avx2384", "avx2521", "neon384", "neon521", "sve384", "sve521", "words384", "narrow384", "narrow521"].foldl
  (fun s g => s.replace s!"&fastp_{g}," s!"&fastp_{f},") s

/-- The functions of fastp.h on a curve, but fastp_extend, with their arguments; a to e are places in one string of up to 1 MiB, and n is a number. -/
def calls : List String := ["public_key(&c, &w, s + a, s + b)", "ecdh(&c, &w, s + a, s + b, s + d, n ? s + e : 0)", "sign(&c, &w, s + a, s + b, s + d, s + e, n)",
  "verify(&c, &w, s + a, s + b, n, s + d)", "prepare_key(&c, &w, &key, s + a)", "verify_prepared(&c, &w, &key, s + a, n, s + b)", "prepare_peer(&c, &w, &peer, s + a, n ? s + b : 0)", "ecdh_prepared(&c, &w, s + a, s + b, &peer)",
  "check_point(&c, &w, s + a)", "multiply(&c, &extra, &w, s + a, s + b, s + d, n ? s + e : 0)", "public_keys8(&c, &extra, &w, s + a, s + b)", "sign8(&c, &extra, &w, s + a, s + b, s + d, s + e, n)",
  "decompress(&c, &extra, &w, s + a, s + b, n)", "multiples(&c, &extra, &w, s + a, s + b, (int)n)", "verify_multiples(&c, &extra, &w, s + a, (int)e, s + b, n, s + d)", "verify_even(&c, &extra, &w, s + a, s + b, n, s + d)",
  "check_claim(&c, &extra, &w, s + a)", "check_claims(&c, &extra, &w, &room, s + a, s + b, n)"]
def entry (i : ℕ) : String := s!"fastp_unread{i}"

/-- All objects hold words that fastp_any gives, the curve as a difference from head.  So does the memory after a run, as a function of the program, the memory before it
and the places of the inputs.  A run is not shown the tables. -/
def driver (symbols : List String) (head : List ℕ) : String :=
  Text.packing ++ array "head" head ++ "const uint64_t fastp_text384[] = {81985529216486895u}, fastp_text521[] = {81985529216486895u};
uint64_t fastp_any(uint64_t what, uint64_t x, uint64_t y), fastp_span(const void *p);
static uint64_t some(uint64_t what, uint64_t x, uint64_t y) { return fastp_any(what | 0, x | 0, y | 0) | 0; }
static void any(uint64_t *x, size_t n, uint64_t what) { for (size_t i = 0; i < n; i++) x[i] = some(what, i, 0); }
void fastp_any_number(uint64_t *w, const char *s) { uint64_t a = fastp_span(w), b = fastp_span(s); any(w, 9, some(9, a, b)); }
void fastp_any_pair(uint64_t *u, uint64_t *v, int h) {
  uint64_t k = (uint64_t)h;
  for (int i = 0; i < 18; i++) k = some(15, k, u[i]), k = some(15, k, v[i]);
  any(u, 18, some(16, k, 0)), any(v, 18, some(17, k, 0));
}
int fastp_any_comb(program *p, const shape *s, uint64_t *tables, int blind) {
  uint64_t h = some(10, (uint64_t)blind, 0), n = some(11, h, 0), k = some(13, h, 0);
  __builtin_prefetch(s);
  if (tables) any(tables, n, some(12, h, 0));
  if (p->memory) any(p->memory, MEMORY, k);
  return (int)(some(14, h, 0) & 4095);
}\n" ++ String.join (symbols.map fun f => s!"int {f}(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) \{
  uint64_t h = 0;
  (void)tables;
  if (in0) h = some(0, h, fastp_span(in0));
  if (in1) h = some(0, h, fastp_span(in1));
  h = some(0, h, fastp_span(program));
  for (int i = 0; program[i] & 255; i++) h = some(0, h, program[i]);
  for (int i = 0; i < MEMORY; i++) h = some(0, h, m[i]);
  for (int i = 0; i < MEMORY; i++) m[i] = some(1, h, (uint64_t)i);
  if (out) for (uint64_t i = 0; i < some(2, h, 0); i++) out[i] = (uint8_t)some(3, h, i);
  return (int)(some(4, h, 0) & 1);
}\n") ++ String.join (calls.zipIdx.map fun (x, i) =>
    let uses := [("key", "key"), ("peer", "peer"), ("extra", "extra"), ("room", "room")].filter fun o => (x.splitOn s!"&{o.1}").length > 1
    s!"int {entry i}(size_t size, size_t a, size_t b, size_t d, size_t e, size_t n) \{
  fastp_curve c;
  fastp_work w;
  uint8_t s[1 << 20];
  any(c.opaque, sizeof c / 8, 5), any(w.opaque, sizeof w / 8, 6);
  for (int i = 0; i < {head.length}; i++) c.opaque[i] ^= head[i];
  for (size_t i = 0; i < size; i++) s[i] = (uint8_t)some(7, i, 0);\n" ++ String.join (uses.map fun o => s!"  fastp_{o.1} {o.2};\n  any({o.2}.opaque, sizeof {o.2} / 8, 8 + sizeof {o.2});\n") ++ s!"  return fastp_{x};\n}\n") ++
  "int fastp_go(const uint64_t *in, uint64_t *out) { (void)in, (void)out; return fastp_unread0(256, 0, 160, 0, 0, 0); }\n"

/-- The checker cannot follow pointers that lie in memory: hex, shorten and fastp_new_comb write any words to the places that they are given.  fastp_span gives the bytes up to the end of an object. -/
def standing (P : Program) : Program := { P with funcs := ("fastp_span", ⟨1, 1, .ret (.span (.get 0))⟩) :: P.funcs.map fun f =>
  (f.1, (([("curve.c:hex", "fastp_any_number"), ("curve.c:shorten", "fastp_any_pair"), ("fastp_new_comb", "fastp_any_comb")].lookup f.1).bind (P.funcs.lookup ·)).getD f.2) }
/-- The functions that name g; all, if a constant does. -/
def naming (P : Program) (g : String) : List String := (P.funcs.filter fun f => (C.named f.2.body).contains g || P.data.any (·.2.contains (.val 8 (.fn g)))).map (·.1)
/-- Two constants hold the mark of the driver's arrays, which bear the names of the texts; nothing names them. -/
def unnamed (P : Program) : Bool := let l := (P.data.zipIdx.filter (·.1.2 == [.val 8 (.int 81985529216486895)])).map (·.2)
  l.length == 2 && P.funcs.all (fun f => f.2.body.rename id (fun g => if l.contains g then g + 1 else g) == f.2.body) && P.data.all (·.2.all fun | .val _ (.ptr p) => !l.contains p.blk | _ => true)
/-- Only text_of asks for the address, and only three functions call text_of. -/
def few (P : Program) : Bool := unnamed P && naming P "fastp_text" == ["curve.c:text_of"] && naming P "curve.c:text_of" == ["fastp_public_key", "fastp_sign", "curve.c:sum_by"]

def far : List String := ["fastp_any", "fastp_text"]
def entries : List (String × List ℕ) := (List.range calls.length).map (entry ·, [])
/-- For the search, null pointers among arguments point to constants. -/
def filled : Code → Code
  | .arg (.num 0) r => .arg (.glob 0) (filled r)
  | .arg a r => .arg (filled a) (filled r) | .call f l => .call f (filled l) | .seq a b => .seq (filled a) (filled b) | .ite c a b => .ite (filled c) (filled a) (filled b) | .loop a b => .loop (filled a) (filled b)
  | .scope x n k b => .scope x n k (filled b) | .set x a => .set x (filled a) | .ret a => .ret (filled a) | .cast s t a => .cast s t (filled a) | .bin o t a b => .bin o t (filled a) (filled b) | .store n a b => .store n a (filled b)
  | c => c
def search (P : Program) : Q.Plan × List (String × String) :=
  Q.find { P with funcs := ("fastp_span", ⟨1, 1, .ret (.span (.get 0))⟩) :: P.funcs.map fun f => (f.1, { f.2 with body := filled f.2.body }) } far ["fastp_any"] (fun _ _ => some (.ptr .all)) entries []

/-- For functions outside of which fastp_any depends on its arguments only and fastp_text gives anything, what the calls show does not depend on what fastp_text gives: nothing is read through it. -/
def Unread (P : Program) : Prop := few P = true ∧ ∀ X, Tame X far ["fastp_any"] → ∀ e ∈ entries, Quiet (standing P) X e.1 e.2 far
theorem Unread.of {P Q K} (f : few P = true) (hp : standing P = Q) (_ : Kernel.Hint (search Q).1 K) (h : quietBy K Q far entries ["fastp_any"] = true) : Unread P :=
  ⟨f, fun _ t => Planned.quiet ⟨K, hp ▸ h⟩ t⟩
/-- A call of public_key on head ends with status 0. -/
def go (P : Program) : List Step.Job := [Step.going (standing P) "fastp_go" 8 8 (.says 0, [], 0)]
theorem goes {P Q} (hp : standing P = Q) (h : Step.All [()] (fun _ => Q) fun _ Q => [Step.going Q "fastp_go" 8 8 (.says 0, [], 0)]) : Taint.Goes (standing P) "fastp_go" 8 8 (.says 0) [] 0 :=
  hp ▸ (h () (.head _)).goes (w := (.says 0, [], 0)) (.head _)

/-- The files of a field, with the edit e for tests -/
def program (target field : String) (units heads : List (String × String)) (symbols : List String) (head : List ℕ) (skew : ℕ) (e : String → String := id) : Program :=
  C.Program.ofC (C.switches s!"gcc13 {target} optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew{skew}")
    (units.map (fun u => (u.1, asked (one field (e u.2)))) ++ ("driver.c", driver symbols head) :: heads ++ C.system) (units.length + 1)
/-- For tests. -/
def passes (P : Program) : Bool := few P && quietBy (search (standing P)).1 (standing P) far entries ["fastp_any"]

end NistP.Small.Unread
