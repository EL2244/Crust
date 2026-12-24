import NistP.Small.Check.ExtraText
/-! # Calls that leave curve, extra and inputs as they were (part of the statements) -/
namespace NistP.Small.Extra.Form
open Text

/-- The driver text, which is stuck unless the call leaves curve, extra and the inputs beside the output as they were.  Of curve and extra it compares the words at places that word 63 of the input names,
which nothing else reads.  The words of the curve that it does not lay repeat those of the work area. -/
def kept (F : Form) (text : String) : String :=
  let l := F.arrays.filter (·.1 != F.out)
  let each (f : String) := String.join (l.map fun x => s!", {f}(was_{x.1}, {x.1}, {x.2.1})")
  edits text [
    ("static int call(", s!"static void fill(uint64_t *z, const uint64_t *x) \{ for (int j = 0; j < {curveWords}; j += 8192) copy(z + j, x, {curveWords} - j < 8192 ? {curveWords} - j : 8192); }
static void look(uint64_t *z, const uint64_t *c, const uint64_t *e, uint64_t j) \{ z[0] = c[j & 32767], z[1] = c[{curveWords - 16384} + (j & 16383)], z[2] = e[j & 8191], z[3] = e[{extraWords - 512} + (j & 511)]; }
static void keep(uint8_t *z, const uint8_t *x, int n) \{ __builtin_memcpy(z, x, (unsigned long)n); }
static void equal(const uint8_t *a, const uint8_t *b, int n) \{ for (int i = 0; i < n; i++) if (a[i] ^ b[i]) __builtin_trap(); }
static int call("),
    ("  copy(c->opaque, head, ", "  fill(all, w.opaque), copy(c->opaque, head, "),
    ("  int status =", s!"  uint64_t was[4], now[4];
  uint8_t {", ".intercalate (l.map fun x => s!"was_{x.1}[{x.2.1}]")};
  look(was, all, e.opaque, in[63]){each "keep"};
  int status ="),
    (s!"  for (int i = 0; i < {F.bytes}; i++) made[i]", s!"  look(now, all, e.opaque, in[63]), alike(was, now, 4){each "equal"};
  for (int i = 0; i < {F.bytes}; i++) made[i]")]

end NistP.Small.Extra.Form
