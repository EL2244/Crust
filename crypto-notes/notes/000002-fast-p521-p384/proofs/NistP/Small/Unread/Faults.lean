import NistP.Small.Clang.ReadFaults
import NistP.Small.Unread.TextIfma384
import NistP.Small.Unread.Lowered
import NistP.Small.Routed.Text
import NistP.Small.Clang.Ifma384
import NistP.Small.Rust.TunedIfma384
import NistP.Kernel.Written
/-! # Controls: code that reads the text is refused -/
namespace NistP.Small.Unread
open NistP.Edge NistP.Small.Watch
set_option maxRecDepth 100000

def seeded (a b : String) : Bool := let P := textIfma384 0 (·.replace a b); P != textIfma384 0 && 9 ≤ P.funcs.length && !passes P
def key := "return run(c, KEY_BY, m, text_of(c), d, 0, point);"
#control text_passes : passes (textIfma384 0) = true
/-- A word of the text as a mask, as a test in verification, copied, or read by the run as an input; the address kept in memory; another caller; another unit that names the text. -/
#control text_refused : [seeded key s!"\{ const uint64_t *t = text_of(c); m->w[300] = t[0] & d[0]; {key} }",
    seeded "return run(c, ROUTINE_SUM, m, text_of(c), 0, 0, 0);" "{ const uint64_t *t = text_of(c); if (t[1]) return 0; return run(c, ROUTINE_SUM, m, t, 0, 0, 0); }",
    seeded key s!"\{ const uint64_t *t = text_of(c); memcpy(m->tables, t, 8); {key} }", seeded key "return run(c, KEY_BY, m, 0, (const uint8_t *)text_of(c), 0, point);",
    seeded key s!"\{ const uint64_t *t[1]; t[0] = text_of(c); m->w[300] = t[0][0]; {key} }", seeded "  c->stamp = stamp(c);" "  const uint64_t *t = text_of(c);\n  c->stamp = stamp(c) ^ t[0];",
    seeded "int fastp_new_comb(program *p, const shape *s, uint64_t *tables, int blind) {" "extern const uint64_t fastp_text384[];\nint fastp_new_comb(program *p, const shape *s, uint64_t *tables, int blind) {\n  blind += (int)fastp_text384[0];"].all id = true

def zen4 := Watch.inC "ifma384" (fun _ => Text.Ifma384.Tuned.dump 65569) []
def lowered (t : String) : Bool := let P := inC Text.C384.heads (Text.Ifma384.Tuned.head 65569) t zen4 65569 0 0 0; Step.accepts P (looks zen4 65569 (0, 0) P)
def onZeros (t : String) : Bool := let P := anyC Text.C384.heads (Text.Ifma384.Tuned.head 65569) (Rust.texted 1280 t) zen4 65569 0 0 0 .kept; Step.accepts P (anyLook zen4 65569 0 0 .kept P)
def crated (t : String) : Bool := let P := inRust (Rust.Ifma384.tuned 65569) t 69667 0 0 0; Step.accepts P (looks zen4 69667 (0, 0) P)
def tested (t : String) : String := t.replace "  %1 = insertvalue { ptr, i64 } poison, ptr %at.sroa.0.0, 0\n" "  %f1 = load i64, ptr %at.sroa.0.0, align 8\n  %f2 = icmp eq i64 %f1, 5\n  %1 = insertvalue { ptr, i64 } poison, ptr %at.sroa.0.0, 0\n"
/-- A test of the first word passes on zeros, and is refused here. -/
#control lowered_refused : (lowered Clang.x86 && crated Rust.x86 && peeking Clang.x86 != Clang.x86 && onZeros (peeking Clang.x86) && !lowered (peeking Clang.x86) && tested Rust.x86 != Rust.x86 && Clang.stillRead Rust.x86 (tested Rust.x86) && !crated (tested Rust.x86)) = true

end NistP.Small.Unread
