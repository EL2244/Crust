import NistP.Small.Extra.Watch
import NistP.Small.Extra.Crate
/-! # The same for the crate, as rustc lowers it -/
namespace NistP.Small.Extra.Watch
open NistP.Edge NistP.Small.Llvm NistP.Small.Text NistP.Small.Taint NistP.Small.Watch

/-- With the inputs of caller; store, Extra and its words begin as any words. -/
def crateCaller (D : Dump) (a n : ℕ) (curve extra : List ℕ × List ℕ) (loose : ℕ → String) (pad : ℕ) (x18 : Bool) (objects : ℕ) : String :=
  let (s, len, one, fresh) := (D.form.size, outBytes D.form.size a n, a == 6, freshAt D a n)
  let text := curveArrays curve ++ array "extra_words" extra.1 ++ array "more" extra.2 ++ s!"int {name a n}(const uint64_t *in, uint64_t *out) \{
{(laid D curve pad (34 * s + 8 * n) (rowsAt D a - 72) fresh objects).replace "  copy(fastp_at(W, B, c), curve_words"
  s!"  copy(fastp_at(W, B, store), in + {fresh}, {pad + Rust.curveRoom}), copy(fastp_at(W, B, e), in + {fresh + curveWords}, {extraRoom}), copy(fastp_at(W, B, words), in + {fresh + curveWords + extraRoom}, {programRoom});\n  copy(fastp_at(W, B, c), curve_words"
}  copy(fastp_at(W, B, e), extra_words, {extra.1.length}), copy(fastp_at(W, B, words), more, {extra.2.length});
{loose (fresh + curveWords + extraRoom + programRoom)}  uint64_t d = fastp_born(W, B, {if one then s else 8 * s}, 1), k = fastp_born(W, B, {if one then 32 else 8 * s}, 1), digest = fastp_born(W, B, {8 * n}, 1), point = fastp_born(W, B, {2 * s}, 1), o = fastp_born(W, B, {len}, 1);
  uint8_t made[{len + 8}] = \{0}, *own = fastp_bytes(W, B, o), *xy = fastp_bytes(W, B, point);
  {Rust.toWork s!"in + {ownAt D a n + 2 * s}"};
  unpack(own, in + {ownAt D a n}, {len}), unpack(fastp_bytes(W, B, digest), in + {rowsAt D a + 2 * s}, {8 * n});
  unpack(fastp_bytes(W, B, d), in + {if one then s!"0, {s}" else s!"{rowsAt D a}, {8 * s}"}), unpack(fastp_bytes(W, B, k), in + {if one then "45, 32" else s!"{rowsAt D a + s}, {8 * s}"}); /* in multiply the seed */
  unpack(xy, in + 27, {s}), unpack(xy + {s}, in + 36, {s});
  given[4] = d, given[5] = {if one then "point" else "k"}, given[6] = {if one then "k" else "digest"}, given[7] = o;
  int status = (int)fastp_rust(W, B, {s / 66}, g, {16 + a}, {8 * n}u, 0, 0, 0);
  for (int i = 0; i < {len}; i++) made[i] = own[i];
  for (int i = 0; i < {cellsOf len}; i++) out[i] = packed(made + 8 * i);
  return status;
}\n"
  ((Small.Watch.shown D text one.toNat (results D a n / 8) "fastp_at(W, B, w)" Rust.workSize "xy"
    [("fastp_at(W, B, store)", pad + Rust.curveRoom), ("fastp_at(W, B, c)", Rust.ownWords), ("fastp_at(W, B, e)", extraRoom), ("fastp_at(W, B, words)", programRoom), ("fastp_at(W, B, w)", 0)] 0 "store"
    ["d", "k", "digest"] ["store", "c", "e", "words", "d", "k", "digest", "point"] "0" "o" false false x18).replace s!"{8 * (givenWords + 52000)}" s!"{8 * (givenWords + 52000 + extraWords)}").replace
    s!"i < {Small.outBytes s one.toNat}; i++) show(made" s!"i < {len}; i++) show(made"

/-- The set, CPU, PACE, MODE and CHOICE are any words. -/
def crateProgram (b : Rust.Build) (lowered : String) (extra : List ℕ × List ℕ) (k : ℕ) (x : Case) : Program :=
  let (_, a, n, mode, _) := x
  let cpu := b.cpus.headD 0
  watched s!"fastp_run_{b.field}" (Small.Watch.marked (Small.Watch.clearing lowered) (b.crate (fun o => crateCaller (b.D cpu) a n (b.head cpu) extra (loosened k 0 0 [119, 129, 169]) b.pad (arm lowered && !b.field.startsWith "portable") o ++
    before (b.D cpu) a n mode b.field lowered) (Llvm.carried lowered)))
def crateCases : List Case :=
  [(0, 6, 0, .kept, false), (0, 6, 0, .known, false), (0, 6, 0, .derived, false), (0, 8, 0, .kept, false), (0, 9, 32, .kept, false), (0, 9, 64, .kept, false), (0, 9, 66, .kept, false)]

end NistP.Small.Extra.Watch
