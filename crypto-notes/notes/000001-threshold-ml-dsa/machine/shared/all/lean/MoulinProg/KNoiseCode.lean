import MoulinProg.KLogCode
/-! Comparisons with public bounds. A comparison has 24 places for lt and 24 for eq. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

def j_pow2T : Table := ⟨"j_pow2T", .u64, #[13624474145, 10957417641, 5623304633, 11246609266, 6201687883, 12403375766, 8515220883, 738911117, 1477822234, 2955644468, 5911288936, 11822577872,
  7353625095, 14707250190, 13122969731, 9954408813, 3617286977, 7234573954, 14469147908, 12646765167, 9001999685, 1712468721, 3424937442, 6849874884,
  13699749768, 11107968887, 5924407125, 11848814250, 7406097851, 14812195702, 13332860755, 10374190861, 4456851073, 8913702146]⟩

/-- The number with the bits b, at most 34. -/
proc j_num (b : u64[]) : u64 {
  local w : pub u64[34];
  for k in 0..34 { w[k] := j_pow2T[k]; }
  return j_dot1(w[0 :+ len(b)], b, 0, 1, P);
}
/-- The segments of [x < bd] for the number with the bits b and the digit products g. -/
proc j_seginit (lt eq : mut u64[24]) (b g : u64[]) (bd : pub u64) {
  let n : u64 := len(g);
  for k in 0..n {
    let i : u64 := n - 1 - k;
    let c : u64 := (bd >> (2 * i)) & 3;
    let e1 : u64 := j_sub(b[2 * i], g[i], P);
    let e0 : u64 := j_sub(j_sub(1, b[2 * i + 1], P), e1, P);
    if c == 0 { lt[k] := 0; eq[k] := e0; }
    else if c == 1 { lt[k] := e0; eq[k] := e1; }
    else if c == 2 { lt[k] := j_add(e0, e1, P); eq[k] := j_sub(b[2 * i + 1], g[i], P); }
    else { lt[k] := j_sub(1, g[i], P); eq[k] := g[i]; }
  }
}
/-- The len(x) products of a step on len(x) + 1 segments. -/
proc j_stepP (x y : mut u64[]) (lt eq : u64[24]) {
  for u in 0..len(x) {
    x[u] := eq[2 * (u >> 1)];
    if u & 1 == 0 { y[u] := lt[u + 1]; } else { y[u] := eq[u]; }
  }
}
/-- The segments after a step on len(w) + 1 segments with the results w. -/
proc j_stepV (lt eq : mut u64[24]) (w : u64[]) {
  let n : u64 := len(w) + 1;
  for j in 0..n >> 1 {
    lt[j] := j_add(lt[2 * j], w[2 * j], P);
    if 2 * j + 2 == n { eq[j] := 0; } else { eq[j] := w[2 * j + 1]; }
  }
  if n & 1 == 1 { lt[n >> 1] := lt[n - 1]; eq[n >> 1] := eq[n - 1]; }
}
/-- A step on m comparisons with a + 1 segments. -/
proc j_lessP (x y : mut u64[]) (lt eq : u64[]) (m a : pub u64) {
  for i in 0..m { j_stepP(x[a * i :+ a], y[a * i :+ a], lt[24 * i :+ _], eq[24 * i :+ _]); }
}
proc j_lessV (lt eq : mut u64[]) (w : u64[]) (m a : pub u64) {
  for i in 0..m { j_stepV(lt[24 * i :+ _], eq[24 * i :+ _], w[a * i :+ a]); }
}
end Threshold.JCode
