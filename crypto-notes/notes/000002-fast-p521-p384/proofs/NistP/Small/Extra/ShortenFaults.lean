import NistP.Small.Extra.PlainFaults
import NistP.Small.Extra.Shorten
/-! # Controls: another text of shorten, or of what it calls, is not taken for the one that is proved -/
namespace NistP.Small.Extra.PlainFaults

/-- the text as it is passes. -/
#control short_passing : reads (faulty "" "a" "a" "") = true

/-- one bit more at the top, shorter quotients, more turns, a word too far, another carry, another constant. -/
#control short_refused : [("public.h", "length_of(u[0]) - 63", "length_of(u[0]) - 64"), ("public.h", "h - k : 32", "h - k : 31"), ("public.h", "turns < 400", "turns < 401"),
    ("public.h", "x[k / 64 + 1] << 1", "x[k / 64 + 2] << 1"), ("modulus.c", "c = c >> 64 & 1) w[i]", "c = c >> 64) w[i]"), ("public.h", "nothing[9];", "nothing[9] = {1};")].all
  (fun f => let P := faulty f.1 f.2.1 f.2.2 ""; (P.funcs.lookup "curve.c:shorten").isSome && !reads P) = true

end NistP.Small.Extra.PlainFaults
