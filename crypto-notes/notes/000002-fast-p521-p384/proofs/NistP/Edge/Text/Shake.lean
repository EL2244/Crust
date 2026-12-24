import NistP.Edge.Include
/-! # SHAKE256 of the Schnorr example, with and without optimisation and lanes -/
namespace NistP.Edge.Text

c_program shake "gcc13 x86 optimised" "../../../../examples/schnorr/shake256.h"

c_program shake4 like [shake] "gcc13 x86 optimised SHAKE256_TARGET=\"avx2\" SHAKE256_LANES=4" "../../../../examples/schnorr/shake256.h"

c_program shake8 like [shake] "gcc13 x86 optimised SHAKE256_TARGET=\"avx2\" SHAKE256_LANES=8" "../../../../examples/schnorr/shake256.h"

c_program shakeSlow like [shake] "gcc13 x86 unoptimised" "../../../../examples/schnorr/shake256.h"

c_program shake4Slow like [shakeSlow, shake4] "gcc13 x86 unoptimised SHAKE256_TARGET=\"avx2\" SHAKE256_LANES=4" "../../../../examples/schnorr/shake256.h"

c_program shake8Slow like [shakeSlow, shake8] "gcc13 x86 unoptimised SHAKE256_TARGET=\"avx2\" SHAKE256_LANES=8" "../../../../examples/schnorr/shake256.h"

c_texts shakeText "../../../../examples/schnorr/shake256.h"

end NistP.Edge.Text
