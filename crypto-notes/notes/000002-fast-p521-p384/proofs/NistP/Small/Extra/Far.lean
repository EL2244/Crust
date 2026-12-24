import NistP.Small.Extra.Bases
import NistP.Small.Main
import NistP.Small.Dump.Avx2384
import NistP.Small.Dump.Avx2521
import NistP.Small.Dump.Ifma128384
import NistP.Small.Dump.Ifma128521
import NistP.Small.Dump.Ifma384
import NistP.Small.Dump.Ifma521
import NistP.Small.Dump.Mulx384
import NistP.Small.Dump.Mulx521
import NistP.Small.Dump.Neon384
import NistP.Small.Dump.Neon521
import NistP.Small.Dump.Portable384
import NistP.Small.Dump.Portable521
import NistP.Small.Dump.Sve384
import NistP.Small.Dump.Sve521
import NistP.Small.Dump.Words384
/-! # The constants of the dumps are as the calls on combs of several points ask -/
namespace NistP.Small.Dumps

/-- STATUS: the constants of all fields admit the combs of public.h. -/
theorem far : (∀ D ∈ [avx2384, ifma128384, ifma384, mulx384, neon384, portable384, sve384, words384], D.consts.Far P384) ∧
    ∀ D ∈ [avx2521, ifma128521, ifma521, mulx521, neon521, portable521, sve521], D.consts.Far P521 := ⟨by kernel_decide, by kernel_decide⟩

end NistP.Small.Dumps
