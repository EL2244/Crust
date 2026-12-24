import NistP.Small.Aeneas.Audit.Tool
import NistP.Small.Aeneas.Main
import NistP.Small.Aeneas.Small
import NistP.Small.Aeneas.Chain
import NistP.Small.Aeneas.Ways.Works
import NistP.Small.Aeneas.Laid
import NistP.Small.Aeneas.Extra.Refused
import NistP.Small.Aeneas.Extra.Fits
import NistP.Small.Aeneas.Extra.With
import NistP.Small.Aeneas.Extra.Composed
import NistP.Small.Aeneas.Join.Machines
import NistP.Small.Aeneas.Join.Fits384
import NistP.Small.Aeneas.Join.Fits521
/-! # All but the join with the theorems on the assembly rests on Lean's three axioms -/
namespace NistP.Small.Aeneas

#audit [crate384, crate521, crate_portable, moved, method_crate384, method_crate521, method_portable, with_refuses, moved_with, layout_crate384, layout_crate521, layout_portable, foreign_layout, layouts_named, further_calls384, further_calls521, further_portable, further_method384, further_method521, further_method_portable, multiples_verify, weighted_rare, grouped, secrets_drop, claims_plain, check_point_made, further_zero, Join.x86_further, Join.a64_further, Join.Assembly.obeys, Join.x86_obeys, Join.a64_obeys, Join.extern_met,
  other_adc, other_sbb, other_rest, point_try_from, signature_try_from, point_as_ref, signature_as_ref, point_eq, signature_eq, plain, cpu_only, cpu_prefer, constants, lends_slice, lends_array, cpu_detect, secret_zero, secret_drop, peer_drop, cpu_bits, work_new, work_default,
  lends_vec, forgets, total, signed_passes, agreed, refuses, Answer.unique, Works.some, works_zero, methods, text_length, open_refuses, further_refuses, passed_false]
  but [Join.Chosen86, Join.Chosen64, Join.Served64, Join.ServedX86, Join.ServedA64, Join.Served, Join.Any, Join.AnyMore, Extra.Machines, Extra.ServedX86, Extra.ServedA64, Extra.Served, Extra.BareX86, Extra.BareA64, Extra.ServedWith,
    Ways.Join, Ways.ServedX86, Ways.ServedNarrow, Ways.AnyNarrow, Ways.ServedA64, Ways.Join.Ifma384, Ways.Join.Ifma128384, Ways.Join.Ifma128521, Ways.Join.Avx2384, Ways.Join.Mulx384, Ways.Join.Ifma521, Ways.Join.Avx2521, Ways.Join.Mulx521, Ways.Join.Sve384, Ways.Join.Words384, Ways.Join.Neon384, Ways.Join.Sve521, Ways.Join.Neon521,
    Laid.Any, Laid.Join, Laid.ServedX86, Laid.ServedA64, Laid.Join.Ifma384, Laid.Join.Ifma128384, Laid.Join.Avx2384, Laid.Join.Mulx384, Laid.Join.Ifma521, Laid.Join.Ifma128521, Laid.Join.Avx2521, Laid.Join.Mulx521, Laid.Join.Sve384, Laid.Join.Words384, Laid.Join.Neon384, Laid.Join.Sve521, Laid.Join.Neon521]

end NistP.Small.Aeneas
