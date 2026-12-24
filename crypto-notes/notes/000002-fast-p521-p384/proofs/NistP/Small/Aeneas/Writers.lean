import NistP.Small.Aeneas.Writers.Portable384
import NistP.Small.Aeneas.Writers.Mulx384
import NistP.Small.Aeneas.Writers.Avx2384
import NistP.Small.Aeneas.Writers.Ifma384
import NistP.Small.Aeneas.Writers.Ifma128384
import NistP.Small.Aeneas.Writers.Neon384
import NistP.Small.Aeneas.Writers.Sve384
import NistP.Small.Aeneas.Writers.Words384
import NistP.Small.Aeneas.Writers.Portable521
import NistP.Small.Aeneas.Writers.Mulx521
import NistP.Small.Aeneas.Writers.Avx2521
import NistP.Small.Aeneas.Writers.Ifma521
import NistP.Small.Aeneas.Writers.Ifma128521
import NistP.Small.Aeneas.Writers.Neon521
import NistP.Small.Aeneas.Writers.Sve521
/-! # The writers make the programs of the dumps -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

theorem writes384 (cpu k) : WritesPrograms (kit384 cpu k) ∧ WritesCombs (kit384 cpu k) := by
  cases k
  case Mulx384 => exact Shadow.Ok.writes Shadow.mulx384 rfl
  case Avx2384 => exact Shadow.Ok.writes Shadow.avx2384 rfl
  case Ifma384 => exact Shadow.Ok.writes Shadow.ifma384 rfl
  case Narrow384 => exact Shadow.Ok.writes Shadow.ifma128384 rfl
  case Neon384 => exact Shadow.Ok.writes Shadow.neon384 rfl
  case Sve384 => exact Shadow.Ok.writes Shadow.sve384 rfl
  case Words384 => exact Shadow.Ok.writes Shadow.words384 rfl
  all_goals exact Shadow.Ok.writes Shadow.portable384 rfl
theorem writes521 (cpu k) : WritesPrograms (kit521 cpu k) ∧ WritesCombs (kit521 cpu k) := by
  cases k
  case Mulx521 => exact Shadow.Ok.writes Shadow.mulx521 rfl
  case Avx2521 => exact Shadow.Ok.writes Shadow.avx2521 rfl
  case Ifma521 => exact Shadow.Ok.writes Shadow.ifma521 rfl
  case Narrow521 => exact Shadow.Ok.writes Shadow.ifma128521 rfl
  case Neon521 => exact Shadow.Ok.writes Shadow.neon521 rfl
  case Sve521 => exact Shadow.Ok.writes Shadow.sve521 rfl
  all_goals exact Shadow.Ok.writes Shadow.portable521 rfl

theorem programs384 (cpu k) : WritesPrograms (kit384 cpu k) := (writes384 cpu k).1
theorem programs521 (cpu k) : WritesPrograms (kit521 cpu k) := (writes521 cpu k).1
theorem combs384 (cpu k) : WritesCombs (kit384 cpu k) := (writes384 cpu k).2
theorem combs521 (cpu k) : WritesCombs (kit521 cpu k) := (writes521 cpu k).2

end NistP.Small.Aeneas
