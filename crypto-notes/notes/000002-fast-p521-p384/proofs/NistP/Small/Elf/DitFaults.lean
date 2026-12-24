import NistP.Small.Elf.A64384
import NistP.Small.Elf.A64521
import NistP.Small.Text.Survey
/-! # Control: in `timed_dit_finds` a run is reached -/
namespace NistP.Small.Text.Elf

/-- With DIT and SB, the test passes for the cpu of the curve alone. -/
#control finds_dit : ([24, 8].map (fun u => ends (A64384.steady 48 (A64384.tested u) 24) C384.T (C384.unread C384.jobs.2) ([0, 2, 5].map timing)) ++
  [24, 8].flatMap (fun u => [0, 2, 5].map fun a => ends (A64521.steady 66 (A64521.tested u) 24) C521.T (C521.unread C521.jobs.2) [timing a])) = [true, false, true, true, true, false, false, false]

end NistP.Small.Text.Elf
