import RimeCapped.Keygen.Proof.ShellEufTop
import RimeCapped.Keygen.Proof.ShellJoin
import RimeCapped.Keygen.Proof.ShellJoinOpen
import RimeCapped.Keygen.Proof.ShellOff
import RimeCapped.Keygen.Proof.ShellOneTop
import RimeCapped.Keygen.Proof.ShellPlainLast
import RimeCapped.Keygen.Proof.ShellPlainRequest
namespace RimeCapped.Keygen.Hops.Shell
open Classical
theorem all_steps (s : Steps Starred) : Steps fun _ _ _ => True := by
  intro G T C' ld w g r x S t fit hr _
  cases x with
  | ora z => exact Pl.ora G T C' ld w g r _ S t fit hr rfl
  | name p => exact Pl.name keeps G T C' ld w g r _ S t fit hr rfl
  | start i => exact Pl.start keeps G T C' ld w g r _ S t fit hr rfl
  | recover i y => exact Pl.recover keeps G T C' ld w g r _ S t fit hr rfl
  | request n y => exact Pl.request keeps G T C' ld w g r _ S t fit hr rfl
  | away i y => exact Pl.away keeps G T C' ld w g r _ S t fit hr rfl
  | step m e =>
    by_cases a : ∃ a, alive S.1 m = some a ∧ a matches .one ..
    · obtain ⟨a, h, h'⟩ := a
      exact steps_one keeps G T C' ld w g r _ S t fit hr ⟨m, e, a, rfl, h, h'⟩
    by_cases b : OnRun t.1 m ∧ ∃ a, alive S.1 m = some a
    · obtain ⟨b, c, h⟩ := b
      exact s G T C' ld w g r _ S t fit hr ⟨m, e, c, rfl, b, h, fun n => a ⟨c, h, n⟩⟩
    · exact steps_off G T C' ld w g r _ S t fit hr ⟨m, e, rfl, fun c h => ⟨fun n => a ⟨c, h, n⟩, fun n => b ⟨n, c, h⟩⟩⟩
theorem shell_from (tl : Tools) (s : Steps Starred) : Hops.Shell toEuf :=
  shell_of (charges tl) strays (types_of keeps fines (opens keeps) (all_steps s) Pl.lasts)
end RimeCapped.Keygen.Hops.Shell
