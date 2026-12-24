import TCB.Observer
import Witness.Claims.Machine
/-! # `Acts` on AArch64: routines that satisfy a contract and routines with a fault -/
namespace PQ.Claims.A64
open Isa Isa.Core Isa.X86 Isa.Sym Isa.A64

a64_program code "aarch64/controls.S" seen_by observer
ready code

routine good code "pick_good" (pick true).sig
routine saves code "pick_saves" (pick true 32).sig
routine shifts code "pick_shifts" (pick true).sig
routine indexesPublic code "pick_indexes" (pick true (pub := true)).sig
def path (taken : Bool) : Job :=
  { (pick true (pub := true)).sig.job 0 ((code.labels.lookup "pick_branches").getD 0) with path := [taken] }
segment even code (path true) until ret
segment odd code (path false) until ret

theorem good.acts : Acts code "pick_good" (pick true) := picks good by fun x => (picked_eq x).2
theorem saves.acts : Acts code "pick_saves" (pick true 32) := picks saves by fun x => (picked_eq x).2
theorem shifts.acts : Acts code "pick_shifts" (pick true) := picks shifts by fun x => (picked_eq x).2

/-- The branch and the index are accepted when `k` is public or may be shown. -/
theorem branches_public : Acts code "pick_branches" (pick true (pub := true)) :=
  either (along even.ok rfl (by decide +kernel) (by kernel_rfl) (by decide +kernel) fun x h => by evaluate even h)
    (along odd.ok rfl (by decide +kernel) (by kernel_rfl) (by decide +kernel) fun x h => by evaluate odd h)
theorem indexes_public : Acts code "pick_indexes" (pick true (pub := true)) :=
  Means.acts (indexesPublic.routine (F := noCalls) fun x _ => by
    suffices h : indexesPublic.fn.Pre noCalls x ∧ indexesPublic.fn.eval noCalls x = [picked x] from ⟨h.1, h.2 ▸ picked_post x⟩
    rcases Nat.mod_two_eq_zero_or_one (x.getD 2 0).toNat with h | h <;> evaluate indexesPublic h)
theorem branches_shown : Acts code "pick_branches" (showing true) := shown branches_public
theorem indexes_shown : Acts code "pick_indexes" (showing true) := shown indexes_public

theorem branches : ¬Acts code "pick_branches" (pick true) := leaks [5, 7, 0] [5, 7, 1] (by decide +kernel)
theorem indexes : ¬Acts code "pick_indexes" (pick true) := leaks [5, 7, 0] [5, 7, 1] (by decide +kernel)
theorem rounds : ¬Acts code "pick_rounds" (pick true) := leaks [5, 7, 0] [6, 7, 0] (by decide +kernel)
theorem rounds_shown : ¬Acts code "pick_rounds" (showing true) := leaks [5, 7, 0] [6, 7, 0] (by decide +kernel)
theorem moves : ¬Acts code "pick_moves" (pick true) := leaks [5, 7, 0] [5, 7, 1] (by decide +kernel)
theorem overruns : ¬Acts code "pick_overruns" (pick true) := strays [5, 7, 0] (by decide +kernel)
theorem overreads : ¬Acts code "pick_overreads" (pick true) := strays [5, 7, 0] (by decide +kernel)
theorem defaces : ¬Acts code "pick_defaces" (pick true) := strays [5, 7, 0] (by decide +kernel)
theorem saves_without : ¬Acts code "pick_saves" (pick true 16) := strays [5, 7, 0] (by decide +kernel)
theorem smears : ¬Acts code "pick_smears" (pick true) := overwrites [5, 7, 0] 8 (by decide +kernel)
theorem forgets : ¬Acts code "pick_forgets" (pick true) := clobbers [5, 7, 0] (xLoc 19) (by decide +kernel)
theorem drops : ¬Acts code "pick_drops" (pick true) := clobbers [5, 7, 0] (Loc.v 8 0) (by decide +kernel)
theorem takes : ¬Acts code "pick_takes" (pick true) := clobbers [5, 7, 0] (xLoc 18) (by decide +kernel)
theorem resets : ¬Acts code "pick_resets" (pick true) := clobbers [5, 7, 0] fpcrLoc (by decide +kernel)
theorem clears : ¬Acts code "pick_clears" (pick true) := clobbers [5, 7, 0] ditLoc (by decide +kernel)
/-- Every write to DIT is refused, since the model lets its location hold any word at the call. -/
theorem toggles : ¬Acts code "pick_toggles" (pick true) := clobbers [5, 7, 0] ditLoc (by decide +kernel)
theorem slips : ¬Acts code "pick_slips" (pick true 16) := clobbers [5, 7, 0] spLoc (by decide +kernel)
theorem wanders : ¬Acts code "pick_wanders" (pick true) := lost [5, 7, 0] (by decide +kernel)
theorem hangs : ¬Acts code "pick_hangs" (pick true) := lost [5, 7, 0] (by decide +kernel)
theorem traps : ¬Acts code "pick_traps" (pick true 16) := lost [5, 7, 0] (by decide +kernel)
theorem swaps : ¬Acts code "pick_swaps" (pick true) := errs 5 7 0 (by decide +kernel)
theorem idles : ¬Acts code "pick_idles" (pick true) := errs 5 7 0 (by decide +kernel)

routine follows code "follow_good" (follow true).sig

theorem follows.acts : Acts code "follow_good" (follow true) :=
  Means.acts (follows.routine (F := noCalls) fun x _ => ⟨pre_of_plain (by decide +kernel) _ _, by
    rw [show follows.fn.eval noCalls x = [x.getD 0 0] by kernel_rfl]; rfl⟩)
theorem early : ¬Acts code "follow_early" (follow true) := strays [5] (by decide +kernel)
theorem twice : ¬Acts code "follow_twice" (follow true) := leaks [5] [6] (by decide +kernel)
theorem short : ¬Acts code "follow_short" (follow true) := misses 5 (by decide +kernel)

end PQ.Claims.A64
