import NistP.Small.A64.Writers
/-! # Single runs of the AArch64 machine as C calls them -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {C : Curve} {R : ℕ} {X : Format C.p} {U : Setup} {d : Done} {D : Dump} {ms : List Mode} {l : List ℕ} {n : ℕ}

theorem some_serve (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) (le : U.le = X.le) (ok : D.Ok C R) (lt : ∀ i ∈ l, i < 100)
    (a : l.all (programPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms))
    (b : digestPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms n) {m} (hm : m ∈ ms) (cpu pace) :
    ∀ i ∈ l ++ [100 + n], Serves env p (aapcs m.2) (call p U.F) C (inMode D m.1 cpu pace) R X i := fun i hi => by
  rcases List.mem_append.1 hi with hi | hi
  · obtain ⟨_, r, s⟩ := (programPasses_sound hl P (List.all_eq_true.1 a i hi) le ok m hm cpu pace).2.2 (lt i hi)
    exact r.serves (lt i hi) s
  · cases List.mem_singleton.1 hi
    simpa only [Serves, Dump.runOf, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left] using (digestPasses_sound hl P b le m hm cpu pace).2.2.1

end NistP.Small.A64
