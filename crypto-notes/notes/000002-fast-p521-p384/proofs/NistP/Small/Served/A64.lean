import NistP.Small.Served.A64Base
import NistP.Small.A64.Main384
import NistP.Small.A64.Main384s
import NistP.Small.A64.Main384w
import NistP.Small.A64.Main521
import NistP.Small.A64.Main521s
/-! # What the glue takes of the AArch64 runs: for every word cpu, with MODE as init sets it, every word PACE and either DIT of the caller -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {C : Curve} {R : C.S} {X : Format C.p}


variable (hl : Loaded env machine) (cpu : ℕ) {dit : W} (hd : dit ∈ [(0 : W), 1])
include hl hd

/-- STATUS: each run of fastp_run_neon384 computes its program (`Serves`). -/
theorem serves_neon384 (pace : ℕ) : ∀ i ∈ Dumps.neon384.numbers, Serves env machine (aapcs dit) (call machine field384) P384 (forCpu Dumps.neon384 cpu pace) (2 ^ (64 * 6) : ℕ) neon384 i :=
  fun i hi => let ⟨f, a, b⟩ := serves384 (base_loaded hl) (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace i hi; ⟨f, base_call ▸ base_performs a, b⟩
omit hd in
theorem stepped_neon384 : ∀ i < 4, Prep.Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env machine (aapcs dit) (call machine field384 (writerRun (forCpu Dumps.neon384 cpu v) l)) 0 f)
    P384 (2 ^ (64 * 6) : ℕ) neon384 (forCpu Dumps.neon384 cpu 0) state inState i := fun i hi =>
  base_stepped <| stepped (checked384.stepped (base_loaded hl) (planned384 (base_loaded hl)) rfl Dumps.neon384_ok cpu 0 (.head _) (cpu &&& 280) i hi) fun _ => mode_mem cpu
/-- STATUS: END 1 alone clears, on fastp_run_neon384. -/
theorem cleans_neon384 (pace : ℕ) : Cleans env machine (aapcs dit) (call machine field384 (wipeRun (forCpu Dumps.neon384 cpu pace))) :=
  base_call ▸ base_cleans (cleans (wipes384 (base_loaded hl) (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace))

/-- STATUS: each run of fastp_run_neon521 computes its program (`Serves`). -/
theorem serves_neon521 (pace : ℕ) : ∀ i ∈ Dumps.neon521.numbers, Serves env machine (aapcs dit) (call machine field521) P521 (forCpu Dumps.neon521 cpu pace) (2 ^ (64 * 9) : ℕ) neon521 i :=
  fun i hi => let ⟨f, a, b⟩ := serves521 (base_loaded hl) (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace i hi; ⟨f, base_call ▸ base_performs a, b⟩
omit hd in
theorem stepped_neon521 : ∀ i < 4, Prep.Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env machine (aapcs dit) (call machine field521 (writerRun (forCpu Dumps.neon521 cpu v) l)) 0 f)
    P521 (2 ^ (64 * 9) : ℕ) neon521 (forCpu Dumps.neon521 cpu 0) state inState i := fun i hi =>
  let ⟨_, a, b⟩ := group_mem cpu; base_stepped <| stepped (checked521.stepped (base_loaded hl) (planned521 (base_loaded hl)) rfl Dumps.neon521_ok cpu 0 a (cpu &&& 280) i hi) b
/-- STATUS: END 1 alone clears, on fastp_run_neon521. -/
theorem cleans_neon521 (pace : ℕ) : Cleans env machine (aapcs dit) (call machine field521 (wipeRun (forCpu Dumps.neon521 cpu pace))) :=
  base_call ▸ base_cleans (cleans (wipes521 (base_loaded hl) (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace))

/-- STATUS: each run of fastp_run_sve384 computes its program (`Serves`). -/
theorem serves_sve384 (pace : ℕ) : ∀ i ∈ Dumps.sve384.numbers, Serves env machine (aapcs dit) (call machine field384s) P384 (forCpu Dumps.sve384 cpu pace) (2 ^ (64 * 6) : ℕ) sve384 i :=
  serves384s hl (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace
omit hd in
theorem stepped_sve384 : ∀ i < 4, Prep.Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env machine (aapcs dit) (call machine field384s (writerRun (forCpu Dumps.sve384 cpu v) l)) 0 f)
    P384 (2 ^ (64 * 6) : ℕ) sve384 (forCpu Dumps.sve384 cpu 0) state inState i := fun i hi =>
  stepped (checked384s.stepped hl (planned384s hl) rfl Dumps.sve384_ok cpu 0 (.head _) (cpu &&& 280) i hi) fun _ => mode_mem cpu
/-- STATUS: END 1 alone clears, on fastp_run_sve384. -/
theorem cleans_sve384 (pace : ℕ) : Cleans env machine (aapcs dit) (call machine field384s (wipeRun (forCpu Dumps.sve384 cpu pace))) := cleans (wipes384s hl (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace)

/-- STATUS: each run of fastp_run_sve521 computes its program (`Serves`). -/
theorem serves_sve521 (pace : ℕ) : ∀ i ∈ Dumps.sve521.numbers, Serves env machine (aapcs dit) (call machine field521s) P521 (forCpu Dumps.sve521 cpu pace) (2 ^ (64 * 9) : ℕ) sve521 i :=
  serves521s hl (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace
omit hd in
theorem stepped_sve521 : ∀ i < 4, Prep.Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env machine (aapcs dit) (call machine field521s (writerRun (forCpu Dumps.sve521 cpu v) l)) 0 f)
    P521 (2 ^ (64 * 9) : ℕ) sve521 (forCpu Dumps.sve521 cpu 0) state inState i := fun i hi =>
  stepped (checked521s.stepped hl (planned521s hl) rfl Dumps.sve521_ok cpu 0 (.head _) (cpu &&& 280) i hi) fun _ => mode_mem cpu
/-- STATUS: END 1 alone clears, on fastp_run_sve521. -/
theorem cleans_sve521 (pace : ℕ) : Cleans env machine (aapcs dit) (call machine field521s (wipeRun (forCpu Dumps.sve521 cpu pace))) := cleans (wipes521s hl (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace)

/-- STATUS: each run of fastp_run_words384 computes its program (`Serves`). -/
theorem serves_words384 (pace : ℕ) : ∀ i ∈ Dumps.words384.numbers, Serves env machine (aapcs dit) (call machine field384w) P384 (forCpu Dumps.words384 cpu pace) (2 ^ (64 * 6) : ℕ) Small.words384 i :=
  fun i hi => let ⟨f, a, b⟩ := serves384w (base_loaded hl) (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace i hi; ⟨f, base_call ▸ base_performs a, b⟩
omit hd in
theorem stepped_words384 : ∀ i < 4, Prep.Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env machine (aapcs dit) (call machine field384w (writerRun (forCpu Dumps.words384 cpu v) l)) 0 f)
    P384 (2 ^ (64 * 6) : ℕ) Small.words384 (forCpu Dumps.words384 cpu 0) state inState i := fun i hi =>
  base_stepped <| stepped (checked384w.stepped (base_loaded hl) (planned384w (base_loaded hl)) rfl Dumps.words384_ok cpu 0 (.head _) (cpu &&& 280) i hi) fun _ => mode_mem cpu
/-- STATUS: END 1 alone clears, on fastp_run_words384. -/
theorem cleans_words384 (pace : ℕ) : Cleans env machine (aapcs dit) (call machine field384w (wipeRun (forCpu Dumps.words384 cpu pace))) :=
  base_call ▸ base_cleans (cleans (wipes384w (base_loaded hl) (cpu &&& 280, dit) (mode_mem cpu hd) cpu pace))

end NistP.Small.A64
