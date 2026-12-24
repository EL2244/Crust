import NistP.Small.Aeneas.Ways.Join
import NistP.Small.Aeneas.Join.ServedA64
import NistP.Small.Methods.A64.Method521m1
import NistP.Small.Methods.A64.Method521m2
import NistP.Small.Methods.A64.Method521m3
import NistP.Small.Methods.A64.Method521m4
import NistP.Small.Methods.A64.Method521m5
import NistP.Small.Methods.A64.Method521m6
import NistP.Small.Methods.A64.Method521m7
import NistP.Small.Methods.A64.Method521m8
import NistP.Small.Methods.A64.Method521m9
import NistP.Small.Methods.A64.Method521m10
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep A64
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} (hl : Loaded env machine)
include hl

theorem neon521x1 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x1.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x1_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_1 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x2 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x2.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x2_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_2 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x3 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x3.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x3_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_3 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x4 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x4.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x4_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_4 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x5 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x5.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x5_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_5 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x6 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x6.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x6_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_6 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x7 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x7.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x7_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_7 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x8 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x8.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x8_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_8 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x9 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x9.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x9_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_9 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem neon521x10 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.neon521x10.chosen 0) cpu) Small.neon521 run [109, 119] :=
  under64 (D := Dumps.neon521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon521x10_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon521 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method521_10 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon521 hl cpu hd 0) (@stepped_neon521 .none _ hl cpu) ext
theorem ways_neon521 (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field521) (stack64 0) (arch.assembly.machine .Neon521)) : ∀ D ∈ ways521 .Neon521, Served ((kit521 cpu .Neon521).by cpu D) := fun D h a b =>
  ⟨by clear a b; revert D; simp only [ways521, List.forall_mem_cons]; exact ⟨neon521x1 hl cpu ext, neon521x2 hl cpu ext, neon521x3 hl cpu ext, neon521x4 hl cpu ext, neon521x5 hl cpu ext, neon521x6 hl cpu ext, neon521x7 hl cpu ext, neon521x8 hl cpu ext, neon521x9 hl cpu ext, neon521x10 hl cpu ext, nofun⟩,
    fun h => absurd h (by simp [Kit.by, forCpu, Dump.has, Dump.chosen])⟩

end NistP.Small.Aeneas.Join
