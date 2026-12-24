import NistP.Small.Aeneas.Ways.Join
import NistP.Small.Aeneas.Join.ServedA64
import NistP.Small.Methods.A64.Method384m1
import NistP.Small.Methods.A64.Method384m2
import NistP.Small.Methods.A64.Method384m3
import NistP.Small.Methods.A64.Method384m4
import NistP.Small.Methods.A64.Method384m5
import NistP.Small.Methods.A64.Method384m6
import NistP.Small.Methods.A64.Method384m7
import NistP.Small.Methods.A64.Method384m8
import NistP.Small.Methods.A64.Method384m9
import NistP.Small.Methods.A64.Method384m10
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep A64
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} (hl : Loaded env machine)
include hl

theorem neon384x1 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x1.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x1_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_1 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x2 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x2.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x2_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_2 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x3 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x3.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x3_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_3 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x4 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x4.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x4_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_4 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x5 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x5.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x5_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_5 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x6 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x6.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x6_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_6 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x7 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x7.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x7_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_7 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x8 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x8.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x8_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_8 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x9 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x9.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x9_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_9 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem neon384x10 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.neon384x10.chosen 0) cpu) Small.neon384 run [109, 119] :=
  under64 (D := Dumps.neon384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.neon384x10_ok .none).1 (by kernel_decide) (fun _ hd => serves_neon384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384_10 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_neon384 hl cpu hd 0) (@stepped_neon384 .none _ hl cpu) ext
theorem ways_neon384 (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field384) (stack64 0) (arch.assembly.machine .Neon384)) : ∀ D ∈ ways384 .Neon384, Served ((kit384 cpu .Neon384).by cpu D) := fun D h a b =>
  ⟨by clear a b; revert D; simp only [ways384, List.forall_mem_cons]; exact ⟨neon384x1 hl cpu ext, neon384x2 hl cpu ext, neon384x3 hl cpu ext, neon384x4 hl cpu ext, neon384x5 hl cpu ext, neon384x6 hl cpu ext, neon384x7 hl cpu ext, neon384x8 hl cpu ext, neon384x9 hl cpu ext, neon384x10 hl cpu ext, nofun⟩,
    fun h => absurd h (by simp [Kit.by, forCpu, Dump.has, Dump.chosen])⟩

end NistP.Small.Aeneas.Join
