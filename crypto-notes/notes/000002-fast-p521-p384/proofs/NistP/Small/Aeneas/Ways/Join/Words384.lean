import NistP.Small.Aeneas.Ways.Join
import NistP.Small.Aeneas.Join.ServedA64
import NistP.Small.Methods.A64.Method384wm1
import NistP.Small.Methods.A64.Method384wm2
import NistP.Small.Methods.A64.Method384wm3
import NistP.Small.Methods.A64.Method384wm4
import NistP.Small.Methods.A64.Method384wm5
import NistP.Small.Methods.A64.Method384wm6
import NistP.Small.Methods.A64.Method384wm7
import NistP.Small.Methods.A64.Method384wm8
import NistP.Small.Methods.A64.Method384wm9
import NistP.Small.Methods.A64.Method384wm10
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep A64
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} (hl : Loaded env machine)
include hl

theorem words384x1 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x1.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x1_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_1 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x2 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x2.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x2_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_2 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x3 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x3.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x3_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_3 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x4 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x4.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x4_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_4 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x5 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x5.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x5_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_5 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x6 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x6.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x6_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_6 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x7 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x7.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x7_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_7 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x8 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x8.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x8_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_8 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x9 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x9.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x9_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_9 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem words384x10 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.words384x10.chosen 0) cpu) Small.words384 run [109, 119] :=
  under64 (D := Dumps.words384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.words384x10_ok .none).1 (by kernel_decide) (fun _ hd => serves_words384 hl cpu hd 0)
    (fun d hd i hi => let ⟨f, a, b⟩ := (method384w_10 (base_loaded hl) (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2; ⟨f, base_call ▸ base_performs a, b⟩) (fun _ hd => cleans_words384 hl cpu hd 0) (@stepped_words384 .none _ hl cpu) ext
theorem ways_words384 (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field384w) (stack64 0) (arch.assembly.machine .Words384)) : ∀ D ∈ ways384 .Words384, Served ((kit384 cpu .Words384).by cpu D) := fun D h a b =>
  ⟨by clear a b; revert D; simp only [ways384, List.forall_mem_cons]; exact ⟨words384x1 hl cpu ext, words384x2 hl cpu ext, words384x3 hl cpu ext, words384x4 hl cpu ext, words384x5 hl cpu ext, words384x6 hl cpu ext, words384x7 hl cpu ext, words384x8 hl cpu ext, words384x9 hl cpu ext, words384x10 hl cpu ext, nofun⟩,
    fun h => absurd h (by simp [Kit.by, forCpu, Dump.has, Dump.chosen])⟩

end NistP.Small.Aeneas.Join
