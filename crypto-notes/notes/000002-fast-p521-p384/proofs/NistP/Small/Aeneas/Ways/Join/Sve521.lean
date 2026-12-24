import NistP.Small.Aeneas.Ways.Join
import NistP.Small.Aeneas.Join.ServedA64
import NistP.Small.Methods.A64.Method521sm1
import NistP.Small.Methods.A64.Method521sm2
import NistP.Small.Methods.A64.Method521sm3
import NistP.Small.Methods.A64.Method521sm4
import NistP.Small.Methods.A64.Method521sm5
import NistP.Small.Methods.A64.Method521sm6
import NistP.Small.Methods.A64.Method521sm7
import NistP.Small.Methods.A64.Method521sm8
import NistP.Small.Methods.A64.Method521sm9
import NistP.Small.Methods.A64.Method521sm10
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep A64
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} (hl : Loaded env machine)
include hl

theorem sve521x1 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x1.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x1_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_1 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x2 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x2.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x2_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_2 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x3 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x3.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x3_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_3 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x4 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x4.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x4_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_4 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x5 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x5.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x5_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_5 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x6 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x6.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x6_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_6 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x7 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x7.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x7_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_7 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x8 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x8.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x8_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_8 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x9 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x9.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x9_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_9 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem sve521x10 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) run) : Obeys P521 (Aeneas.forCpu (Dumps.sve521x10.chosen 0) cpu) Small.sve521 run [109, 119] :=
  under64 (D := Dumps.sve521) (R := 2 ^ 576) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve521x10_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve521 hl cpu hd 0)
    (fun d hd i hi => (method521s_10 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve521 hl cpu hd 0) (@stepped_sve521 .none _ hl cpu) ext
theorem ways_sve521 (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field521s) (stack64 0) (arch.assembly.machine .Sve521)) : ∀ D ∈ ways521 .Sve521, Served ((kit521 cpu .Sve521).by cpu D) := fun D h a b =>
  ⟨by clear a b; revert D; simp only [ways521, List.forall_mem_cons]; exact ⟨sve521x1 hl cpu ext, sve521x2 hl cpu ext, sve521x3 hl cpu ext, sve521x4 hl cpu ext, sve521x5 hl cpu ext, sve521x6 hl cpu ext, sve521x7 hl cpu ext, sve521x8 hl cpu ext, sve521x9 hl cpu ext, sve521x10 hl cpu ext, nofun⟩,
    fun h => absurd h (by simp [Kit.by, forCpu, Dump.has, Dump.chosen])⟩

end NistP.Small.Aeneas.Join
