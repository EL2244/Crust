import NistP.Small.Aeneas.Ways.Join
import NistP.Small.Aeneas.Join.ServedA64
import NistP.Small.Methods.A64.Method384sm1
import NistP.Small.Methods.A64.Method384sm2
import NistP.Small.Methods.A64.Method384sm3
import NistP.Small.Methods.A64.Method384sm4
import NistP.Small.Methods.A64.Method384sm5
import NistP.Small.Methods.A64.Method384sm6
import NistP.Small.Methods.A64.Method384sm7
import NistP.Small.Methods.A64.Method384sm8
import NistP.Small.Methods.A64.Method384sm9
import NistP.Small.Methods.A64.Method384sm10
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep A64
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} (hl : Loaded env machine)
include hl

theorem sve384x1 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x1.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x1_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_1 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x2 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x2.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x2_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_2 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x3 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x3.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x3_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_3 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x4 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x4.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x4_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_4 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x5 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x5.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x5_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_5 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x6 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x6.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x6_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_6 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x7 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x7.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x7_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_7 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x8 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x8.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x8_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_8 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x9 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x9.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x9_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_9 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem sve384x10 (cpu : ℕ) {run} (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) run) : Obeys P384 (Aeneas.forCpu (Dumps.sve384x10.chosen 0) cpu) Small.sve384 run [109, 119] :=
  under64 (D := Dumps.sve384) (R := 2 ^ 384) (s := deep64 0) (by decide) (by kernel_decide) (@Dumps.sve384x10_ok .none).1 (by kernel_decide) (fun _ hd => serves_sve384 hl cpu hd 0)
    (fun d hd i hi => (method384s_10 hl (cpu &&& 280, d) (mode_mem cpu hd) cpu 0 i hi).2.2.2) (fun _ hd => cleans_sve384 hl cpu hd 0) (@stepped_sve384 .none _ hl cpu) ext
theorem ways_sve384 (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field384s) (stack64 0) (arch.assembly.machine .Sve384)) : ∀ D ∈ ways384 .Sve384, Served ((kit384 cpu .Sve384).by cpu D) := fun D h a b =>
  ⟨by clear a b; revert D; simp only [ways384, List.forall_mem_cons]; exact ⟨sve384x1 hl cpu ext, sve384x2 hl cpu ext, sve384x3 hl cpu ext, sve384x4 hl cpu ext, sve384x5 hl cpu ext, sve384x6 hl cpu ext, sve384x7 hl cpu ext, sve384x8 hl cpu ext, sve384x9 hl cpu ext, sve384x10 hl cpu ext, nofun⟩,
    fun h => absurd h (by simp [Kit.by, forCpu, Dump.has, Dump.chosen])⟩

end NistP.Small.Aeneas.Join
