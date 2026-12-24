import NistP.Small.Aeneas.Join.Chosen86
import NistP.Small.Aeneas.Join.Fits384
import NistP.Small.Aeneas.Join.Fits521
import NistP.Small.Served.Fields
import NistP.Small.Served.WipedIfma384
import NistP.Small.Served.WipedIfma128384
import NistP.Small.Served.WipedAvx2384
import NistP.Small.Served.WipedMulx384
import NistP.Small.Served.WipedIfma521
import NistP.Small.Served.WipedIfma128521
import NistP.Small.Served.WipedAvx2521
import NistP.Small.Served.WipedMulx521
import NistP.Small.X86.Parts.JoinedIfma384By6a10
import NistP.Small.X86.Parts.JoinedIfma384By6
import NistP.Small.X86.Parts.JoinedIfma384By6n7k0
import NistP.Small.X86.Parts.JoinedIfma384By6n7k1
import NistP.Small.X86.HigherIfma384
import NistP.Small.X86.Parts.JoinedAvx2384By15n16
import NistP.Small.X86.Parts.JoinedAvx2384By12n15n16
import NistP.Small.X86.HigherAvx2384
import NistP.Small.X86.Parts.JoinedMulx384By11n12
import NistP.Small.X86.HigherMulx384
import NistP.Small.X86.Parts.JoinedIfma521By8n10k0
import NistP.Small.X86.Parts.JoinedIfma521By8n10k1
import NistP.Small.X86.Parts.JoinedIfma521By8n10k256
import NistP.Small.X86.Parts.JoinedIfma521By8n10k257
import NistP.Small.X86.Parts.JoinedIfma521By9a40
import NistP.Small.X86.Parts.JoinedIfma521By10k0
import NistP.Small.X86.Parts.JoinedIfma521By10k1
import NistP.Small.X86.Parts.JoinedIfma521By10k256
import NistP.Small.X86.Parts.JoinedIfma521By10k257
import NistP.Small.X86.HigherIfma521
import NistP.Small.X86.Parts.JoinedAvx2521By13
import NistP.Small.X86.HigherAvx2521
import NistP.Small.X86.Parts.JoinedMulx521By14
import NistP.Small.X86.HigherMulx521
/-! # The fields of x86-64 with their routines, for every word cpu -/
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep Isa.Core X86
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env}

abbrev Owns (env : Isa.Core.Env) (f : String) (C : Curve) (E : Dump) (R : ℕ) (X : Format C.p) : Prop := Own env machine f C E R X ∧ ∃ _ : Routines, Wholes C E.consts
theorem fit_at {C R c t} {D : Dump} (e : (D.form.unit == 12) = t) (h : fit C R (D.chosen c) t) : fit C R (D.chosen c) ((D.chosen c).form.unit == 12) := e ▸ h
theorem no_own {f C R X} {D : Dump} : Owns env f C (D.chosen 0) R X :=
  ⟨fun i hi => by simp [Dump.own, Dump.has, Dump.chosen] at hi,
    .none, fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h, fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h, fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h⟩
theorem bits1 {Q : ℕ → Prop} (a : Q 0) (b : Q 1) (v) : Q (v &&& 1) := by rcases Nat.mod_two_eq_zero_or_one v with h | h <;> rwa [Nat.and_one_is_mod, h]
theorem bits257 {Q : ℕ → Prop} (a : Q 0) (b : Q 1) (c : Q 256) (d : Q 257) (v) : Q (v &&& 257) := by
  have e : v &&& 257 = v % 2 ^ 9 &&& 257 := by rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]; rfl
  have := (by decide +kernel : ∀ u < 2 ^ 9, u &&& 257 ∈ [0, 1, 256, 257]) _ (Nat.mod_lt v (by decide))
  simp only [← e, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h <;> rwa [h]

section
variable (hl : Loaded env machine)
include hl

theorem own_Ifma384By6a10 : Owns env "ifma384" P384 (Lit.ifma384.chosen 0xa00000000060008) (2 ^ 384) formatIfma384 := Own.of 0 fun _ => (Nat.and_zero _).symm ▸ .of (Ifma384By6a10.all hl)
theorem own_Ifma384By6 : Owns env "ifma384" P384 (Lit.ifma384.chosen 0x60008) (2 ^ 384) formatIfma384 := Own.of 0 fun _ => (Nat.and_zero _).symm ▸ .of (Ifma384By6.all hl)
theorem own_Ifma384By6n7 : Owns env "ifma384" P384 (Lit.ifma384.chosen 0x7060b08) (2 ^ 384) formatIfma384 := Own.of 1 (bits1
  (.of (Ifma384By6n7k0.all hl)) (.of (Ifma384By6n7k1.all hl)))
theorem own_Avx2384By15n16 : Owns env "avx2384" P384 (Lit.avx2384.chosen 0xf000000000000) (2 ^ 384) Avx2.format384 := Own.of 0 fun _ => (Nat.and_zero _).symm ▸ .of (Avx2384By15n16.all hl)
theorem own_Avx2384By12n15n16 : Owns env "avx2384" P384 (Lit.avx2384.chosen 0xf00000c000800) (2 ^ 384) Avx2.format384 := Own.of 0 fun _ => (Nat.and_zero _).symm ▸ .of (Avx2384By12n15n16.all hl)
theorem own_Mulx384By11n12 : Owns env "mulx384" P384 (Lit.mulx384.chosen 0xc0b0806) (2 ^ 384) formatMulx384 := Own.of 0 fun _ => (Nat.and_zero _).symm ▸ .of (Mulx384By11n12.all hl)
theorem own_Ifma521By8n10 : Owns env "ifma521" P521 (Lit.ifma521.chosen 0xa080c09) (2 ^ 576) formatIfma521 := Own.of 257 (bits257
  (.of (Ifma521By8n10k0.all hl)) (.of (Ifma521By8n10k1.all hl)) (.of (Ifma521By8n10k256.all hl)) (.of (Ifma521By8n10k257.all hl)))
theorem own_Ifma521By9a40 : Owns env "ifma521" P521 (Lit.ifma521.chosen 0x280000000009000a) (2 ^ 576) formatIfma521 := Own.of 0 fun _ => (Nat.and_zero _).symm ▸ .of (Ifma521By9a40.all hl)
theorem own_Ifma521By10 : Owns env "ifma521" P521 (Lit.ifma521.chosen 0xa000c00) (2 ^ 576) formatIfma521 := Own.of 257 (bits257
  (.of (Ifma521By10k0.all hl)) (.of (Ifma521By10k1.all hl)) (.of (Ifma521By10k256.all hl)) (.of (Ifma521By10k257.all hl)))
theorem own_Avx2521By13 : Owns env "avx2521" P521 (Lit.avx2521.chosen 0xd000a00) (2 ^ 576) formatAvx2521 := Own.of 0 fun _ => (Nat.and_zero _).symm ▸ .of (Avx2521By13.all hl)
theorem own_Mulx521By14 : Owns env "mulx521" P521 (Lit.mulx521.chosen 0xe000b00) (2 ^ 576) formatMulx521 := Own.of 0 fun _ => (Nat.and_zero _).symm ▸ .of (Mulx521By14.all hl)

theorem served_ifma384 (cpu : ℕ) (ext : Extern env machine [sysV] (entry86 machine "ifma384") (stack86 cpu) (arch.assembly.machine .Ifma384)) : Served (kit384 cpu .Ifma384) := fun _ _ => by
  have s : setOf .Ifma384 cpu ∈ [0, 4, 5, 6, 10, 12, 13] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 4, 5, 6, 10, 12, 13].all (fun s => apart "ifma384" (stackOf s) Lit.ifma384 true (choiceOf false s)) by kernel_decide) _ s
  have o := (show ∀ s ∈ [0, 4, 5, 6, 10, 12, 13], Owns env "ifma384" P384 (Lit.ifma384.chosen (choiceOf false s)) (2 ^ 384) formatIfma384 by simp only [List.forall_mem_cons]; exact ⟨no_own, no_own, own_Ifma384By6a10 hl, no_own, own_Ifma384By6 hl, own_Ifma384By6 hl, own_Ifma384By6n7 hl, nofun⟩) _ s
  exact ⟨served86 _ k (fit_at (by kernel_decide) (fit_ifma384 _ s)) o.2 (Routine.lower (serves_ifma384 hl) (signs_ifma384 hl) (digested_ifma384 hl)) (fun _ i hi v hv => (higher_ifma384 hl).1 i hi v (List.mem_append_left _ hv)) (fun v h => (@higher_ifma384 .none _ hl).2 v (h.imp_right And.right)) o.1 (@stepped_ifma384 .none _ hl) (ext.ofSet _),
    fun h => absurd h ((by decide : ∀ s ∈ [0, 4, 5, 6, 10, 12, 13], ¬ choiceOf false s / 256 ^ 6 % 256 != 0) _ s)⟩
theorem served_ifma128384 (cpu : ℕ) (ext : Extern env machine [sysV] (entry86 machine "ifma128384") (stack86 cpu) (arch.assembly.machine .Narrow384)) : Served (kit384 cpu .Narrow384) := fun _ _ => by
  have s : setOf .Narrow384 cpu ∈ [0] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0].all (fun s => apart "ifma128384" (stackOf s) Lit.ifma128384 false (choiceOf false s)) by kernel_decide) _ s
  have o := (show ∀ s ∈ [0], Owns env "ifma128384" P384 (Lit.ifma128384.chosen (choiceOf false s)) (2 ^ 384) formatIfma384 by simp only [List.forall_mem_cons]; exact ⟨no_own, nofun⟩) _ s
  exact ⟨served86 _ k (fit_at (by kernel_decide) (fit_ifma128384 _ s)) o.2 (Routine.lower (serves_ifma128384 hl) (signs_ifma128384 hl) (digested_ifma128384 hl)) nofun (fun v h => cleans_ifma128384 hl v (h.resolve_right nofun)) o.1 (@stepped_ifma128384 .none _ hl) (ext.ofSet _),
    fun h => absurd h ((by decide : ∀ s ∈ [0], ¬ choiceOf false s / 256 ^ 6 % 256 != 0) _ s)⟩
theorem served_avx2384 (cpu : ℕ) (ext : Extern env machine [sysV] (entry86 machine "avx2384") (stack86 cpu) (arch.assembly.machine .Avx2384)) (opn : cpu.testBit 16 → Extern env machine [sysV] (entry86 machine "open384") (stack86 cpu) (arch.assembly.machine .Open384)) : Served (kit384 cpu .Avx2384) := fun _ _ => by
  have s : setOf .Avx2384 cpu ∈ [0, 9, 11] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 9, 11].all (fun s => apart "avx2384" (stackOf s) Lit.avx2384 true (choiceOf false s)) by kernel_decide) _ s
  have o := (show ∀ s ∈ [0, 9, 11], Owns env "avx2384" P384 (Lit.avx2384.chosen (choiceOf false s)) (2 ^ 384) Avx2.format384 by simp only [List.forall_mem_cons]; exact ⟨no_own, own_Avx2384By15n16 hl, own_Avx2384By12n15n16 hl, nofun⟩) _ s
  exact ⟨served86 _ k (fit_at (by kernel_decide) (fit_avx2384 _ s)) o.2 (Routine.lower (serves_avx2384 hl) (signs_avx2384 hl) (digested_avx2384 hl)) (fun _ i hi v hv => (higher_avx2384 hl).1 i hi v (List.mem_append_left _ hv)) (fun v h => (@higher_avx2384 .none _ hl).2 v (h.imp_right And.right)) o.1 (@stepped_avx2384 .none _ hl) (ext.ofSet _),
    fun h => opened86 k (fit_at (by kernel_decide) (fit_avx2384 _ s)) o.1 h ((opn (tuned (k := .Avx2384) fun z => absurd (z ▸ show choiceOf false (setOf .Avx2384 cpu) / 256 ^ 6 % 256 != 0 from h) (by decide))).ofSet _)⟩
theorem served_mulx384 (cpu : ℕ) (ext : Extern env machine [sysV] (entry86 machine "mulx384") (stack86 cpu) (arch.assembly.machine .Mulx384)) : Served (kit384 cpu .Mulx384) := fun _ _ => by
  have s : setOf .Mulx384 cpu ∈ [0, 8] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 8].all (fun s => apart "mulx384" (stackOf s) Lit.mulx384 true (choiceOf false s)) by kernel_decide) _ s
  have o := (show ∀ s ∈ [0, 8], Owns env "mulx384" P384 (Lit.mulx384.chosen (choiceOf false s)) (2 ^ 384) formatMulx384 by simp only [List.forall_mem_cons]; exact ⟨no_own, own_Mulx384By11n12 hl, nofun⟩) _ s
  exact ⟨served86 _ k (fit_at (by kernel_decide) (fit_mulx384 _ s)) o.2 (Routine.lower (serves_mulx384 hl) (signs_mulx384 hl) (digested_mulx384 hl)) (fun _ i hi v hv => (higher_mulx384 hl).1 i hi v (List.mem_append_left _ hv)) (fun v h => (@higher_mulx384 .none _ hl).2 v (h.imp_right And.right)) o.1 (@stepped_mulx384 .none _ hl) (ext.ofSet _),
    fun h => absurd h ((by decide : ∀ s ∈ [0, 8], ¬ choiceOf false s / 256 ^ 6 % 256 != 0) _ s)⟩
theorem served_ifma521 (cpu : ℕ) (ext : Extern env machine [sysV] (entry86 machine "ifma521") (stack86 cpu) (arch.assembly.machine .Ifma521)) : Served (kit521 cpu .Ifma521) := fun _ _ => by
  have s : setOf .Ifma521 cpu ∈ [0, 4, 5, 6, 10, 12, 13] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 4, 5, 6, 10, 12, 13].all (fun s => apart "ifma521" (stackOf s) Lit.ifma521 true (choiceOf true s)) by kernel_decide) _ s
  have o := (show ∀ s ∈ [0, 4, 5, 6, 10, 12, 13], Owns env "ifma521" P521 (Lit.ifma521.chosen (choiceOf true s)) (2 ^ 576) formatIfma521 by simp only [List.forall_mem_cons]; exact ⟨no_own, own_Ifma521By8n10 hl, no_own, own_Ifma521By9a40 hl, no_own, own_Ifma521By10 hl, own_Ifma521By8n10 hl, nofun⟩) _ s
  exact ⟨served86 _ k (fit_at (by kernel_decide) (fit_ifma521 _ s)) o.2 (Routine.lower (serves_ifma521 hl) (signs_ifma521 hl) (digested_ifma521 hl)) (fun _ i hi v hv => (higher_ifma521 hl).1 i hi v (List.mem_append_left _ hv)) (fun v h => (@higher_ifma521 .none _ hl).2 v (h.imp_right And.right)) o.1 (@stepped_ifma521 .none _ hl) (ext.ofSet _),
    fun h => absurd h ((by decide : ∀ s ∈ [0, 4, 5, 6, 10, 12, 13], ¬ choiceOf true s / 256 ^ 6 % 256 != 0) _ s)⟩
theorem served_ifma128521 (cpu : ℕ) (ext : Extern env machine [sysV] (entry86 machine "ifma128521") (stack86 cpu) (arch.assembly.machine .Narrow521)) : Served (kit521 cpu .Narrow521) := fun _ _ => by
  have s : setOf .Narrow521 cpu ∈ [0] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0].all (fun s => apart "ifma128521" (stackOf s) Lit.ifma128521 false (choiceOf true s)) by kernel_decide) _ s
  have o := (show ∀ s ∈ [0], Owns env "ifma128521" P521 (Lit.ifma128521.chosen (choiceOf true s)) (2 ^ 576) formatIfma521 by simp only [List.forall_mem_cons]; exact ⟨no_own, nofun⟩) _ s
  exact ⟨served86 _ k (fit_at (by kernel_decide) (fit_ifma128521 _ s)) o.2 (Routine.lower (serves_ifma128521 hl) (signs_ifma128521 hl) (digested_ifma128521 hl)) nofun (fun v h => cleans_ifma128521 hl v (h.resolve_right nofun)) o.1 (@stepped_ifma128521 .none _ hl) (ext.ofSet _),
    fun h => absurd h ((by decide : ∀ s ∈ [0], ¬ choiceOf true s / 256 ^ 6 % 256 != 0) _ s)⟩
theorem served_avx2521 (cpu : ℕ) (ext : Extern env machine [sysV] (entry86 machine "avx2521") (stack86 cpu) (arch.assembly.machine .Avx2521)) : Served (kit521 cpu .Avx2521) := fun _ _ => by
  have s : setOf .Avx2521 cpu ∈ [0, 9, 11] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 9, 11].all (fun s => apart "avx2521" (stackOf s) Lit.avx2521 true (choiceOf true s)) by kernel_decide) _ s
  have o := (show ∀ s ∈ [0, 9, 11], Owns env "avx2521" P521 (Lit.avx2521.chosen (choiceOf true s)) (2 ^ 576) formatAvx2521 by simp only [List.forall_mem_cons]; exact ⟨no_own, own_Avx2521By13 hl, own_Avx2521By13 hl, nofun⟩) _ s
  exact ⟨served86 _ k (fit_at (by kernel_decide) (fit_avx2521 _ s)) o.2 (Routine.lower (serves_avx2521 hl) (signs_avx2521 hl) (digested_avx2521 hl)) (fun _ i hi v hv => (higher_avx2521 hl).1 i hi v (List.mem_append_left _ hv)) (fun v h => (@higher_avx2521 .none _ hl).2 v (h.imp_right And.right)) o.1 (@stepped_avx2521 .none _ hl) (ext.ofSet _),
    fun h => absurd h ((by decide : ∀ s ∈ [0, 9, 11], ¬ choiceOf true s / 256 ^ 6 % 256 != 0) _ s)⟩
theorem served_mulx521 (cpu : ℕ) (ext : Extern env machine [sysV] (entry86 machine "mulx521") (stack86 cpu) (arch.assembly.machine .Mulx521)) : Served (kit521 cpu .Mulx521) := fun _ _ => by
  have s : setOf .Mulx521 cpu ∈ [0, 8] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 8].all (fun s => apart "mulx521" (stackOf s) Lit.mulx521 true (choiceOf true s)) by kernel_decide) _ s
  have o := (show ∀ s ∈ [0, 8], Owns env "mulx521" P521 (Lit.mulx521.chosen (choiceOf true s)) (2 ^ 576) formatMulx521 by simp only [List.forall_mem_cons]; exact ⟨no_own, own_Mulx521By14 hl, nofun⟩) _ s
  exact ⟨served86 _ k (fit_at (by kernel_decide) (fit_mulx521 _ s)) o.2 (Routine.lower (serves_mulx521 hl) (signs_mulx521 hl) (digested_mulx521 hl)) (fun _ i hi v hv => (higher_mulx521 hl).1 i hi v (List.mem_append_left _ hv)) (fun v h => (@higher_mulx521 .none _ hl).2 v (h.imp_right And.right)) o.1 (@stepped_mulx521 .none _ hl) (ext.ofSet _),
    fun h => absurd h ((by decide : ∀ s ∈ [0, 8], ¬ choiceOf true s / 256 ^ 6 % 256 != 0) _ s)⟩
end

def kinds86 : List (String × field.Kind) := [("ifma384", .Ifma384), ("ifma128384", .Narrow384), ("avx2384", .Avx2384), ("mulx384", .Mulx384), ("ifma521", .Ifma521), ("ifma128521", .Narrow521), ("avx2521", .Avx2521), ("mulx521", .Mulx521), ("open384", .Open384)]
/-- STATUS: the entries are the labels of these names, and differ. -/
theorem entries86 : (∀ x ∈ kinds86, machine.labels.lookup ("fastprun_" ++ x.1) = some (entry86 machine x.1)) ∧ (kinds86.map (entry86 machine ·.1)).Nodup := by
  have : (kinds86.all (fun x => machine.labels.lookup ("fastprun_" ++ x.1) == some (entry86 machine x.1)) && decide (kinds86.map (entry86 machine ·.1)).Nodup) = true := by kernel_decide
  simpa only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] using this

/-- STATUS: `Loaded` and `Extern` can be met. -/
theorem met86 : ∃ env, Loaded env machine ∧ ∀ entry, ∃ run, Extern env machine [sysV] entry (stack86 65536) run := extern_met (by kernel_decide)

end NistP.Small.Aeneas.Join
