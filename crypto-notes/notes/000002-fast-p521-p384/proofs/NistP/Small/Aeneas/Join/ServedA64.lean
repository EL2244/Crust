import NistP.Small.Aeneas.Join.Served64
import NistP.Small.Aeneas.Join.Fits384
import NistP.Small.Aeneas.Join.Fits521
import NistP.Small.Served.A64
import NistP.Small.RoutineA64.N3p384.Serves
import NistP.Small.RoutineA64.V2p384.Serves
import NistP.Small.RoutineA64.Applep384.Serves
import NistP.Small.RoutineA64.M2p384.Serves
import NistP.Small.RoutineA64.N3p521.Serves
import NistP.Small.RoutineA64.V2p521.Serves
import NistP.Small.RoutineA64.Applep521.Serves
import NistP.Small.RoutineA64.V1p521.Serves
/-! # The five fields of AArch64, for every word cpu and either DIT of the caller -/
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep A64
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env}

theorem no_own64 {p F C R X cpu} {D : Dump} : Own64 env p F C (D.chosen 0) R X cpu :=
  ⟨.none, ⟨fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h, fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h, fun h => by simp [Dump.consts, Dump.has, Dump.chosen] at h⟩,
    fun _ _ i hi => by simp [Dump.own, Dump.has, Dump.chosen] at hi⟩

theorem has_cpu (D : Dump) (cpu k) : (forCpu D cpu).has k = D.has k := rfl
theorem own_of {F C R X cpu} {E : Dump} (h : ∃ _ : Routines, E.Ok C R ∧ ∀ cpu, ∀ dit ∈ [(0 : W), 1], ∀ pace, ∀ i ∈ E.numbers, Serves env machine (aapcs dit) (call machine F) C (A64.forCpu E cpu pace) R X i) : Own64 env machine F C E R X cpu :=
  let ⟨T, ok, s⟩ := h
  ⟨T, ok.2, fun d hd i hi => s cpu d hd 0 i (List.mem_append_left _ (List.mem_range.2 (by unfold Dump.own at hi; split_ifs at hi <;> simp at hi <;> omega)))⟩

/-- Four pages, or with routines ten and 256 bytes; then the frame. -/
def deep64 (cpu : ℕ) : ℕ := if cpu.testBit 16 then 41216 else 16384
def stack64 (cpu : ℕ) : ℕ := deep64 cpu + 16 + A64.frame machine
theorem room_of {w k cpu} (h : Room (choiceOf w (setOf k cpu)) 41216) : Room (choiceOf w (setOf k cpu)) (deep64 cpu) := by
  unfold deep64; split; · exact h
  rename_i t; rw [show setOf k cpu = 0 by simp [setOf, t]]; cases w <;> decide
theorem _root_.NistP.Small.Aeneas.Extern.less {p As entry S n run} (h : Extern env p As entry S run) (n0 : 0 < n) (le : n ≤ S) (md : (S - n) % 16 = 0) : Extern env p As entry n run :=
  fun prog m t a b out => let ⟨A, q, c⟩ := h prog m t a b out; ⟨A, q, c.less n0 le md⟩

theorem served_sve384 (hl : Loaded env machine) (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field384s) (stack64 cpu) (arch.assembly.machine .Sve384)) : Served (kit384 cpu .Sve384) := fun _ _ => by
  have s : setOf .Sve384 cpu ∈ [0, 1, 2] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 1, 2].all (fun s => apart64 machine Lit.sve384 (choiceOf false s) && decide (Room (choiceOf false s) 41216) && !(Lit.sve384.chosen (choiceOf false s)).has 6) by kernel_decide) _ s
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k
  refine ⟨served64 (room_of k.1.2) k.1.1 (fit_sve384 _ s) (fun _ hd => serves_sve384 hl cpu hd 0) (fun _ hd => cleans_sve384 hl cpu hd 0) ?_ (stepped_sve384 hl cpu) ext, fun h => absurd ((has_cpu ..).symm.trans h) (by simp [k.2])⟩
  revert s; generalize setOf .Sve384 cpu = s; revert s; simp only [List.forall_mem_cons]
  exact ⟨no_own64, own_of (Routed.N3p384.serves hl), own_of (Routed.V2p384.serves hl), nofun⟩
theorem served_words384 (hl : Loaded env machine) (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field384w) (stack64 cpu) (arch.assembly.machine .Words384)) : Served (kit384 cpu .Words384) := fun _ _ => by
  have s : setOf .Words384 cpu ∈ [0, 3, 7, 14] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 3, 7, 14].all (fun s => apart64 machine Lit.words384 (choiceOf false s) && decide (Room (choiceOf false s) 41216) && !(Lit.words384.chosen (choiceOf false s)).has 6) by kernel_decide) _ s
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k
  refine ⟨served64 (room_of k.1.2) k.1.1 (fit_words384 _ s) (fun _ hd => serves_words384 hl cpu hd 0) (fun _ hd => cleans_words384 hl cpu hd 0) ?_ (stepped_words384 hl cpu) ext, fun h => absurd ((has_cpu ..).symm.trans h) (by simp [k.2])⟩
  revert s; generalize setOf .Words384 cpu = s; revert s; simp only [List.forall_mem_cons]
  exact ⟨no_own64, own_of (Routed.Applep384.serves hl), no_own64, own_of (Routed.M2p384.serves hl), nofun⟩
theorem served_neon384 (hl : Loaded env machine) (cpu : ℕ) (z : cpu.testBit 8 = false) (ext : Extern env machine abis (entry64 machine field384) (stack64 cpu) (arch.assembly.machine .Neon384)) : Served (kit384 cpu .Neon384) := fun _ _ => by
  have s : setOf .Neon384 cpu ∈ [0] := by simp only [setOf, z]; split_ifs <;> simp_all
  have k := List.all_eq_true.1 (show [0].all (fun s => apart64 machine Lit.neon384 (choiceOf false s) && decide (Room (choiceOf false s) 41216) && !(Lit.neon384.chosen (choiceOf false s)).has 6) by kernel_decide) _ s
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k
  refine ⟨served64 (room_of k.1.2) k.1.1 (fit_neon384 _ (by simp only [List.mem_singleton.1 s]; exact .head _)) (fun _ hd => serves_neon384 hl cpu hd 0) (fun _ hd => cleans_neon384 hl cpu hd 0) ?_ (stepped_neon384 hl cpu) ext, fun h => absurd ((has_cpu ..).symm.trans h) (by simp [k.2])⟩
  revert s; generalize setOf .Neon384 cpu = s; revert s; simp only [List.forall_mem_cons]
  exact ⟨no_own64, nofun⟩
theorem served_sve521 (hl : Loaded env machine) (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field521s) (stack64 cpu) (arch.assembly.machine .Sve521)) : Served (kit521 cpu .Sve521) := fun _ _ => by
  have s : setOf .Sve521 cpu ∈ [0, 1, 2] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 1, 2].all (fun s => apart64 machine Lit.sve521 (choiceOf true s) && decide (Room (choiceOf true s) 41216) && !(Lit.sve521.chosen (choiceOf true s)).has 6) by kernel_decide) _ s
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k
  refine ⟨served64 (room_of k.1.2) k.1.1 (fit_sve521 _ s) (fun _ hd => serves_sve521 hl cpu hd 0) (fun _ hd => cleans_sve521 hl cpu hd 0) ?_ (stepped_sve521 hl cpu) ext, fun h => absurd ((has_cpu ..).symm.trans h) (by simp [k.2])⟩
  revert s; generalize setOf .Sve521 cpu = s; revert s; simp only [List.forall_mem_cons]
  exact ⟨no_own64, own_of (Routed.N3p521.serves hl), own_of (Routed.V2p521.serves hl), nofun⟩
theorem served_neon521 (hl : Loaded env machine) (cpu : ℕ) (ext : Extern env machine abis (entry64 machine field521) (stack64 cpu) (arch.assembly.machine .Neon521)) : Served (kit521 cpu .Neon521) := fun _ _ => by
  have s : setOf .Neon521 cpu ∈ [0, 3, 7, 14] := by simp only [setOf]; split_ifs <;> simp
  have k := List.all_eq_true.1 (show [0, 3, 7, 14].all (fun s => apart64 machine Lit.neon521 (choiceOf true s) && decide (Room (choiceOf true s) 41216) && !(Lit.neon521.chosen (choiceOf true s)).has 6) by kernel_decide) _ s
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k
  refine ⟨served64 (room_of k.1.2) k.1.1 (fit_neon521 _ s) (fun _ hd => serves_neon521 hl cpu hd 0) (fun _ hd => cleans_neon521 hl cpu hd 0) ?_ (stepped_neon521 hl cpu) ext, fun h => absurd ((has_cpu ..).symm.trans h) (by simp [k.2])⟩
  revert s; generalize setOf .Neon521 cpu = s; revert s; simp only [List.forall_mem_cons]
  exact ⟨no_own64, own_of (Routed.Applep521.serves hl), own_of (Routed.V1p521.serves hl), no_own64, nofun⟩

def kinds64 : List (String × A64.Field × field.Kind) := [("sve384", A64.field384s, .Sve384), ("words384", A64.field384w, .Words384), ("neon384", A64.field384, .Neon384), ("sve521", A64.field521s, .Sve521), ("neon521", A64.field521, .Neon521)]
/-- STATUS: the entries are the labels of these names, and differ; the frame is found. -/
theorem entries64 : (∀ x ∈ kinds64, machine.labels.lookup ("Lm_run_" ++ x.1) = some (entry64 machine x.2.1)) ∧ (kinds64.map (entry64 machine ·.2.1)).Nodup ∧ A64.frame machine ≠ 0 := by
  have : (kinds64.all (fun x => machine.labels.lookup ("Lm_run_" ++ x.1) == some (entry64 machine x.2.1)) && decide (kinds64.map (entry64 machine ·.2.1)).Nodup && A64.frame machine != 0) = true := by kernel_decide
  simpa only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, and_assoc] using this

theorem machine64 : ∀ dit ∈ [0, 1], moderate machine (aapcs dit) (stack64 65536) := List.all_eq_true.1 (by kernel_decide)
/-- STATUS: `Loaded` and `Extern` can be met, for each convention. -/
theorem met64 : ∀ A ∈ abis, ∃ env, Loaded env machine ∧ ∀ entry, ∃ run, Extern env machine [A] entry (stack64 65536) run ∧ Extern env machine abis entry (stack64 65536) run := fun A hA =>
  (extern_met (both (Q := fun A => moderate machine A (stack64 65536)) machine64 A hA)).imp fun _ h => ⟨h.1, fun e => (h.2 e).imp fun _ x => ⟨x, x.mono (by simpa using hA)⟩⟩

end NistP.Small.Aeneas.Join
