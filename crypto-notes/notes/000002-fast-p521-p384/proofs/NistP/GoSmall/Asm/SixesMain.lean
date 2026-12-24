import NistP.GoSmall.Asm.SixesChains
import NistP.GoSmall.Asm.Runs.Sixes.Mul
import NistP.GoSmall.Asm.Runs.Sixes.Sqr
import NistP.GoSmall.Asm.Runs.Sixes.Add
import NistP.GoSmall.Asm.Runs.Sixes.Sub
import NistP.GoSmall.Asm.Runs.Sixes.Double
import NistP.GoSmall.Asm.Runs.Sixes.Steps
/-! # The units of words384 do their tasks -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Trace Six

theorem each_run {w fn} {g : Six.Shown} {f : ℕ → Elem} (args : g.args = match w with
      | .one => [g.cell g.d, g.cell g.a, .ofNat 64 g.n] | .two => [g.cell g.d, g.cell g.a, g.cell g.b, .ofNat 64 g.n]
      | .round => [g.cell g.d, g.cell g.a, g.cell g.b, .ofNat 64 g.n, .ofNat 64 g.per]) (pos : 0 < g.ptrs.length) (per : 1 ≤ g.per ∧ g.per ≤ g.n ∧ (w ≠ .round → g.per = g.n))
    (onA : g.d = g.a ∨ g.d + 6 * g.n ≤ g.a ∨ g.a + 6 * g.n ≤ g.d) (onB : w ≠ .one → g.per = g.n ∧ g.d = g.b ∨ g.d + 6 * g.n ≤ g.b ∨ g.b + 6 * g.per ≤ g.d)
    (src : ∀ i < g.n, (f i).srcs = sixAt (g.a + 6 * i) :: [if w = Way.one then sixAt (g.a + 6 * i) else sixAt (g.b + 6 * (i % g.per))])
    (val : ∀ i < g.n, ∀ D ι (ν : Trace.Src → F384), (f i).value D ι ν = ops fn (ν (sixAt (g.a + 6 * i)) :: if w = Way.one then [] else [ν (sixAt (g.b + 6 * (i % g.per)))])) :
    Run w fn g { lanes := (List.range g.n).map fun i => (sixAt (g.d + 6 * i), f i) } := by
  have mem {y} (i) (hi : i < g.n) (h : y ∈ (f i).srcs) : y ∈ ((List.range g.n).map fun i => (sixAt (g.d + 6 * i), f i)).flatMap (·.2.srcs) :=
    List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (List.mem_range.2 hi), h⟩
  have cell (c : ℕ → W) (i) : (sixAt i).cells.map c = Six.wds c i := List.map_map ..
  refine ⟨args, pos, per, onA, onB, fun i => ?_, fun y hy i hi => List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, hi⟩), fun i a b => ?_, fun c i a b => ?_, fun c c' h ν k => List.forall_mem_map.2 fun i hi => ?_⟩
  · simpa only [Task.written, List.nil_append, List.flatMap_map] using mem_run
  · obtain ⟨_, hy, hi⟩ := List.mem_flatMap.1 (mem_run.2 ⟨a, b⟩)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact List.mem_flatMap.2 ⟨_, mem j (List.mem_range.1 hj) (src j (List.mem_range.1 hj) ▸ .head _), hi⟩
  · obtain ⟨_, hy, hi⟩ := List.mem_flatMap.1 (mem_run.2 ⟨a, b⟩)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    have hj := List.mem_range.1 hj
    exact List.mem_flatMap.2 ⟨_, mem j (hj.trans_le per.2.1) (by rw [src _ (hj.trans_le per.2.1), if_neg c, Nat.mod_eq_of_lt hj]; simp), hi⟩
  · have hi := List.mem_range.1 hi
    rw [val i hi, cell]
    exact h i hi _ _ (cell .. ▸ k _ (mem i hi (src i hi ▸ .head _))) fun c => cell .. ▸ k _ (mem i hi (by rw [src i hi, if_neg c]; simp))

variable {env : Env}

macro "run_task" : tactic => `(tactic| (
  intro ⟨sp, lr, w, ptrs, nums, size⟩ ⟨s0, t⟩ C
  have e : wordTask _ ptrs nums = some t := C.task
  clear C
  unfold wordTask at e
  split at e <;> simp only [String.reduceEq, false_and, true_and, false_or, true_or, or_self, or_true, if_false, if_true, reduceCtorEq] at e
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  refine each_run rfl (Nat.succ_pos _) ?_ ?_ ?_ (fun i hi => ?_) fun i hi _ _ _ => ?_ <;> try simp only [Six.Shown.d, Six.Shown.a, Six.Shown.b, Six.Shown.n, Six.Shown.per, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at *
  all_goals first | (simp [Elem.srcs, Elem.value, ops, sq]; done) | (simp [Elem.srcs, Elem.value, ops, Nat.mod_eq_of_lt ‹_ < _›]; done) | omega | (simp; omega) | (intro; omega) | exact ⟨by omega, by omega, by simp⟩))

/-- STATUS: mulWords does its task in constant time. -/
theorem mulWords_ok (hl : Loaded env armv8) : Serves env armv8 "Lgo_mulwords" params384.p "mulWords" :=
  serves_of Runs.mul.1 (Six.runs hl Runs.mul.2 (by decide) (by run_task))
/-- STATUS: sqrWords does its task in constant time. -/
theorem sqrWords_ok (hl : Loaded env armv8) : Serves env armv8 "Lgo_sqrwords" params384.p "sqrWords" :=
  serves_of Runs.sqr.1 (Six.runs hl Runs.sqr.2 (by decide) (by run_task))
/-- STATUS: addWords does its task in constant time. -/
theorem addWords_ok (hl : Loaded env armv8) : Serves env armv8 "Lgo_addwords" params384.p "addWords" :=
  serves_of Runs.add.1 (Six.runs hl Runs.add.2 (by decide) (by run_task))
/-- STATUS: subWords does its task in constant time. -/
theorem subWords_ok (hl : Loaded env armv8) : Serves env armv8 "Lgo_subwords" params384.p "subWords" :=
  serves_of Runs.sub.1 (Six.runs hl Runs.sub.2 (by decide) (by run_task))
/-- STATUS: doubleWords does its task in constant time. -/
theorem doubleWords_ok (hl : Loaded env armv8) : Serves env armv8 "Lgo_doublewords" params384.p "doubleWords" :=
  serves_of Runs.double.1 (double hl Runs.double.2)
/-- STATUS: stepsWords does its task in constant time. -/
theorem stepsWords_ok (hl : Loaded env armv8) : Serves env armv8 "Lgo_stepswords" params384.p "stepsWords" :=
  serves_of Runs.steps.1 (steps hl Runs.steps.2)

/-- STATUS: all units of words384, by their names in Go, do their tasks in constant time. -/
theorem wordUnits_ok (hl : Loaded env armv8) : ∀ u ∈ wordUnits, Serves env armv8 ("Lgo_" ++ u.toLower) params384.p u := by
  have : wordUnits.map (fun u => "Lgo_" ++ u.toLower) = ["Lgo_mulwords", "Lgo_sqrwords", "Lgo_addwords", "Lgo_subwords", "Lgo_doublewords", "Lgo_stepswords"] := by decide +kernel
  simp only [wordUnits, List.map, List.cons.injEq] at this
  simp only [wordUnits, List.forall_mem_cons, this]
  exact ⟨mulWords_ok hl, sqrWords_ok hl, addWords_ok hl, subWords_ok hl, doubleWords_ok hl, stepsWords_ok hl, nofun⟩

end NistP.GoSmall.Asm.Arm
