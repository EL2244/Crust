import AttackTraces
/-! The attacks of AttackTraces under the one-word window, in the kernel: each is refused with every check on, and is taken with its listed checks off. -/
open LedgerRules LedgerRules.ChainCircuits Tr
set_option maxRecDepth 10000000
namespace AttackTraces
def wins (off : List Ck) (f : At) : Bool := let P := par false off
  (do let (c, n) ← world P; f P c (n.getD · default) : Except String Unit).toBool
def part (i : Nat) : Bool := ((traces.drop (8 * i)).take 8).all fun t => !wins [] t.2.2.2 && wins t.2.2.1 t.2.2.2
theorem p0 : part 0 = true := by decide +kernel
theorem p1 : part 1 = true := by decide +kernel
theorem p2 : part 2 = true := by decide +kernel
theorem p3 : part 3 = true := by decide +kernel
theorem p4 : part 4 = true := by decide +kernel
theorem p5 : part 5 = true := by decide +kernel
theorem p6 : part 6 = true := by decide +kernel
theorem p7 : part 7 = true := by decide +kernel
theorem p8 : part 8 = true := by decide +kernel
theorem p9 : part 9 = true := by decide +kernel
theorem p10 : part 10 = true := by decide +kernel
theorem p11 : part 11 = true := by decide +kernel
theorem p12 : part 12 = true := by decide +kernel
theorem p13 : part 13 = true := by decide +kernel
theorem p14 : part 14 = true := by decide +kernel
theorem p15 : part 15 = true := by decide +kernel
theorem p16 : part 16 = true := by decide +kernel
theorem p17 : part 17 = true := by decide +kernel
theorem p18 : part 18 = true := by decide +kernel
theorem p19 : part 19 = true := by decide +kernel
theorem needed : traces.length = 157 ∧ ∀ t ∈ traces, wins [] t.2.2.2 = false ∧ wins t.2.2.1 t.2.2.2 = true := by
  have l : traces.length = 157 := by decide +kernel
  have a : ∀ i ∈ List.range 20, part i = true := by
    simp only [List.range_succ, List.forall_mem_append, List.forall_mem_singleton, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19]; simp
  refine ⟨l, fun t m => ?_⟩
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem m
  have := List.all_eq_true.1 (a (i / 8) (List.mem_range.2 (by omega))) traces[i] (List.mem_of_getElem? (i := i % 8) (by
    rw [List.getElem?_take, if_pos (Nat.mod_lt _ (by decide)), List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem h]))
  simpa using this
end AttackTraces
#print axioms AttackTraces.needed
