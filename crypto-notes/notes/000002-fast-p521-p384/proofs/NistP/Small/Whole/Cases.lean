import NistP.Small.Text.AnyAll
/-! # The cases with TUNED: none is missing -/
namespace NistP.Small.Text
open Lean Elab

/-- For the number of a field: bits of cpu and their values, by the tests of choose_set -/
def routed : ℕ → List (ℕ × ℕ)
  | 4 | 5 => [(82081, 65569), (82081, 65697), (82977, 66561), (83041, 65601), (91233, 65537), (91233, 73729)]
  | 6 | 7 => [(66083, 66082), (66339, 65570), (66339, 65826)]
  | 2 | 3 => [(66083, 65538), (66083, 66050)]
  | 8 => [(67844, 65540)]
  | 9 => [(67844, 65540), (329988, 327940), (330116, 65796), (330116, 65924)]
  | 12 => [(329988, 327940), (330116, 65796), (330116, 65924)]
  | 10 | 11 => [(329732, 67588), (329732, 329732)]
  | _ => []

def more : List ℕ := [6, 7, 9, 10, 13, 18]

/-- STATUS: a value of cpu with TUNED that chooses a field with routines is among the cases, and the driver then passes it on as it is. -/
theorem routed_cover (cpu : ℕ) (lt : cpu < 2 ^ 32) : ∀ wide < 2, ∀ e, Chooses' wide cpu.testBit e → e.2.1.testBit 16 → cpu.testBit 16 →
    ∃ x ∈ routed e.1, cpu &&& (2 ^ 32 - 1 - x.1) ||| x.2 = cpu := by
  have key : ∀ s ∈ bits.sublists, ∀ wide < 2, ∀ e ∈ x86Fields wide ++ a64Fields wide, Chooses' wide (word s).testBit e → e.2.1.testBit 16 → (word s).testBit 16 → ∀ t ∈ more.sublists,
      ∃ x ∈ routed e.1, (word bits ||| word more) &&& x.1 = x.1 ∧ x.1 < 2 ^ 32 ∧ (word s ||| word t) &&& x.1 = x.2 := by
    set_option synthInstance.maxSize 4000 in set_option synthInstance.maxHeartbeats 200000 in decide +kernel
  have h : ∀ s ∈ more.sublists, (∀ i < 19, (word s).testBit i = s.contains i) ∧ word s < 2 ^ 19 := by decide +kernel
  have m := List.mem_sublists.2 (List.filter_sublist (l := more) (p := cpu.testBit))
  have all := List.mem_sublists.2 (List.Sublist.refl more)
  have r : cpu &&& word more = word (more.filter cpu.testBit) := Nat.eq_of_testBit_eq fun i => by
    by_cases q : i < 19
    · rw [Nat.testBit_and, (h _ all).1 i q, (h _ m).1 i q, Bool.eq_iff_iff]; simp [and_comm]
    · have p := Nat.pow_le_pow_right (n := 2) (by decide) (show 19 ≤ i by omega)
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((h _ all).2.trans_le p), Nat.testBit_lt_two_pow ((h _ m).2.trans_le p), Bool.and_false]
  intro wide hw e he a on
  obtain ⟨s, hs, q⟩ := kept_word cpu
  obtain ⟨x, hx, w, l, k⟩ := key s hs wide hw e (List.mem_append.2 (he.imp (·.1) (·.1))) (he.through q) a (bit_through q 16 (by decide) ▸ on) _ m
  obtain ⟨v, hv, z⟩ := passed (l := [x.2]) lt l (List.mem_singleton.2 (by rw [← k, ← q, ← r, ← Nat.and_or_distrib_left, Nat.and_assoc, w]))
  exact ⟨x, hx, List.mem_singleton.1 hv ▸ z⟩

/-- `all_routed F n`: for each place, function, case and kind of length the theorem on field F, which has the number n, is there, with the routines of the case as its premise, on the text with these numbers. -/
elab "all_routed " f:str n:num : command => do
  let env ← getEnv
  let space := `NistP.Small.Text ++ .mkSimple f.getString ++ `Tuned
  unless ["Mulx384", "Mulx521", "Ifma384", "Ifma521", "Avx2384", "Avx2521", "Neon384", "Neon521", "Sve384", "Sve521", "Words384"].idxOf? f.getString == some (n.getNat - 2) && 2 ≤ n.getNat do throwError "{f.getString} has another number"
  for k in List.range 8 do for a in List.range 6 do for x in routed n.getNat do for short in if a ∈ [2, 3, 4] then [false, true] else [false] do
    let name := s!"any{a}_{x.2}_{k}{if short then "_short" else ""}"
    let .forallE _ _ (.forallE _ w t _) _ := (← getConstInfo (space ++ .mkSimple name)).type | throwError "{name}"
    let t := if t.isForall && t.bindingName! == `dg then t.bindingBody! else t
    let some src := (t.getAppArgs[5]?.bind (·.constName?)).bind fun p => (env.find? (p ++ `source)).bind (·.value?) | throwError "{name}"
    let dump := mkApp (mkConst (space ++ `dump)) (toExpr x.2)
    unless t.isAppOf ``AnswersAny && w.isAppOf ``Wholes && (w.appArg!.find? (· == dump)).isSome && t.getAppArgs[2]! == dump && src.isAppOf (space ++ `any) &&
      src.getAppArgs.toList.filterMap (·.nat?) == [x.2, a, x.1, x.2, k] && src.appArg! == toExpr short && t.getAppArgs[6]!.nat? == some a && t.appArg! == toExpr short do throwError "{name}"

end NistP.Small.Text
